import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Weighted Cauchy--Schwarz for all Fourier modes in the smoothing argument.
The index type can in particular be the integer lattice in any finite dimension.
No enumeration or pointwise Fourier inversion is required.
-/
noncomputable section
open Finset Filter
namespace Lorentz.Smooth

variable {ι : Type*}

/-- Absolute convergence follows from the two Parseval bounds. -/
theorem absolute_modes {ψ f : ι → ℂ} {q : ι → ℝ} {E : ℝ}
    (hp : HasSum (fun i => ‖ψ i‖ ^ 2) 1)
    (hq : HasSum q E) (hf : ∀ i, ‖f i‖ ^ 2 ≤ q i) :
    Summable (fun i => ‖ψ i * f i‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    (hp.summable.add hq.summable)
  intro i
  rw [norm_mul]
  nlinarith [hf i, sq_nonneg (‖ψ i‖ - ‖f i‖), sq_nonneg ‖ψ i‖, sq_nonneg ‖f i‖]

/-- Formula (16).  Only the excess over Parseval is charged to the tail. -/
theorem weighted_parseval {ψ : ι → ℂ} {w : ι → ℝ} {η : ℝ}
    (hp : HasSum (fun i => ‖ψ i‖ ^ 2) 1)
    (htail : ∀ s : Finset ι, ∑ i ∈ s, (‖ψ i‖ ^ 2 / w i - ‖ψ i‖ ^ 2) ≤ η)
    (s : Finset ι) :
    ∑ i ∈ s, ‖ψ i‖ ^ 2 / w i ≤ 1 + η := by
  have h := htail s
  rw [Finset.sum_sub_distrib] at h
  have hs : ∑ i ∈ s, ‖ψ i‖ ^ 2 ≤ 1 := by
    simpa only [hp.tsum_eq] using hp.summable.sum_le_tsum s (fun i _ => sq_nonneg _)
  linarith

/-- The weighted Cauchy--Schwarz inequality with the sharp leading coefficient. -/
theorem finite_modes {ψ f : ι → ℂ} {w : ι → ℝ} {η : ℝ}
    (hw : ∀ i, 0 < w i)
    (hp : HasSum (fun i => ‖ψ i‖ ^ 2) 1)
    (htail : ∀ s : Finset ι, ∑ i ∈ s, (‖ψ i‖ ^ 2 / w i - ‖ψ i‖ ^ 2) ≤ η)
    (s : Finset ι) :
    ‖∑ i ∈ s, ψ i * f i‖ ^ 2 ≤ (1 + η) * ∑ i ∈ s, w i * ‖f i‖ ^ 2 := by
  have h : ‖∑ i ∈ s, ψ i * f i‖ ≤ ∑ i ∈ s, ‖ψ i * f i‖ :=
    norm_sum_le _ _
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => ‖ψ i * f i‖) (f := fun i => ‖ψ i‖ ^ 2 / w i)
    (g := fun i => w i * ‖f i‖ ^ 2)
    (fun i _ => div_nonneg (sq_nonneg _) (hw i).le)
    (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have hpoint (i : ι) (_hi : i ∈ s) :
      ‖ψ i * f i‖ ^ 2 ≤ ‖ψ i‖ ^ 2 / w i * (w i * ‖f i‖ ^ 2) := by
    rw [norm_mul, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (hw i).ne']
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ((hc hpoint).trans
    (mul_le_mul_of_nonneg_right (weighted_parseval hp htail s)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _))))

/-- Formula (17) for an infinite series. -/
theorem infinite_modes {ψ f : ι → ℂ} {w q : ι → ℝ} {E η : ℝ}
    (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1)
    (hp : HasSum (fun i => ‖ψ i‖ ^ 2) 1)
    (htail : ∀ s : Finset ι, ∑ i ∈ s, (‖ψ i‖ ^ 2 / w i - ‖ψ i‖ ^ 2) ≤ η)
    (hq : HasSum q E) (hf : ∀ i, ‖f i‖ ^ 2 ≤ q i) :
    ‖∑' i, ψ i * f i‖ ^ 2 ≤ (1 + η) * ∑' i, w i * ‖f i‖ ^ 2 := by
  have hs : Summable (fun i => w i * ‖f i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i).le (sq_nonneg _))
      (fun i => (mul_le_of_le_one_left (sq_nonneg _) (hw1 i)).trans (hf i)) hq.summable
  have hψ : Summable (fun i => ψ i * f i) := (absolute_modes hp hq hf).of_norm
  exact le_of_tendsto_of_tendsto' (hψ.hasSum.norm.pow 2) (hs.hasSum.const_mul (1 + η))
    (finite_modes hw hp htail)

/-- Replace the omitted modes by their unweighted Parseval energy.
This yields a uniform remainder even on cubes of arbitrarily large finite volume. -/
theorem modes_with_remainder {ψ f : ι → ℂ} {w q : ι → ℝ} {E η : ℝ}
    (hη : 0 ≤ η) (hw : ∀ i, 0 < w i) (hw1 : ∀ i, w i ≤ 1)
    (hp : HasSum (fun i => ‖ψ i‖ ^ 2) 1)
    (htail : ∀ s : Finset ι, ∑ i ∈ s, (‖ψ i‖ ^ 2 / w i - ‖ψ i‖ ^ 2) ≤ η)
    (hq : HasSum q E) (hf : ∀ i, ‖f i‖ ^ 2 ≤ q i) (s : Finset ι) :
    ‖∑' i, ψ i * f i‖ ^ 2 ≤
      (1 + η) * ((E - ∑ i ∈ s, q i) + ∑ i ∈ s, w i * ‖f i‖ ^ 2) := by
  let a := fun i => w i * ‖f i‖ ^ 2
  have ha (i : ι) : a i ≤ q i :=
    (mul_le_of_le_one_left (sq_nonneg _) (hw1 i)).trans (hf i)
  have hs : Summable a := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hw i).le (sq_nonneg _)) ha hq.summable
  have ht := (hq.summable.sub hs).sum_le_tsum s
    (fun i _ => sub_nonneg.mpr (ha i))
  change ∑ i ∈ s, (q i - a i) ≤ ∑' i, (q i - a i) at ht
  rw [Finset.sum_sub_distrib, hq.summable.tsum_sub hs, hq.tsum_eq] at ht
  refine (infinite_modes hw hw1 hp htail hq hf).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change ∑' i, a i ≤ (E - ∑ i ∈ s, q i) + ∑ i ∈ s, a i
  linarith

end Lorentz.Smooth
