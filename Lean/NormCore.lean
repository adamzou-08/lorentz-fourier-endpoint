import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Squared real interpolation functionals on a measure space. Trial decompositions
are ordinary functions, with no choice of representatives of elements of Lp.
The bound below uses a genuine infimum and never assumes minimizers.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Lorentz.Norm
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]

def cost (μ : Measure Ω) (r : ℝ≥0∞) (u v : ℝ) (a b : Ω → E) :=
  u * lpNorm a 2 μ ^ 2 + v * lpNorm b r μ ^ 2

def costs (μ : Measure Ω) (r : ℝ≥0∞) (u v : ℝ) (f : Ω → E) : Set ℝ :=
  {z | ∃ a b : Ω → E, MemLp a 2 μ ∧ MemLp b r μ ∧ f = a + b ∧ cost μ r u v a b = z}

def Dsq (μ : Measure Ω) (r : ℝ≥0∞) (u v : ℝ) (f : Ω → E) : ℝ :=
  sInf (costs μ r u v f)

def Xsq (μ : Measure Ω) (r : ℝ≥0∞) (u v w : ℕ → ℝ) (f : Ω → E) : ℝ :=
  ∑' k, w k * Dsq μ r (u k) (v k) f

variable {μ : Measure Ω} {r : ℝ≥0∞} {u v : ℝ} {f g a b : Ω → E}

lemma costs_nonempty (hf : MemLp f 2 μ) : (costs μ r u v f).Nonempty :=
  ⟨_,f,0,hf,MemLp.zero,by simp,rfl⟩

lemma cost_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ cost μ r u v a b := by
  unfold cost
  positivity

lemma Dsq_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : MemLp f 2 μ) :
    0 ≤ Dsq μ r u v f := by
  refine le_csInf (costs_nonempty hf) ?_
  rintro z ⟨a,b,_,_,_,rfl⟩
  exact cost_nonneg hu hv

lemma Dsq_le_cost (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : MemLp a 2 μ) (hb : MemLp b r μ)
    (eq : f = a + b) : Dsq μ r u v f ≤ cost μ r u v a b := by
  refine csInf_le (s := costs μ r u v f) ⟨0, ?_⟩ ⟨a,b,ha,hb,eq,rfl⟩
  rintro z ⟨a,b,_,_,_,rfl⟩
  exact cost_nonneg hu hv

lemma Dsq_le_left (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : MemLp f 2 μ) :
    Dsq μ r u v f ≤ u * lpNorm f 2 μ ^ 2 := by
  simpa [cost, lpNorm_zero] using Dsq_le_cost hu hv hf (MemLp.zero (p := r)) (add_zero f).symm

lemma Dsq_le_right (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : MemLp f r μ) :
    Dsq μ r u v f ≤ v * lpNorm f r μ ^ 2 := by
  simpa [cost, lpNorm_zero] using Dsq_le_cost hu hv MemLp.zero hf (zero_add f).symm

lemma near_decomp (r : ℝ≥0∞) (u v : ℝ) (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : Ω → E, MemLp a 2 μ ∧ MemLp b r μ ∧ f = a + b ∧
      cost μ r u v a b < Dsq μ r u v f + ε := by
  obtain ⟨_,⟨a,b,ha,hb,e,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
    (costs_nonempty (r := r) (u := u) (v := v) hf) (lt_add_of_pos_right _ hε)
  exact ⟨a,b,ha,hb,e,hlt⟩

lemma transfer_one (hf : MemLp f 2 μ) {c A B : ℝ} (hc : 0 ≤ c)
    (h : ∀ a b : Ω → E, MemLp a 2 μ → MemLp b r μ → f = a + b →
      A ≤ c * cost μ r u v a b + B) : A ≤ c * Dsq μ r u v f + B := by
  rcases hc.eq_or_lt with hc|hc
  · subst c
    simpa using h f 0 hf MemLp.zero (add_zero f).symm
  rw [← sub_le_iff_le_add, ← div_le_iff₀' hc]
  refine le_csInf (costs_nonempty hf) ?_
  rintro z ⟨a,b,ha,hb,e,rfl⟩
  rw [div_le_iff₀ hc, mul_comm, sub_le_iff_le_add]
  exact h a b ha hb e

lemma transfer_two (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {c d A : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ a b z t : Ω → E, MemLp a 2 μ → MemLp b r μ → f = a + b →
      MemLp z 2 μ → MemLp t r μ → g = z + t →
      A ≤ c * cost μ r u v a b + d * cost μ r u v z t) :
    A ≤ c * Dsq μ r u v f + d * Dsq μ r u v g := by
  refine transfer_one hf hc ?_
  intro a b ha hb e
  rw [add_comm]
  refine transfer_one hg hd ?_
  intro z t hz ht eg
  rw [add_comm]
  exact h a b z t ha hb e hz ht eg

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

lemma Dsq_smul_le (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : MemLp f 2 μ) (c : 𝕜) :
    Dsq μ r u v (c • f) ≤ ‖c‖ ^ 2 * Dsq μ r u v f := by
  rw [← add_zero (‖c‖ ^ 2 * _)]
  refine transfer_one hf (sq_nonneg _) ?_
  intro a b ha hb e
  have he : c • f = c • a + c • b := by rw [e, smul_add]
  refine (Dsq_le_cost hu hv (ha.const_smul c) (hb.const_smul c) he).trans_eq ?_
  simp only [cost, lpNorm_const_smul, coe_nnNorm]
  ring

lemma Dsq_smul (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : MemLp f 2 μ) (c : 𝕜) :
    Dsq μ r u v (c • f) = ‖c‖ ^ 2 * Dsq μ r u v f := by
  refine le_antisymm (Dsq_smul_le hu hv hf c) ?_
  by_cases hc : c = 0
  · simpa [hc] using Dsq_nonneg (r := r) hu hv (MemLp.zero (μ := μ) (p := 2) (ε := E))
  have h := Dsq_smul_le (r := r) hu hv (hf.const_smul c) c⁻¹
  rw [inv_smul_smul₀ hc, norm_inv, inv_pow, inv_mul_eq_div] at h
  exact (le_div_iff₀' (by positivity : 0 < ‖c‖ ^ 2)).mp h

end Lorentz.Norm
