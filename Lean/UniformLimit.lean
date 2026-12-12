import WeakLimit
import PolyFourier

/-!
Uniform local interpolation estimates pass to weak limits of probability laws.
On each bounded physical domain, dominated convergence gives strong L² convergence.
Continuity of the interpolation norm on that L² space then preserves the exact
squared estimate, both for bounded continuous test functions and under L² density.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction

noncomputable section
namespace Lorentz
open Lorentz.Norm

variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {p U : ℝ}

/-- Dominated convergence in L² for bounded functions on a finite physical domain. -/
private theorem bounded_toLp_tendsto {ρ : Measure (Space d)} [IsFiniteMeasure ρ]
    {u : ℕ → Space d → ℂ} {v : Space d → ℂ}
    (hu : ∀ i, MemLp (u i) 2 ρ) (hv : MemLp v 2 ρ)
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (v x)))
    {M : ℝ} (hb : ∀ i x, ‖u i x - v x‖ ≤ M) :
    Tendsto (fun i => (hu i).toLp (u i)) atTop (𝓝 (hv.toLp v)) := by
  have hi : Tendsto (fun i => ∫ x, ‖u i x - v x‖ ^ (2:ℕ) ∂ρ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ := ρ) (F := fun i x => ‖u i x - v x‖ ^ (2:ℕ)) (f := fun _ => 0)
      (fun _ => M^2)
      (fun i => (((hu i).aestronglyMeasurable.sub hv.aestronglyMeasurable).norm.pow 2))
      (integrable_const _)
      (fun i => .of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb i x) 2)
      (.of_forall fun x => by
        simpa using (((ht x).sub_const (v x)).norm.pow 2))
    simpa using h
  have hd (i : ℕ) : dist ((hu i).toLp (u i)) (hv.toLp v) =
      Real.sqrt (∫ x, ‖u i x - v x‖ ^ (2:ℕ) ∂ρ) := by
    rw [dist_eq_norm, ← (hu i).toLp_sub hv, Lp.norm_toLp]
    change lpNorm (u i - v) 2 ρ = _
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      ((hu i).sub hv).aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [hd]
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hi

/-- Both changes of the source law and L² approximation of the test function
use this same continuity statement on the physical domain. -/
private theorem local_energy_limit (P : Spec) {Q : Set (Space d)} (hb : Bornology.IsBounded Q)
    {ν : ℕ → ProbabilityMeasure (Space d)} {f : ℕ → Space d → ℂ} {g : Space d → ℂ}
    (hf : ∀ i, MemLp (f i) 2 (ν i : Measure (Space d)))
    (hg : MemLp g 2 (μ : Measure (Space d)))
    (hn : Tendsto (fun i => lpNorm (f i) 2 (ν i : Measure (Space d))) atTop
      (𝓝 (lpNorm g 2 (μ : Measure (Space d)))))
    (ht : ∀ x, Tendsto (fun i => extension (ν i) (f i) x) atTop (𝓝 (extension μ g x)))
    (he : ∀ i, Xsq (volume.restrict Q) P.r P.u P.v P.w (extension (ν i) (f i)) ≤
      U * (lpNorm (f i) 2 (ν i : Measure (Space d)))^2) :
    Xsq (volume.restrict Q) P.r P.u P.v P.w (extension μ g) ≤
      U * (lpNorm g 2 (μ : Measure (Space d)))^2 := by
  let _ : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hn.bddAbove_range
  have hL := bounded_toLp_tendsto (fun i => extension_local_mem (hf i) hb)
    (extension_local_mem hg hb) ht (M := M + lpNorm g 2 (μ : Measure (Space d)))
    (fun i x => (norm_sub_le _ _).trans <| add_le_add
      ((norm_extension_le (hf i) x).trans (hM (mem_range_self i))) (norm_extension_le hg x))
  have hX := (((equivX (volume.restrict Q) P).continuous.tendsto _).comp hL).norm.pow 2
  simp only [Function.comp_apply, equivX_toLp_sq] at hX
  exact le_of_tendsto_of_tendsto hX ((hn.pow 2).const_mul U) (.of_forall he)

/-- Weak closure for any admissible interpolation specification. -/
theorem local_weak_limit_spec (P : Spec) {Q : Set (Space d)} (hb : Bornology.IsBounded Q)
    {ν : ℕ → ProbabilityMeasure (Space d)} (ht : Tendsto ν atTop (𝓝 μ))
    (h : ∀ i f, MemLp f 2 (ν i : Measure (Space d)) →
      Xsq (volume.restrict Q) P.r P.u P.v P.w (extension (ν i) f) ≤
        U * (lpNorm f 2 (ν i : Measure (Space d)))^2)
    (g : Space d → ℂ) (hg : MemLp g 2 (μ : Measure (Space d))) :
    Xsq (volume.restrict Q) P.r P.u P.v P.w (extension μ g) ≤
      U * (lpNorm g 2 (μ : Measure (Space d)))^2 := by
  obtain ⟨f,hn,hf⟩ := bc_approx hg
  refine local_energy_limit P hb (ν := fun _ => μ) (f := fun i => ⇑(f i))
    (fun i => bc_mem μ (f i)) hg hn hf ?_
  intro j
  exact local_energy_limit P hb (ν := ν) (f := fun _ => ⇑(f j))
    (fun i => bc_mem (ν i) (f j)) (bc_mem μ (f j))
    (bc_lpNorm_tendsto ht (f j)) (extension_tendsto ht (f j))
    (fun i => h i _ (bc_mem (ν i) (f j)))

theorem uniform_weak_limit {ν : ℕ → ProbabilityMeasure (Space d)}
    (hp : 2 < p) (ht : Tendsto ν atTop (𝓝 μ)) {U : ℝ}
    (h : ∀ i, UniformEstimate (ν i : Measure (Space d)) p U) :
    UniformEstimate (μ : Measure (Space d)) p U := by
  intro Q hQ hb
  exact local_weak_limit_spec (Net.expSpec hp) hb ht (U := U) (fun i => h i Q hQ hb)

theorem uniform_weak_limitP {ν : ℕ → ProbabilityMeasure (Space d)}
    (hp : 2 < p) (ht : Tendsto ν atTop (𝓝 μ)) {U : ℝ}
    (h : ∀ i, UniformEstimateP (ν i : Measure (Space d)) p U) :
    UniformEstimateP (μ : Measure (Space d)) p U := by
  intro Q hQ hb
  exact local_weak_limit_spec (Net.linSpecP hp) hb ht (U := U) (fun i => h i Q hQ hb)

end Lorentz
