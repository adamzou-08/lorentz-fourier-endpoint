import SmoothConvolution
import GreedLEmpirical

/-! The support of an empirically sampled law after adding bounded noise. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Classical

noncomputable section

namespace Lorentz.Geom

open Lorentz.Smooth

variable {d n : ℕ} {ρ ν σ : ProbabilityMeasure (Space d)} {h : ℝ}

theorem empirical_ae_centers (x : Fin n → Space d) :
    ∀ᵐ y ∂Net.empirical x, y ∈ Finset.univ.image x := by
  apply mem_ae_iff.mpr
  rw [Net.empirical, smul_apply, sum_apply]
  have hz (i : Fin n) :
      Measure.dirac (x i) {y | y ∈ Finset.univ.image x}ᶜ = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    exact fun hnot => hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rw [Finset.sum_eq_zero (fun i _ => hz i), smul_zero]

private theorem addNoise_support {τ : Measure (Space d)} {K : Set (Space d)}
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hK : IsClosed K)
    (hmem : ∀ᵐ y ∂τ, ∀ z ∈ closedBall (0 : Space d) (1/2), y + h • z ∈ K) :
    (Measure.map (addNoise h) (τ.prod (ν : Measure (Space d)))).support ⊆ K := by
  apply Measure.support_subset_of_isClosed hK
  rw [mem_ae_map_iff (measurable_addNoise h).aemeasurable hK.measurableSet]
  apply (Measure.ae_prod_iff_ae_ae (p := fun p => addNoise h p ∈ K)
    (hK.measurableSet.preimage (measurable_addNoise h))).mpr
  filter_upwards [hmem] with y hy
  filter_upwards [Measure.support_mem_ae (μ := (ν : Measure (Space d)))] with z hz
  exact hy z (hν hz)

/-- Smoothing a finite empirical law preserves the indicated finite ball cover. -/
theorem smooth_empirical_support (x : Fin n → Space d)
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2)) (hh : 0 < h) :
    (Measure.map (addNoise h) ((Net.empirical x).prod (ν : Measure (Space d)))).support ⊆
      ⋃ y ∈ Finset.univ.image x, closedBall y (h/2) := by
  refine addNoise_support hν (isClosed_biUnion_finset fun _ _ => isClosed_closedBall) ?_
  filter_upwards [empirical_ae_centers x] with y hy
  intro z hz
  refine Set.mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr ?_⟩
  rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hh.le]
  rw [mem_closedBall, dist_zero_right] at hz
  exact (mul_le_mul_of_nonneg_left hz hh.le).trans_eq (by ring)

theorem smooth_dirac_support
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2)) :
    (Measure.map (addNoise 1)
      ((Measure.dirac (0 : Space d)).prod (ν : Measure (Space d)))).support ⊆
        closedBall 0 (1/2) := by
  refine addNoise_support hν isClosed_closedBall ?_
  rw [ae_dirac_eq]
  exact fun z hz => by simpa using hz

theorem smoothed_empirical_support (x : Fin n → Space d)
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2)) (hh : 0 < h)
    (hρ : (ρ : Measure (Space d)) = Net.empirical x) (hc : IsSmoothing ρ ν σ h) :
    (σ : Measure (Space d)).support ⊆ ⋃ y ∈ Finset.univ.image x, closedBall y (h/2) := by
  unfold IsSmoothing at hc
  rw [hc,hρ]
  exact smooth_empirical_support x hν hh

theorem smoothed_dirac_support
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hρ : (ρ : Measure (Space d)) = Measure.dirac 0) (hc : IsSmoothing ρ ν σ 1) :
    (σ : Measure (Space d)).support ⊆ closedBall 0 1 := by
  unfold IsSmoothing at hc
  rw [hc,hρ]
  exact (smooth_dirac_support hν).trans (closedBall_subset_closedBall (by norm_num))

end Lorentz.Geom
