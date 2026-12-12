import WeakExtension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The probability with density |φ|² and its isometric embedding into Lebesgue L².
For a source function measurable only for the weighted law we first choose a
strongly measurable representative, then multiply it by the conjugate of φ.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate
namespace Lorentz.Smooth

variable {d : ℕ} {φ : Space d → ℂ}

def bumpDensity (φ : Space d → ℂ) (z : Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖φ z‖ ^ 2)

lemma bumpDensity_measurable (hc : Continuous φ) : Measurable (bumpDensity φ) :=
  (hc.norm.pow 2).measurable.ennreal_ofReal

lemma bumpDensity_finite (φ : Space d → ℂ) :
    ∀ᵐ z ∂volume, bumpDensity φ z < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top

@[simp] lemma bumpDensity_real (φ : Space d → ℂ) (z : Space d) :
    (bumpDensity φ z).toReal = ‖φ z‖ ^ 2 :=
  ENNReal.toReal_ofReal (sq_nonneg _)

lemma bump_integrable (hn : (∫ z, ‖φ z‖ ^ 2) = 1) :
    Integrable (fun z => ‖φ z‖ ^ 2) volume := by
  by_contra h
  exact zero_ne_one ((integral_undef h).symm.trans hn)

def bumpLaw (φ : Space d → ℂ) (hn : (∫ z, ‖φ z‖ ^ 2) = 1) :
    ProbabilityMeasure (Space d) :=
  ⟨volume.withDensity (bumpDensity φ), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal (bump_integrable hn)
      (.of_forall fun _ => sq_nonneg _)).symm.trans (by rw [hn, ENNReal.ofReal_one])⟩⟩

lemma bumpLaw_support (hc : Continuous φ) (hn : (∫ z, ‖φ z‖ ^ 2) = 1)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) :
    (bumpLaw φ hn : Measure (Space d)).support ⊆ Metric.closedBall 0 (1/2) := by
  refine Measure.support_subset_of_isClosed Metric.isClosed_closedBall ?_
  change ∀ᵐ z ∂volume.withDensity (bumpDensity φ), z ∈ Metric.closedBall 0 (1/2)
  rw [ae_withDensity_iff (bumpDensity_measurable hc)]
  refine .of_forall fun z h => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! ht
  exact h (by simp [bumpDensity, hs z (by linarith)])

def modulation (φ : Space d → ℂ) (x z : Space d) : ℂ := phase x z * φ z

lemma modulation_norm (φ : Space d → ℂ) (x z : Space d) :
    ‖modulation φ x z‖ = ‖φ z‖ := by simp [modulation]

lemma modulation_mem (hc : Continuous φ) (hn : (∫ z, ‖φ z‖ ^ 2) = 1) (x : Space d) :
    MemLp (modulation φ x) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm
    ((continuous_phase x).mul hc).aestronglyMeasurable).mpr ?_
  simpa [modulation,norm_mul] using bump_integrable hn

lemma modulation_support (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (x z : Space d)
    (hz : z ∉ Metric.closedBall (0 : Space d) (1/4)) : modulation φ x z = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  simp [modulation,hs z hz]

theorem exists_lift_bumpLaw (hc : Continuous φ) (hn : (∫ z, ‖φ z‖ ^ 2) = 1)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (g : Space d → ℂ)
    (hg : MemLp g 2 (bumpLaw φ hn : Measure (Space d))) :
    ∃ F : Space d → ℂ, MemLp F 2 volume ∧
      (∀ z, z ∉ Metric.closedBall (0 : Space d) (1/4) → F z = 0) ∧
      (∫ z, ‖F z‖ ^ 2) = (∫ z, ‖g z‖ ^ 2 ∂(bumpLaw φ hn : Measure (Space d))) ∧
      ∀ x, (∫ z, F z * modulation φ x z) =
        ∫ z, phase x z * g z ∂(bumpLaw φ hn : Measure (Space d)) := by
  let g' := hg.aestronglyMeasurable.mk g
  have he : g =ᵐ[(bumpLaw φ hn : Measure (Space d))] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg' : MemLp g' 2 (volume.withDensity (bumpDensity φ)) := hg.ae_eq he
  let F := fun z => conj (φ z) * g' z
  have hF : StronglyMeasurable F := (Complex.continuous_conj.comp hc).stronglyMeasurable.mul
    hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hsq (z : Space d) : ‖F z‖ ^ 2 = (bumpDensity φ z).toReal • (‖g' z‖ ^ 2) := by
    simp [F, mul_pow]
  have hi : Integrable (fun z => ‖F z‖ ^ 2) volume := by
    simp_rw [hsq]
    exact (integrable_withDensity_iff_integrable_smul'
      (bumpDensity_measurable hc) (bumpDensity_finite φ)).mp
      ((memLp_two_iff_integrable_sq_norm hg'.aestronglyMeasurable).mp hg')
  refine ⟨F, (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr hi, ?_, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    simp [F, hs z hz]
  · refine Eq.trans ?_ (integral_congr_ae (he.symm.mono (fun z hz =>
      congrArg (fun w : ℂ => ‖w‖ ^ 2) hz)))
    simp_rw [hsq]
    exact (integral_withDensity_eq_integral_toReal_smul (bumpDensity_measurable hc)
      (bumpDensity_finite φ) _).symm
  · intro x
    refine Eq.trans ?_ (integral_congr_ae (he.symm.mono (fun z hz =>
      congrArg (fun w : ℂ => phase x z * w) hz)))
    change _ = ∫ z, phase x z * g' z ∂volume.withDensity (bumpDensity φ)
    rw [integral_withDensity_eq_integral_toReal_smul (bumpDensity_measurable hc)
      (bumpDensity_finite φ)]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    dsimp only
    rw [bumpDensity_real, Complex.real_smul, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    unfold F modulation
    ring

end Lorentz.Smooth
