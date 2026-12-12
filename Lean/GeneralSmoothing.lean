import FrameBuild
import PolyEmpirical

/-!
## The smoothing estimate for arbitrary input probabilities

Use a single globally measurable representative of the source function on
the smoothed space. Taking the Fourier coefficients of the lifted fibres
then gives measurable functions of the original variable. Parseval controls
their L² norms. This removes any support restriction on the input law.
-/
noncomputable section
open MeasureTheory Filter Lorentz.Geom
open scoped ComplexConjugate
namespace Lorentz.Smooth

variable {d : ℕ} {ρ ν σ : ProbabilityMeasure (Space d)}
  {φ : Space d → ℂ} {p h L U C : ℝ} {b A : ℕ}

private def liftFibre (φ f : Space d → ℂ) (z : Space d) : ℂ := conj (φ z) * f z

/-- For a strongly measurable fibre we identify the actual coefficients,
without making a separate choice of representative on each fibre. -/
private theorem lifted_parseval (hφ : Continuous φ)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (hn : (∫ z, ‖φ z‖ ^ 2) = 1)
    {f : Space d → ℂ} (hfm : StronglyMeasurable f)
    (hf : MemLp f 2 (bumpLaw φ hn : Measure (Space d))) :
    HasSum (fun i => ‖coef (liftFibre φ f) i‖ ^ 2)
      (∫ z, ‖f z‖ ^ 2 ∂(bumpLaw φ hn : Measure (Space d))) ∧
    ∀ x, HasSum (fun i => translatedMode φ i x * coef (liftFibre φ f) i)
      (∫ z, phase x z * f z ∂(bumpLaw φ hn : Measure (Space d))) := by
  have hF : StronglyMeasurable (liftFibre φ f) :=
    (Complex.continuous_conj.comp hφ).stronglyMeasurable.mul hfm
  have hsq (z : Space d) :
      ‖liftFibre φ f z‖ ^ 2 = (bumpDensity φ z).toReal • (‖f z‖ ^ 2) := by
    simp [liftFibre, mul_pow]
  have hf' : MemLp (liftFibre φ f) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
    simp_rw [hsq]
    exact (integrable_withDensity_iff_integrable_smul'
      (bumpDensity_measurable hφ) (bumpDensity_finite φ)).mp
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  have hzero : ∀ z, z ∉ Metric.closedBall (0 : Space d) (1/4) → liftFibre φ f z = 0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    simp [liftFibre, hs z hz]
  constructor
  · have h := hasSum_sq_coef hf' hzero
    simp_rw [hsq] at h
    rw [← integral_withDensity_eq_integral_toReal_smul (bumpDensity_measurable hφ)
      (bumpDensity_finite φ)] at h
    exact h
  · intro x
    have he : (∫ z, phase x z * f z ∂(bumpLaw φ hn : Measure (Space d))) =
        ∫ z, liftFibre φ f z * modulation φ x z := by
      change (∫ z, phase x z * f z ∂volume.withDensity (bumpDensity φ)) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (bumpDensity_measurable hφ) (bumpDensity_finite φ)]
      apply integral_congr_ae
      refine .of_forall fun z => ?_
      dsimp only
      rw [bumpDensity_real, Complex.real_smul, ← Complex.normSq_eq_norm_sq,
        ← Complex.mul_conj]
      unfold liftFibre modulation
      ring
    rw [he]
    refine (hasSum_prod_coef hf' (modulation_mem hφ hn x) hzero
      (modulation_support hs x)).congr_fun ?_
    exact fun _ => mul_comm _ _

/-- Measurability is taken before any integral or almost-everywhere
specialization in the input variable. -/
private theorem measurable_mode (hφ : Continuous φ) (h : ℝ) {g : Space d → ℂ}
    (hg : StronglyMeasurable g) (i : Mode d) :
    StronglyMeasurable (fun ξ => coef (liftFibre φ (fun z => g (ξ + h • z))) i) := by
  let F := fun q : Space d × Space d =>
    phase (latticeVec i) q.2 * (conj (φ q.2) * g (addNoise h q))
  have hF : StronglyMeasurable F :=
    ((continuous_phase (latticeVec i)).comp continuous_snd).stronglyMeasurable.mul
      (((Complex.continuous_conj.comp hφ).comp continuous_snd).stronglyMeasurable.mul
        (hg.comp_measurable (measurable_addNoise h)))
  exact hF.integral_prod_right' (ν := volume)

private theorem IsSmoothing.fibre_ae (hc : IsSmoothing ρ ν σ h)
    {f g : Space d → ℂ} (he : f =ᵐ[(σ : Measure (Space d))] g) :
    ∀ᵐ ξ ∂(ρ : Measure (Space d)), ∀ᵐ z ∂(ν : Measure (Space d)),
      f (ξ + h • z) = g (ξ + h • z) := by
  unfold IsSmoothing at hc
  rw [hc] at he
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (measurable_addNoise h).aemeasurable he)

private theorem IsSmoothing.fibre_energy (hc : IsSmoothing ρ ν σ h)
    {g : Space d → ℂ} (hg : MemLp g 2 (σ : Measure (Space d))) :
    Integrable (fun ξ => ∫ z, ‖g (ξ + h • z)‖ ^ 2 ∂(ν : Measure (Space d)))
      (ρ : Measure (Space d)) := by
  have hi := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  unfold IsSmoothing at hc
  rw [hc] at hi
  exact (hi.comp_measurable (measurable_addNoise h)).integral_prod_left

/-- Measurable coefficient fields for arbitrary input probabilities. -/
theorem bumpLaw_modes (hφ : Continuous φ)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (hn : (∫ z, ‖φ z‖ ^ 2) = 1)
    (hc : IsSmoothing ρ (bumpLaw φ hn) σ h)
    (g : Space d → ℂ) (hg : MemLp g 2 (σ : Measure (Space d))) :
    ∃ c : Mode d → Space d → ℂ, (∀ i, MemLp (c i) 2 (ρ : Measure (Space d))) ∧
      (∀ᵐ ξ ∂(ρ : Measure (Space d)), HasSum (fun i => ‖c i ξ‖^2)
        (∫ z, ‖g (ξ + h • z)‖^2 ∂(bumpLaw φ hn : Measure (Space d)))) ∧
      (∀ x, ∀ᵐ ξ ∂(ρ : Measure (Space d)), HasSum
        (fun i => translatedMode φ i (h • x) * c i ξ)
        (∫ z, phase (h • x) z * g (ξ + h • z) ∂(bumpLaw φ hn : Measure (Space d)))) := by
  let g' := hg.aestronglyMeasurable.mk g
  have hm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have he : g =ᵐ[(σ : Measure (Space d))] g' := hg.aestronglyMeasurable.ae_eq_mk
  let G := fun ξ z => g' (ξ + h • z)
  let c := fun i ξ => coef (liftFibre φ (G ξ)) i
  let E := fun ξ => ∫ z, ‖g (ξ + h • z)‖ ^ 2 ∂(bumpLaw φ hn : Measure (Space d))
  have hparse : ∀ᵐ ξ ∂(ρ : Measure (Space d)), HasSum (fun i => ‖c i ξ‖ ^ 2) (E ξ) ∧
      ∀ x, HasSum (fun i => translatedMode φ i x * c i ξ)
        (∫ z, phase x z * g (ξ + h • z) ∂(bumpLaw φ hn : Measure (Space d))) := by
    filter_upwards [hc.fibre_mem (hg.ae_eq he), hc.fibre_ae he] with ξ hξ heξ
    have hG : StronglyMeasurable (G ξ) :=
      hm.comp_measurable (show Measurable (fun z : Space d => ξ + h • z) by fun_prop)
    have hid := lifted_parseval hφ hs hn hG hξ
    constructor
    · have he' : E ξ = ∫ z, ‖G ξ z‖ ^ 2 ∂(bumpLaw φ hn : Measure (Space d)) :=
        integral_congr_ae (heξ.mono fun z hz => congrArg (fun w : ℂ => ‖w‖^2) hz)
      rw [he']
      exact hid.1
    · intro x
      have he' : (∫ z, phase x z * g (ξ + h • z) ∂(bumpLaw φ hn : Measure (Space d))) =
          ∫ z, phase x z * G ξ z ∂(bumpLaw φ hn : Measure (Space d)) :=
        integral_congr_ae (heξ.mono fun z hz => congrArg (fun w : ℂ => phase x z * w) hz)
      rw [he']
      exact hid.2 x
  refine ⟨c, ?_, hparse.mono fun _ hξ => hξ.1, fun x => hparse.mono fun _ hξ => hξ.2 _⟩
  intro i
  have hm' : StronglyMeasurable (c i) := measurable_mode hφ h hm i
  refine (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mpr
    ((hc.fibre_energy hg).mono_nonneg (hm'.norm.pow 2).aestronglyMeasurable
      (.of_forall fun _ => sq_nonneg _) ?_)
  filter_upwards [hparse] with ξ hξ
  exact (hξ.1.summable.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq hξ.1.tsum_eq

/-- Version of (14) for the exponential scale weight. -/
theorem Frame.smoothing_general (hφ : Continuous φ)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (hn : (∫ z, ‖φ z‖ ^ 2) = 1)
    (fr : Frame (bumpLaw φ hn) b C (translatedMode φ))
    (hb : d + 2 ≤ b) (hA : 2 * A ≤ b) (hp : 2 < p)
    (hh : 0 < h) (hL : 1 ≤ L) (hU : 0 ≤ U)
    (hl : LocalEstimate (ρ : Measure (Space d)) (cube (L/(2*h))) p U)
    (hc : IsSmoothing ρ (bumpLaw φ hn) σ h) :
    UniformEstimate (σ : Measure (Space d)) p
      ((1 + lossConst (Fin d) C b / L^A) * U) :=
  uniform_from_modes hh hL hp hU hb hA hl hc (translatedMode φ) fr.mass fr.decay
    (bumpLaw_modes hφ hs hn hc)

/-- Version of (14) for the polynomial scale weight. -/
theorem Frame.smoothing_generalP (hφ : Continuous φ)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (hn : (∫ z, ‖φ z‖ ^ 2) = 1)
    (fr : Frame (bumpLaw φ hn) b C (translatedMode φ))
    (hb : d + 2 ≤ b) (hA : 2 * A ≤ b) (hp : 2 < p)
    (hh : 0 < h) (hL : 1 ≤ L) (hU : 0 ≤ U)
    (hl : LocalEstimateP (ρ : Measure (Space d)) (cube (L/(2*h))) p U)
    (hc : IsSmoothing ρ (bumpLaw φ hn) σ h) :
    UniformEstimateP (σ : Measure (Space d)) p
      ((1 + lossConst (Fin d) C b / L^A) * U) :=
  uniform_from_modesP hh hL hp hU hb hA hl hc (translatedMode φ) fr.mass fr.decay
    (bumpLaw_modes hφ hs hn hc)

/-- One loss constant for every input probability, bandwidth, exponent p > 2,
and both weights. The input cube has side length L/h. The radial cutoff of φ
is 1/4, as in the Fourier frame construction. -/
theorem general_smoothing (φ : SchwartzMap (Space d) ℂ)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (hn : (∫ z, ‖φ z‖ ^ 2) = 1) (a : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (ρ : ProbabilityMeasure (Space d)) (h : ℝ), 0 < h →
      ∃ σ : ProbabilityMeasure (Space d), IsSmoothing ρ (bumpLaw φ hn) σ h ∧
        ∀ p L U : ℝ, 2 < p → 1 ≤ L → 0 ≤ U →
        (LocalEstimate (ρ : Measure (Space d)) (cube (L/(2*h))) p U →
          UniformEstimate (σ : Measure (Space d)) p ((1 + B / L^a) * U)) ∧
        (LocalEstimateP (ρ : Measure (Space d)) (cube (L/(2*h))) p U →
          UniformEstimateP (σ : Measure (Space d)) p ((1 + B / L^a) * U)) := by
  obtain ⟨A,hA⟩ := exists_nat_gt a
  let b := max (d+2) (2*A)
  obtain ⟨C,_,fr⟩ := all_frames_of_bump φ hs hn b
  let B := lossConst (Fin d) C b
  have hB : 0 ≤ B := by
    have hd : 0 ≤ latticeConst (Fin d) := latticeConst_nonneg
    unfold B lossConst
    dsimp
    positivity
  refine ⟨B+1, by positivity, fun ρ h hh => ?_⟩
  let σ : ProbabilityMeasure (Space d) :=
    ⟨Measure.map (addNoise h) ((ρ : Measure (Space d)).prod
      (bumpLaw φ hn : Measure (Space d))), inferInstance⟩
  have hc : IsSmoothing ρ (bumpLaw φ hn) σ h := rfl
  refine ⟨σ,hc,?_⟩
  intro p L U hp hL hU
  have hcomp : (1 + B / L^A) * U ≤ (1 + (B+1) / L^a) * U := by
    have hcmp : L ^ a ≤ L ^ A := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL hA.le
    have hL0 := zero_lt_one.trans_le hL
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (div_le_div₀ (by positivity) (le_add_of_nonneg_right zero_le_one)
        (by positivity) hcmp)) hU
  constructor
  · intro hl Q hQ hbd g hg
    have hest := Frame.smoothing_general φ.continuous hs hn fr
      (le_max_left _ _) (le_max_right _ _) hp hh hL hU hl hc Q hQ hbd g hg
    exact hest.trans (mul_le_mul_of_nonneg_right hcomp (sq_nonneg _))
  · intro hl Q hQ hbd g hg
    have hest := Frame.smoothing_generalP φ.continuous hs hn fr
      (le_max_left _ _) (le_max_right _ _) hp hh hL hU hl hc Q hQ hbd g hg
    exact hest.trans (mul_le_mul_of_nonneg_right hcomp (sq_nonneg _))

#print axioms general_smoothing

end Lorentz.Smooth
