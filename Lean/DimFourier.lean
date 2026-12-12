import WeakExtension
import GreedLDual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The phase dictionary and the extension operator

The spatial measure ρ can be any finite measure, in particular Lebesgue measure
restricted to a finite-volume set. To identify the Bochner integral in L², we
test against every indicator and use scalar Fubini. This does not evaluate
pointwise representatives via a putative bounded evaluation functional on L².
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace Lorentz.Geom

variable {d : ℕ} (ρ : Measure (Space d)) [IsFiniteMeasure ρ]

theorem continuous_phase_left (ξ : Space d) : Continuous (fun x => phase x ξ) := by
  unfold phase
  fun_prop

theorem phase_mem (ξ : Space d) : MemLp (fun x => phase x ξ) 2 ρ :=
  MemLp.of_bound (continuous_phase_left ξ).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_phase x ξ).le)

/-- The feature associated to frequency ξ on a finite spatial measure. -/
def phaseVector (ξ : Space d) : Lp ℂ 2 ρ :=
  (phase_mem ρ ξ).toLp (fun x => phase x ξ)

theorem phaseVector_ae (ξ : Space d) :
    ⇑(phaseVector ρ ξ) =ᵐ[ρ] (fun x => phase x ξ) :=
  (phase_mem ρ ξ).coeFn_toLp

theorem norm_phaseVector_sq (ξ : Space d) : ‖phaseVector ρ ξ‖ ^ 2 = ρ.real univ := by
  rw [← Net.coeff_sq]
  calc
    _ = ∫ _x, (1 : ℝ) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [phaseVector_ae ρ ξ] with x hx
      simp only [hx, norm_phase, one_pow]
    _ = _ := by rw [integral_const, smul_eq_mul, mul_one]

theorem norm_phaseVector (ξ : Space d) : ‖phaseVector ρ ξ‖ = Real.sqrt (ρ.real univ) := by
  rw [← norm_phaseVector_sq ρ ξ, Real.sqrt_sq (norm_nonneg _)]

theorem dist_phaseVector_sq (ξ η : Space d) :
    dist (phaseVector ρ ξ) (phaseVector ρ η) ^ 2 =
      ∫ x, ‖phase x ξ - phase x η‖ ^ 2 ∂ρ := by
  rw [dist_eq_norm, ← Net.coeff_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (phaseVector ρ ξ) (phaseVector ρ η), phaseVector_ae ρ ξ,
    phaseVector_ae ρ η] with x hx hξ hη
  simp only [hx, Pi.sub_apply, hξ, hη]

theorem continuous_phaseVector : Continuous (phaseVector ρ) := by
  rw [continuous_iff_continuousAt]
  intro η
  let F (ξ x : Space d) : ℝ := ‖phase x ξ - phase x η‖ ^ 2
  have hc : Continuous (fun ξ => ∫ x, F ξ x ∂ρ) := by
    apply continuous_of_dominated (bound := fun _ => (4 : ℝ))
    · exact fun ξ => (((continuous_phase_left ξ).sub
        (continuous_phase_left η)).norm.pow 2).aestronglyMeasurable
    · intro ξ
      refine Eventually.of_forall fun x => ?_
      have hu := norm_sub_le (phase x ξ) (phase x η)
      rw [norm_phase, norm_phase] at hu
      dsimp only [F]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by norm_num)
    · exact integrable_const _
    · exact Eventually.of_forall fun x =>
        (((continuous_phase x).sub continuous_const).norm.pow 2)
  have hd : Continuous (fun ξ => dist (phaseVector ρ ξ) (phaseVector ρ η)) := by
    have he : (fun ξ => dist (phaseVector ρ ξ) (phaseVector ρ η)) =
        (fun ξ => Real.sqrt (∫ x, F ξ x ∂ρ)) := by
      funext ξ
      rw [← dist_phaseVector_sq, Real.sqrt_sq dist_nonneg]
    rw [he]
    exact hc.sqrt
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simpa only [dist_self] using hd.tendsto η

variable (ν : Measure (Space d)) [IsFiniteMeasure ν] {g : Space d → ℂ}

theorem phaseVector_mem : MemLp (phaseVector ρ) 2 ν :=
  MemLp.of_bound (continuous_phaseVector ρ).aestronglyMeasurable
    (Real.sqrt (ρ.real univ)) (Eventually.of_forall fun ξ => (norm_phaseVector ρ ξ).le)

theorem phaseVector_integrable (hg : MemLp g 2 ν) :
    Integrable (fun ξ => g ξ • phaseVector ρ ξ) ν :=
  Net.synthesis_integrable (phaseVector_mem ρ ν) hg

theorem phase_prod_integrable (hg : MemLp g 2 ν) :
    Integrable (fun z : Space d × Space d => phase z.1 z.2 * g z.2) (ρ.prod ν) := by
  have hc : Continuous (fun z : Space d × Space d => phase z.1 z.2) := by
    unfold phase
    fun_prop
  exact ((hg.integrable (by norm_num)).comp_snd ρ).bdd_mul hc.aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun z => (norm_phase z.1 z.2).le)

/-- Indicator tests identify the L² Bochner integral as the scalar Fourier extension. -/
theorem extension_ae_integral (hg : MemLp g 2 ν) :
    ⇑(∫ ξ, g ξ • phaseVector ρ ξ ∂ν) =ᵐ[ρ] extension ν g := by
  have hi := phaseVector_integrable ρ ν hg
  have hj : Integrable (extension ν g) ρ := (phase_prod_integrable ρ ν hg).integral_prod_left
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    ((Lp.memLp _).integrable (by norm_num)) hj
  intro s hs hfin
  have hprod : Integrable (Function.uncurry fun x ξ => phase x ξ * g ξ) ((ρ.restrict s).prod ν) :=
    phase_prod_integrable (ρ.restrict s) ν hg
  rw [← L2.inner_indicatorConstLp_one hs hfin.ne, ← integral_inner hi]
  unfold extension
  rw [integral_integral_swap hprod]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inner_smul_right, L2.inner_indicatorConstLp_one, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (phaseVector_ae ρ ξ)] with x hx
  simp only [hx, mul_comm]

theorem synthesis_ae_extension (hg : MemLp g 2 ν) :
    ⇑(Net.synthesis (phaseVector_mem ρ ν) (hg.toLp g)) =ᵐ[ρ] extension ν g := by
  rw [Net.synthesis_on_functions]
  exact extension_ae_integral ρ ν hg

end Lorentz.Geom
