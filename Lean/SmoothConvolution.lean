import SmoothSeries
import WeakExtension
import Mathlib.MeasureTheory.Integral.Prod

/-!
Smoothing by an actual convolution of probability measures.
For the Fourier basis of the auxiliary cube the two fibrewise Parseval
identities are inputs. Integration of the infinite expansions, including
the energy identity and the interchange with the extension, is proved here.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace Lorentz.Smooth

variable {d : ℕ} {ι : Type} [Countable ι]
  {ρ ν σ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}
  {c : ι → Space d → ℂ} {h : ℝ}

def addNoise (h : ℝ) (p : Space d × Space d) : Space d := p.1 + h • p.2

theorem measurable_addNoise (h : ℝ) : Measurable (addNoise (d := d) h) :=
  (show Continuous (addNoise (d := d) h) by unfold addNoise; fun_prop).measurable

/-- σ is the law of ξ + h z for independent ξ ∼ ρ and z ∼ ν. -/
def IsSmoothing (ρ ν σ : ProbabilityMeasure (Space d)) (h : ℝ) : Prop :=
  (σ : Measure (Space d)) =
    Measure.map (addNoise h) ((ρ : Measure (Space d)).prod (ν : Measure (Space d)))

theorem IsSmoothing.fubini {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : IsSmoothing ρ ν σ h) {f : Space d → E}
    (hf : Integrable f (σ : Measure (Space d))) :
    (∫ y, f y ∂(σ : Measure (Space d))) =
      ∫ ξ, ∫ z, f (ξ + h • z) ∂(ν : Measure (Space d)) ∂(ρ : Measure (Space d)) := by
  unfold IsSmoothing at hc
  rw [hc] at hf ⊢
  rw [integral_map (measurable_addNoise h).aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable (measurable_addNoise h))

theorem phase_addNoise (x ξ z : Space d) (h : ℝ) :
    phase x (ξ + h • z) = phase x ξ * phase (h • x) z := by
  unfold phase
  rw [← Complex.exp_add, inner_add_right, inner_smul_right, inner_smul_left]
  simp only [conj_trivial, mul_add, Complex.ofReal_add, add_mul]

theorem lpNorm_sq_integral {μ : Measure (Space d)} {f : Space d → ℂ}
    (hf : MemLp f 2 μ) :
    (lpNorm f 2 μ)^2 = ∫ ξ, ‖f ξ‖^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Fibrewise Parseval, integrated over the original probability. -/
theorem energy_integral (hc : IsSmoothing ρ ν σ h)
    (hg : MemLp g 2 (σ : Measure (Space d)))
    (hm : ∀ i, MemLp (c i) 2 (ρ : Measure (Space d)))
    (hen : ∀ᵐ ξ ∂(ρ : Measure (Space d)), HasSum (fun i => ‖c i ξ‖^2)
      (∫ z, ‖g (ξ + h • z)‖^2 ∂(ν : Measure (Space d)))) :
    HasSum (fun i => (lpNorm (c i) 2 (ρ : Measure (Space d)))^2)
      ((lpNorm g 2 (σ : Measure (Space d)))^2) := by
  let U := fun ξ => ∫ z, ‖g (ξ + h • z)‖^2 ∂(ν : Measure (Space d))
  have hgi : Integrable (fun ξ => ‖g ξ‖^2) (σ : Measure (Space d)) := by
    apply MemLp.integrable_norm_pow (p := 2) _ (by decide)
    simpa using hg
  have hu : Integrable U (ρ : Measure (Space d)) := by
    unfold IsSmoothing at hc
    rw [hc] at hgi
    exact (hgi.comp_measurable (measurable_addNoise h)).integral_prod_left
  have hs : Integrable (fun ξ => ∑' i, ‖c i ξ‖^2) (ρ : Measure (Space d)) := by
    apply hu.congr
    filter_upwards [hen] with ξ hξ
    exact hξ.tsum_eq.symm
  rw [lpNorm_sq_integral hg, hc.fubini hgi]
  simp_rw [lpNorm_sq_integral (hm _)]
  exact hasSum_integral_of_dominated_convergence (fun i ξ => ‖c i ξ‖^2)
    (fun i => (hm i).aestronglyMeasurable.norm.pow 2)
    (fun i => .of_forall fun ξ => (Real.norm_of_nonneg (sq_nonneg ‖c i ξ‖)).le)
    (hen.mono fun _ hξ => hξ.summable) hs hen

/-- Integrate the Fourier pairing. The two ℓ² identities imply absolute
summability of the integrated mode norms. -/
theorem expansion_integral (hc : IsSmoothing ρ ν σ h)
    (hg : MemLp g 2 (σ : Measure (Space d)))
    (hm : ∀ i, MemLp (c i) 2 (ρ : Measure (Space d)))
    (hen : ∀ᵐ ξ ∂(ρ : Measure (Space d)), HasSum (fun i => ‖c i ξ‖^2)
      (∫ z, ‖g (ξ + h • z)‖^2 ∂(ν : Measure (Space d))))
    (x : Space d) {ψ : ι → ℂ}
    (hψ : HasSum (fun i => ‖ψ i‖^2) 1)
    (hpair : ∀ᵐ ξ ∂(ρ : Measure (Space d)), HasSum (fun i => ψ i * c i ξ)
      (∫ z, phase (h • x) z * g (ξ + h • z) ∂(ν : Measure (Space d)))) :
    extension σ g x = ∑' i, ψ i * extension ρ (c i) x := by
  let U := fun i ξ => ψ i * (phase x ξ * c i ξ)
  have hi (i : ι) : Integrable (U i) (ρ : Measure (Space d)) :=
    (extension_int (hm i) x).const_mul (ψ i)
  have hq := energy_integral hc hg hm hen
  have hs : Summable (fun i => ∫ ξ, ‖U i ξ‖ ∂(ρ : Measure (Space d))) := by
    let w := fun i => ((lpNorm (c i) 2 (ρ : Measure (Space d))) : ℂ)
    have hw (i : ι) : ‖w i‖^2 ≤ (lpNorm (c i) 2 (ρ : Measure (Space d)))^2 := by
      simp [w, Complex.norm_real, Real.norm_eq_abs]
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      ?_ (absolute_modes hψ hq hw)
    intro i
    simp only [U, norm_mul, norm_phase, one_mul, integral_const_mul, w,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg lpNorm_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← lpNorm_one_eq_integral_norm (hm i).aestronglyMeasurable]
    exact ENNReal.toReal_mono (hm i).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2))
  calc
    extension σ g x = ∫ ξ, ∫ z, phase x (ξ + h • z) * g (ξ + h • z)
        ∂(ν : Measure (Space d)) ∂(ρ : Measure (Space d)) := hc.fubini (extension_int hg x)
    _ = ∫ ξ, ∑' i, U i ξ ∂(ρ : Measure (Space d)) := by
      apply integral_congr_ae
      filter_upwards [hpair] with ξ hξ
      have he (i : ι) : U i ξ = phase x ξ * (ψ i * c i ξ) := mul_left_comm _ _ _
      simp_rw [phase_addNoise, mul_assoc, integral_const_mul, he, tsum_mul_left, hξ.tsum_eq]
    _ = ∑' i, ∫ ξ, U i ξ ∂(ρ : Measure (Space d)) :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := by simp only [U, extension, integral_const_mul]

end Lorentz.Smooth
