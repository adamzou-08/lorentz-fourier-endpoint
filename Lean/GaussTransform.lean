import WeakExtension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
The Gaussian energy identity in §7 for arbitrary Borel probability measures.
All Fourier phases are those of the extension operator. The inner transform
is the modulated Euclidean Gaussian in Mathlib, with scale π/R².
-/
noncomputable section
open MeasureTheory GaussianFourier
open scoped InnerProductSpace FourierTransform ComplexConjugate
namespace Lorentz
variable {d : ℕ} {R : ℝ}

private lemma gauss_factor (d : ℕ) (hR : 0 < R) :
    ((Real.pi : ℂ) / ((Real.pi / R ^ 2 : ℝ) : ℂ)) ^
      ((Module.finrank ℝ (Space d) : ℂ) / 2) = (↑(R ^ d) : ℂ) := by
  have h : (R ^ 2) ^ ((d : ℝ) / 2) = R ^ d := by
    rw [← Real.rpow_natCast_mul hR.le,
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by norm_num; ring, Real.rpow_natCast]
  have he : Real.pi / (Real.pi / R ^ 2) = R ^ 2 := by
    have := Real.pi_pos
    field_simp
  rw [← Complex.ofReal_div, he, ← h, Complex.ofReal_cpow (sq_nonneg _)]
  simp [Space]

private lemma gaussian_freq (hR : 0 < R) (y z : Space d) :
    (∫ x : Space d, (↑(Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) : ℂ) *
        (phase x y * conj (phase x z))) =
      (↑(R ^ d) : ℂ) * (↑(Real.exp (-Real.pi * R ^ 2 * ‖y-z‖ ^ 2)) : ℂ) := by
  have hb : 0 < ((Real.pi / R ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h := fourier_gaussian_innerProductSpace' hb y z
  rw [Real.fourier_eq', gauss_factor d hR] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    refine .of_forall fun x => ?_
    dsimp only
    simp only [phase, Complex.ofReal_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, smul_eq_mul, ← Complex.exp_add, real_inner_comm y x]
    congr 1
    push_cast
    ring
  · rw [Complex.ofReal_exp]
    congr 2
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp

private lemma gaussian_mem (d : ℕ) (hR : 0 < R) :
    Integrable (fun x : Space d => Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) volume := by
  have hr : 0 < Real.pi / R ^ 2 := by positivity
  have hn : (∫ x : Space d, Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) ≠ 0 := by
    simp_rw [show ∀ x : Space d, -Real.pi * ‖x‖ ^ 2 / R ^ 2 =
      -(Real.pi / R ^ 2) * ‖x‖ ^ 2 from fun _ => by ring]
    rw [integral_rexp_neg_mul_sq_norm hr]
    positivity
  by_contra h
  exact hn (integral_undef h)

private def gaussPhase (R : ℝ) (x : Space d) (p : Space d × Space d) : ℂ :=
  (↑(Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2)) : ℂ) * (phase x p.1 * conj (phase x p.2))

private lemma gaussPhase_integrable (ν : Measure (Space d)) [IsFiniteMeasure ν] (hR : 0 < R) :
    Integrable (Function.uncurry (gaussPhase (d := d) R)) (volume.prod (ν.prod ν)) := by
  have hc : Continuous (Function.uncurry (gaussPhase (d := d) R)) := by
    unfold Function.uncurry gaussPhase phase
    fun_prop
  refine ((gaussian_mem d hR).comp_fst (ν.prod ν)).mono' hc.aestronglyMeasurable ?_
  refine .of_forall fun p => ?_
  simp only [Function.uncurry, gaussPhase, norm_mul, Complex.norm_conj, norm_phase,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, le_refl]

private lemma gaussPhase_integral (ν : Measure (Space d)) [IsFiniteMeasure ν] (x : Space d) :
    (∫ p, gaussPhase R x p ∂ν.prod ν) =
      (↑(Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) * ‖extension ν (fun _ => 1) x‖ ^ 2) : ℂ) := by
  unfold gaussPhase
  rw [integral_const_mul, integral_prod_mul (phase x) (fun z => conj (phase x z)),
    integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  simp [extension]

theorem gauss_transform_finite (μ : Measure (Space d)) [IsFiniteMeasure μ] (hR : 0 < R) :
    (R ^ d)⁻¹ * (∫ x, Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) *
        ‖extension μ (fun _ => 1) x‖ ^ 2) =
      ∫ y, ∫ z, Real.exp (-Real.pi * R ^ 2 * ‖y-z‖ ^ 2)
        ∂μ ∂μ := by
  have hi := gaussPhase_integrable μ hR
  have h := integral_integral_swap hi
  simp_rw [gaussPhase_integral] at h
  have hprod : Integrable (fun p => ∫ x, gaussPhase R x p) (μ.prod μ) := hi.integral_prod_right
  rw [integral_complex_ofReal, integral_prod _ hprod] at h
  change _ = ∫ y, ∫ z, (∫ x, gaussPhase R x (y,z)) ∂μ ∂μ at h
  have hk (y z : Space d) : (∫ x, gaussPhase R x (y,z)) =
      (↑(R ^ d) : ℂ) * (↑(Real.exp (-Real.pi * R ^ 2 * ‖y-z‖ ^ 2)) : ℂ) :=
    gaussian_freq hR y z
  simp_rw [hk, integral_const_mul, integral_complex_ofReal] at h
  rw [← Complex.ofReal_mul] at h
  rw [inv_mul_eq_div, div_eq_iff (by positivity), mul_comm _ (R ^ d)]
  exact Complex.ofReal_injective h

theorem gauss_transform (ν : ProbabilityMeasure (Space d)) (hR : 0 < R) :
    (R ^ d)⁻¹ * (∫ x, Real.exp (-Real.pi * ‖x‖ ^ 2 / R ^ 2) *
        ‖extension (ν : Measure (Space d)) (fun _ => 1) x‖ ^ 2) =
      ∫ y, ∫ z, Real.exp (-Real.pi * R ^ 2 * ‖y-z‖ ^ 2)
        ∂(ν : Measure (Space d)) ∂(ν : Measure (Space d)) := by
  exact gauss_transform_finite (ν : Measure (Space d)) hR

end Lorentz
