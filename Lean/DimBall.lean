import WeakExtension

/-!
# Testing the Fourier extension on the indicator of a closed ball

After multiplication by a unit phase at the center, the integrand has real
part at least one half throughout the ball in the stated frequency range.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal InnerProductSpace

noncomputable section

namespace Lorentz.Geom

variable {d : ℕ}

theorem indicator_one_mem (μ : ProbabilityMeasure (Space d)) {s : Set (Space d)}
    (hs : MeasurableSet s) :
    MemLp (s.indicator (fun _ => (1 : ℂ))) 2 (μ : Measure (Space d)) :=
  MemLp.indicator hs.nullMeasurableSet (memLp_const _)

theorem lpNorm_indicator_one_sq (μ : ProbabilityMeasure (Space d)) {s : Set (Space d)}
    (hs : MeasurableSet s) :
    lpNorm (s.indicator (fun _ => (1 : ℂ))) 2 (μ : Measure (Space d)) ^ 2 =
      (μ : Measure (Space d)).real s := by
  have hpoint (x : Space d) :
      ‖s.indicator (fun _ => (1 : ℂ)) x‖ ^ (2 : ℝ) = s.indicator (1 : Space d → ℝ) x := by
    by_cases hx : x ∈ s <;> simp [hx]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (indicator_one_mem μ hs).aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp_rw [hpoint]
  rw [integral_indicator_one hs, ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]

private theorem phase_demodulate (x ξ y : Space d) :
    phase x ξ * phase x (-y) = phase x (ξ - y) := by
  unfold phase
  rw [inner_neg_right, inner_sub_right, ← Complex.exp_add, mul_neg, mul_sub,
    Complex.ofReal_neg, Complex.ofReal_sub, neg_mul, sub_mul, sub_eq_add_neg]

private theorem phase_re_lower (x ξ y : Space d) (r : ℝ) (hr : 0 < r)
    (hx : ‖x‖ ≤ (16 * r)⁻¹) (hξ : ξ ∈ closedBall y r) :
    (1 : ℝ) / 2 ≤ (phase x (ξ - y)).re := by
  have hprod : ‖x‖ * (16 * r) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 16 * r)).mp
    (by rw [one_div]; exact hx)
  have hdist : ‖ξ - y‖ ≤ r := by
    rw [← dist_eq_norm]
    exact mem_closedBall.mp hξ
  have hi : |⟪x, ξ - y⟫_ℝ| ≤ (1 : ℝ) / 16 := by
    refine (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hdist (norm_nonneg x)).trans ?_)
    nlinarith
  have ha : |2 * Real.pi * ⟪x, ξ - y⟫_ℝ| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    linarith [Real.pi_pos]
  rw [phase, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three, ← Real.cos_abs (2 * _ * _)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha

/-- The demodulated indicator integral, for any measurable set. -/
theorem extension_indicator_demodulate (μ : ProbabilityMeasure (Space d)) (y x : Space d)
    {s : Set (Space d)} (hs : MeasurableSet s) :
    extension μ (s.indicator (fun _ => (1 : ℂ))) x * phase x (-y) =
      ∫ ξ in s, phase x (ξ - y) ∂(μ : Measure (Space d)) := by
  rw [extension, ← integral_mul_const, ← integral_indicator hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  by_cases hξ : ξ ∈ s <;> simp [hξ, phase_demodulate]

theorem ball_test (μ : ProbabilityMeasure (Space d)) (y x : Space d) (r : ℝ)
    (hr : 0 < r) (hx : ‖x‖ ≤ (16 * r)⁻¹) :
    (μ : Measure (Space d)).real (closedBall y r) / 2 ≤
      ‖extension μ ((closedBall y r).indicator (fun _ => (1 : ℂ))) x‖ := by
  let ν : Measure (Space d) := μ
  let s := closedBall y r
  have hs : MeasurableSet s := measurableSet_closedBall
  have hi : IntegrableOn (fun ξ => phase x (ξ - y)) s ν := by
    refine Integrable.of_bound ((continuous_phase x).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun ξ => (norm_phase x (ξ - y)).le
  calc
    ν.real s / 2 = ∫ _ξ in s, (1 : ℝ) / 2 ∂ν := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    _ ≤ ∫ ξ in s, (phase x (ξ - y)).re ∂ν := by
      exact setIntegral_mono_on (integrable_const _).integrableOn (Integrable.re hi)
        hs (fun ξ hξ => phase_re_lower x ξ y r hr hx hξ)
    _ = (∫ ξ in s, phase x (ξ - y) ∂ν).re := integral_re hi
    _ ≤ ‖∫ ξ in s, phase x (ξ - y) ∂ν‖ := Complex.re_le_norm _
    _ = _ := by
      rw [show ν = (μ : Measure (Space d)) from rfl,
        ← extension_indicator_demodulate μ y x hs, norm_mul, norm_phase, mul_one]

end Lorentz.Geom
