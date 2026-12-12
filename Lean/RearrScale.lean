import RearrX

open MeasureTheory Lorentz.Norm
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
variable {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} {p : ℝ}
  {W : ℕ → ℝ} {r : ℝ≥0∞}

def expWeight (k : ℕ) : ℝ := Real.exp (Real.sqrt k)

lemma expWeight_pos (k : ℕ) : 0 < expWeight k := Real.exp_pos _

lemma expWeight_mono : Monotone expWeight := by
  intro i j hij
  exact Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hij))

lemma expWeight_add_le (m n : ℕ) : expWeight (m+n) ≤ expWeight m * expWeight n := by
  unfold expWeight
  rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_add]
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [show 0 ≤ 2 * Real.sqrt m * Real.sqrt n by positivity]

lemma scaleCoeff_add_le (hW : ∀ k, 0 ≤ W k)
    (ha : ∀ i j, W (i+j) ≤ W i * W j) (p : ℝ) (m n : ℕ) :
    scaleCoeff W p (m+n) ≤ scaleCoeff W p m * scaleCoeff W p n := by
  unfold scaleCoeff
  rw [pow_add, Real.mul_rpow (by positivity) (by positivity), ← mul_pow, mul_mul_mul_comm (W m)]
  exact pow_le_pow_left₀ (mul_nonneg (hW _) (by positivity))
    (mul_le_mul_of_nonneg_right (ha _ _) (by positivity)) _

lemma scaleCoeff_rpow (W : ℕ → ℝ) (p : ℝ) (k : ℕ) :
    scaleCoeff W p k = (W k)^2 * (((2:ℝ)^(1/p))^k)^2 := by
  unfold scaleCoeff
  rw [mul_pow, ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 2),
    mul_comm (k:ℝ), Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 2)]

lemma rightCoeff_rpow (hp : 2 < p) (k : ℕ) :
    rightCoeff (ENNReal.ofReal (2*p)) k = (((2:ℝ)^(1/p))^k)⁻¹ := by
  have hp0 : 0 < p := by linarith
  unfold rightCoeff
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2*p), show (2:ℝ)/(2*p)=1/p by field_simp,
      Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 2),
      mul_comm (k:ℝ), Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 2)]

lemma lpNorm_sq_le_volume (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hr : r ≠ 0) (hrf : r ≠ ∞) :
    lpNorm f r μ ^ 2 ≤ μ.real Set.univ ^ (2/r.toReal) := by
  have he : eLpNorm f r μ ≤ eLpNorm (fun _ : X => (1:ℝ)) r μ := by
    refine eLpNorm_mono_ae hfm ?_
    filter_upwards [hf] with x hx
    simpa using hx
  have hb := ENNReal.toReal_mono (memLp_const (1:ℝ) (μ := μ) (p := r)).eLpNorm_ne_top he
  rw [toReal_eLpNorm, toReal_eLpNorm, lpNorm_const' hr hrf, norm_one, one_mul] at hb
  refine (pow_le_pow_left₀ lpNorm_nonneg hb 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, div_eq_mul_inv, mul_comm]

end Lorentz.Rearr
