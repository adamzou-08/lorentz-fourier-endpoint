import RearrStageCoeff

noncomputable section
namespace Lorentz.Rearr
variable {α C : ℝ} {d : ℕ}

def stageLoss (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (scaleCoeff expWeight (2*(d:ℝ)/α) (stageM d α j) * ((stageEps α j)⁻¹)^3 *
     (1 + Real.log (stageN d α j : ℝ))^2) / (stageN d α j : ℝ)

def lossConstant (d : ℕ) (α : ℝ) : ℝ := coefficientConstant d α * (logConstant d α)^2

theorem lossConstant_pos (d : ℕ) (ha : 0 < α) : 0 < lossConstant d α :=
  mul_pos (coefficientConstant_pos d α) (pow_pos (logConstant_pos ha d) _)

theorem stageLoss_nonneg (d : ℕ) (α : ℝ) (j : ℕ) : 0 ≤ stageLoss d α j := by
  have he := stageEps_pos α j
  unfold stageLoss scaleCoeff
  positivity

/-- The exact sample size, including rounding up, absorbs all three losses. -/
theorem stageLoss_le (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    stageLoss d α j ≤ Lorentz.err (lossConstant d α) j := by
  have hn := stageN_ge_one ha d j
  have hn0 := zero_lt_one.trans_le hn
  have hu : stageUnrounded d α j ≤ (stageN d α j:ℝ) := Nat.le_ceil _
  have hj := stageJ_pos j
  have he := stageEps_pos α j
  have hw := expWeight_pos (stageD d j)
  have hc := coefficientConstant_pos d α
  have hlog := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hn))
    (stageN_log_le hd ha j) 2
  have hl := logConstant_pos ha d
  let H := (2:ℝ)^(α*((j:ℝ)+1)) * expWeight (stageD d j)^2
  have hH : 0 ≤ H := by unfold H; positivity
  have hU : 0 ≤ coefficientConstant d α * H * stageJ j ^ (stageDelta α * α) *
      ((stageEps α j)⁻¹)^3 := by positivity
  unfold stageLoss
  rw [div_le_iff₀ hn0]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (stageCoeff_le hd ha j) (by positivity))
    hlog (sq_nonneg _) hU).trans ?_
  change coefficientConstant d α * H * _ * _ * _ ≤
    lossConstant d α * (1/(stageJ j)^2) * (stageN d α j : ℝ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ lossConstant d α * (1/(stageJ j)^2) from
      mul_nonneg (lossConstant_pos d ha).le (by positivity)))
  change _ ≤ lossConstant d α * (1/(stageJ j)^2) * (H * stageJ j ^ 8)
  apply le_of_eq
  calc
    _ = lossConstant d α * H *
      (stageJ j ^ (stageDelta α * α) * ((stageEps α j)⁻¹)^3 * (stageJ j)^2) := by
        unfold lossConstant
        ring
    _ = lossConstant d α * (1/(stageJ j)^2) * (H * stageJ j ^ 8) := by
        rw [stage_powers ha j]
        field_simp

theorem stageEps_le_one (ha : 0 < α) (j : ℕ) : stageEps α j ≤ 1 := by
  have h := Real.rpow_le_rpow_of_exponent_le (stageJ_ge_one j)
    (show -(1+stageDelta α) ≤ 0 by linarith only [stageDelta_pos ha])
  simpa only [stageEps, Real.rpow_zero] using h

theorem stageErr_le_eps (ha : 0 < α) (j : ℕ) :
    1 / (stageJ j ^ 2) ≤ stageEps α j := by
  have hj := stageJ_pos j
  unfold stageEps
  rw [Real.rpow_neg (stageJ_pos j).le, one_div]
  rw [← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact le_trans (Real.rpow_le_rpow_of_exponent_le (stageJ_ge_one j)
      (show 1+stageDelta α ≤ 2 by linarith only [stageDelta_le_one ha])) (Real.rpow_two _).le

theorem stageSmooth_le (ha : 0 < α) (j : ℕ) :
    stageL α j ^ (-(2 / stageDelta α)) ≤ 1 / stageJ j ^ 2 := by
  have hj := stageJ_pos j
  have hd := stageDelta_pos ha
  rw [Real.rpow_neg (stageL_pos _ _).le, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  have hl : stageJ j ^ stageDelta α ≤ stageL α j :=
    le_add_of_nonneg_left (by norm_num)
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl (by positivity : 0 ≤ 2 / stageDelta α))
  rw [← Real.rpow_mul hj.le, mul_div_cancel₀ _ hd.ne', Real.rpow_two]

end Lorentz.Rearr
