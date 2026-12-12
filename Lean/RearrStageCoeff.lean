import RearrStageM

noncomputable section
namespace Lorentz.Rearr
variable {α : ℝ} {d : ℕ}

def coefficientConstant (d : ℕ) (α : ℝ) : ℝ :=
  Real.exp (shiftConstant d)^2 * ((2:ℝ)^(α/(d:ℝ)) * (17:ℝ)^α)

theorem coefficientConstant_pos (d : ℕ) (α : ℝ) : 0 < coefficientConstant d α := by
  unfold coefficientConstant
  positivity

theorem stageD_pow (hd : 1 ≤ d) (α : ℝ) (j : ℕ) :
    ((2:ℝ)^stageD d j)^(α/(d:ℝ)) = (2:ℝ)^(α*((j:ℝ)+1)) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  unfold stageD
  push_cast
  field_simp

theorem stageM_rpow (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    ((2:ℝ)^stageM d α j)^(α/(d:ℝ)) ≤
      ((2:ℝ)^(α/(d:ℝ)) * ((17:ℝ)^α * (stageJ j)^(stageDelta α * α))) *
      (2:ℝ)^(α*((j:ℝ)+1)) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  have hl := stageL_pos α j
  have hj := stageJ_pos j
  refine (Real.rpow_le_rpow (by positivity) (stageM_upper d α j) (by positivity : 0 ≤ α/(d:ℝ))).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), stageD_pow hd,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hl.le,
    mul_div_cancel₀ _ hd0.ne', Real.rpow_mul hj.le, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hl.le (stageL_le ha j) ha.le) (by positivity)) (by positivity)

theorem stageCoeff_le (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    scaleCoeff expWeight (2*(d:ℝ)/α) (stageM d α j) ≤
      coefficientConstant d α * ((2:ℝ)^(α*((j:ℝ)+1)) * expWeight (stageD d j)^2) *
      (stageJ j)^(stageDelta α * α) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  unfold scaleCoeff
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    show (1:ℝ)/(2*(d:ℝ)/α)*2=α/(d:ℝ) by field_simp]
  have hw := pow_le_pow_left₀ (expWeight_pos _).le (stageM_weight_le hd ha j) 2
  refine (mul_le_mul hw (stageM_rpow hd ha j) (by positivity) (by positivity)).trans_eq ?_
  unfold coefficientConstant
  ring

theorem stageEps_pos (α : ℝ) (j : ℕ) : 0 < stageEps α j :=
  Real.rpow_pos_of_pos (stageJ_pos j) _

theorem stage_powers (ha : 0 < α) (j : ℕ) :
    (stageJ j)^(stageDelta α * α) * (stageEps α j)⁻¹^3 * (stageJ j)^2 = (stageJ j)^6 := by
  have hj := stageJ_pos j
  have he : stageDelta α * α + (1 + stageDelta α) * 3 = 4 := by
    unfold stageDelta
    have ha' : 0 < α + 3 := by linarith
    field_simp
    ring
  unfold stageEps
  rw [Real.rpow_neg hj.le, inv_inv, ← Real.rpow_mul_natCast hj.le, Nat.cast_ofNat,
    ← Real.rpow_add hj, he, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  ring

end Lorentz.Rearr
