import RearrStage

noncomputable section
namespace Lorentz.Rearr
variable {α : ℝ} {d : ℕ}

theorem stageL_log_le (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    Real.log (stageL α j) ≤ 21 * Real.sqrt (stageD d j) := by
  have hJ := stageJ_pos j
  have hb : 1 ≤ Real.sqrt (stageD d j) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using stageD_ge_one hd j)
  have hJb : Real.sqrt (stageJ j) ≤ 2 * Real.sqrt (stageD d j) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h : (j:ℝ)+1 ≤ (stageD d j : ℝ) := by
      have h' : j+1 ≤ d*(j+1) := le_mul_of_one_le_left (Nat.zero_le _) hd
      unfold stageD
      exact_mod_cast h'
    unfold stageJ
    linarith only [h, Nat.cast_nonneg (α := ℝ) j]
  have hj := Real.log_le_self (Real.sqrt_nonneg (stageJ j))
  rw [Real.log_sqrt hJ.le] at hj
  have hJ' : stageJ j ^ stageDelta α ≤ stageJ j := by
    simpa using Real.rpow_le_rpow_of_exponent_le (stageJ_ge_one j) (stageDelta_le_one ha)
  have h := Real.log_le_log (stageL_pos α j)
    ((stageL_le ha j).trans (mul_le_mul_of_nonneg_left hJ' (by norm_num)))
  rw [Real.log_mul (by norm_num) hJ.ne'] at h
  linarith only [h, hj, Real.log_le_self (by norm_num : (0:ℝ) ≤ 17), hJb, hb]

def shiftConstant (d : ℕ) : ℝ := 21 * d / Real.log 2 + 1

theorem shiftConstant_pos (d : ℕ) : 0 < shiftConstant d := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  unfold shiftConstant
  positivity

theorem stageM_sqrt_le (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    Real.sqrt (stageM d α j) ≤ shiftConstant d + Real.sqrt (stageD d j) := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hc := shiftConstant_pos d
  have hb : 1 ≤ Real.sqrt (stageD d j) :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by simpa using stageD_ge_one hd j)
  have hceil : (⌈stageLog d α j⌉₊ : ℝ) ≤ shiftConstant d * Real.sqrt (stageD d j) := by
    refine (Nat.ceil_lt_add_one (stageLog_nonneg d α j)).le.trans ?_
    unfold stageLog shiftConstant
    rw [Real.log_pow, add_mul, one_mul]
    refine add_le_add ?_ hb
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ h2.le
    rw [mul_comm (21:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (stageL_log_le hd ha j) (by positivity)
  apply (Real.sqrt_le_left (by positivity)).mpr
  unfold stageM
  rw [Nat.cast_add, add_sq, Real.sq_sqrt (by positivity)]
  linarith only [hceil, sq_nonneg (shiftConstant d),
    mul_nonneg hc.le (Real.sqrt_nonneg (stageD d j))]

theorem stageM_weight_le (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    expWeight (stageM d α j) ≤ Real.exp (shiftConstant d) * expWeight (stageD d j) := by
  unfold expWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  exact stageM_sqrt_le hd ha j

theorem stageLog_pow (d : ℕ) (α : ℝ) (j : ℕ) :
    (2:ℝ) ^ stageLog d α j = stageL α j ^ d := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hl := stageL_pos α j
  unfold stageLog
  rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ h2.ne', Real.exp_log (by positivity)]

theorem stageM_upper (d : ℕ) (α : ℝ) (j : ℕ) :
    (2:ℝ)^stageM d α j ≤ (2 * stageL α j ^ d) * (2:ℝ)^stageD d j := by
  have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (Nat.ceil_lt_add_one (stageLog_nonneg d α j)).le
  rw [Real.rpow_natCast, Real.rpow_add_one (by norm_num), stageLog_pow, mul_comm _ (2:ℝ)] at hh
  unfold stageM
  rw [pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem stageR_pow_le (d : ℕ) (α : ℝ) (j : ℕ) :
    stageR α j ^ d ≤ (2:ℝ)^stageM d α j := by
  have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
    (Nat.le_ceil (stageLog d α j))
  rw [Real.rpow_natCast, stageLog_pow] at hh
  unfold stageR stageM stageD
  rw [mul_pow, ← pow_mul, mul_comm (j+1) d, pow_add, mul_comm (stageL α j ^ d)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Lorentz.Rearr
