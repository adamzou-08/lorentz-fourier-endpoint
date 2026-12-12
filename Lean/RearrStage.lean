import RearrVolume
import Iteration

open MeasureTheory Lorentz.Norm
noncomputable section
namespace Lorentz.Rearr

def stageJ (j : ℕ) : ℝ := (j:ℝ)+2
def stageDelta (α : ℝ) : ℝ := 1/(α+3)
def stageD (d j : ℕ) : ℕ := d*(j+1)
def stageL (α : ℝ) (j : ℕ) : ℝ := 16 + stageJ j ^ stageDelta α
def stageR (α : ℝ) (j : ℕ) : ℝ := stageL α j * (2:ℝ)^(j+1)
def stageEps (α : ℝ) (j : ℕ) : ℝ := (stageJ j)^(-(1+stageDelta α))
def stageUnrounded (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (2:ℝ)^(α*((j:ℝ)+1)) * expWeight (stageD d j)^2 * stageJ j ^ 8
def stageN (d : ℕ) (α : ℝ) (j : ℕ) : ℕ := ⌈stageUnrounded d α j⌉₊
def stageLog (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  Real.log (stageL α j ^ d) / Real.log 2
def stageM (d : ℕ) (α : ℝ) (j : ℕ) : ℕ :=
  stageD d j + ⌈stageLog d α j⌉₊

variable {α : ℝ} {d : ℕ}

theorem stageJ_ge_one (j : ℕ) : 1 ≤ stageJ j := by
  unfold stageJ
  linarith only [Nat.cast_nonneg (α := ℝ) j]

theorem stageJ_pos (j : ℕ) : 0 < stageJ j := zero_lt_one.trans_le (stageJ_ge_one j)

theorem stageDelta_pos (ha : 0 < α) : 0 < stageDelta α := by
  unfold stageDelta
  positivity

theorem stageDelta_le_one (ha : 0 < α) : stageDelta α ≤ 1 := by
  unfold stageDelta
  exact div_le_self zero_le_one (by linarith)

theorem stageL_ge_one (α : ℝ) (j : ℕ) : 1 ≤ stageL α j := by
  unfold stageL
  linarith only [Real.rpow_nonneg (stageJ_pos j).le (stageDelta α)]

theorem stageL_pos (α : ℝ) (j : ℕ) : 0 < stageL α j :=
  zero_lt_one.trans_le (stageL_ge_one _ _)

theorem stageL_le (ha : 0 < α) (j : ℕ) :
    stageL α j ≤ 17 * stageJ j ^ stageDelta α := by
  unfold stageL
  linarith only [Real.one_le_rpow (stageJ_ge_one j) (stageDelta_pos ha).le]

theorem stageD_ge_one (hd : 1 ≤ d) (j : ℕ) : 1 ≤ (stageD d j : ℝ) := by
  exact_mod_cast (show 1 ≤ d*(j+1) by exact Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem stageLog_nonneg (d : ℕ) (α : ℝ) (j : ℕ) : 0 ≤ stageLog d α j :=
  div_nonneg (Real.log_nonneg (one_le_pow₀ (stageL_ge_one _ _))) (Real.log_nonneg one_le_two)

theorem stageUnrounded_ge_one (ha : 0 < α) (d j : ℕ) : 1 ≤ stageUnrounded d α j := by
  have he : 1 ≤ expWeight (stageD d j) := Real.one_le_exp (Real.sqrt_nonneg _)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
      (one_le_pow₀ he)) (one_le_pow₀ (stageJ_ge_one _))

theorem stageN_ge_one (ha : 0 < α) (d j : ℕ) : 1 ≤ (stageN d α j : ℝ) :=
  (stageUnrounded_ge_one ha d j).trans (Nat.le_ceil _)

theorem stageN_le (ha : 0 < α) (d j : ℕ) :
    (stageN d α j : ℝ) ≤ 2 * stageUnrounded d α j := by
  have h := stageUnrounded_ge_one ha d j
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith only [h])

theorem stageD_sqrt_le (hd : 1 ≤ d) (j : ℕ) :
    Real.sqrt (stageD d j) ≤ (d:ℝ) * stageJ j := by
  have h := stageD_ge_one hd j
  have h' : Real.sqrt (stageD d j) ≤ (stageD d j:ℝ) :=
    (Real.sqrt_le_left (zero_le_one.trans h)).mpr (by nlinarith only [h])
  refine h'.trans ?_
  unfold stageD stageJ
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def logConstant (d : ℕ) (α : ℝ) : ℝ := 11 + 2*α + 2*d

theorem logConstant_pos (ha : 0 < α) (d : ℕ) : 0 < logConstant d α := by
  unfold logConstant
  positivity

theorem stageN_log_le (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    1 + Real.log (stageN d α j : ℝ) ≤ logConstant d α * stageJ j := by
  have hn := Real.log_le_log (zero_lt_one.trans_le (stageN_ge_one ha d j)) (stageN_le ha d j)
  have hw := expWeight_pos (stageD d j)
  have hj := stageJ_pos j
  have h2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  have he : α * ((j:ℝ)+1) * Real.log 2 ≤ α * stageJ j * 2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by unfold stageJ; linarith) ha.le)
      h2 (Real.log_nonneg one_le_two) (by positivity)
  unfold stageUnrounded at hn
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num), Real.log_pow,
    Real.log_pow, expWeight, Real.log_exp] at hn
  push_cast at hn
  unfold logConstant
  linarith only [hn, stageD_sqrt_le hd j, he, h2, stageJ_ge_one j, Real.log_le_self hj.le]

end Lorentz.Rearr
