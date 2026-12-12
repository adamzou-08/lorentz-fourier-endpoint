import PolyWeight
import RearrStage

noncomputable section
namespace Lorentz.Rearr
variable {α : ℝ} {d : ℕ}

def stageUnroundedP (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (2:ℝ)^(α*((j:ℝ)+1)) * linWeight (stageD d j)^2 * stageJ j ^ 8
def stageNP (d : ℕ) (α : ℝ) (j : ℕ) : ℕ := ⌈stageUnroundedP d α j⌉₊

theorem stageUnrounded_ge_oneP (ha : 0 < α) (d j : ℕ) : 1 ≤ stageUnroundedP d α j := by
  have he : 1 ≤ linWeight (stageD d j) := linWeight_ge_one _
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
      (one_le_pow₀ he)) (one_le_pow₀ (stageJ_ge_one _))

theorem stageN_ge_oneP (ha : 0 < α) (d j : ℕ) : 1 ≤ (stageNP d α j : ℝ) :=
  (stageUnrounded_ge_oneP ha d j).trans (Nat.le_ceil _)

theorem stageN_leP (ha : 0 < α) (d j : ℕ) :
    (stageNP d α j : ℝ) ≤ 2 * stageUnroundedP d α j := by
  have h := stageUnrounded_ge_oneP ha d j
  exact (Nat.ceil_lt_add_one (zero_le_one.trans h)).le.trans (by linarith only [h])

def logConstantP (d : ℕ) (α : ℝ) : ℝ := 11 + 2*α + 2*d

theorem logConstant_posP (ha : 0 < α) (d : ℕ) : 0 < logConstantP d α := by
  unfold logConstantP
  positivity

theorem stageN_log_leP (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    1 + Real.log (stageNP d α j : ℝ) ≤ logConstantP d α * stageJ j := by
  have hn := Real.log_le_log (zero_lt_one.trans_le (stageN_ge_oneP ha d j)) (stageN_leP ha d j)
  have hw := linWeight_pos (stageD d j)
  have hj := stageJ_pos j
  have h2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  have he : α * ((j:ℝ)+1) * Real.log 2 ≤ α * stageJ j * 2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by unfold stageJ; linarith) ha.le)
      h2 (Real.log_nonneg one_le_two) (by positivity)
  unfold stageUnroundedP at hn
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num), Real.log_pow,
    Real.log_pow] at hn
  push_cast at hn
  have hew : Real.log (linWeight (stageD d j)) ≤ (d:ℝ) * stageJ j := by
    refine (Real.log_le_sub_one_of_pos hw).trans ?_
    unfold linWeight stageD stageJ
    push_cast
    have hd0 : (0:ℝ) ≤ d := by positivity
    linarith only [hd0]
  unfold logConstantP
  linarith only [hn, hew, he, h2, stageJ_ge_one j, Real.log_le_self hj.le]

end Lorentz.Rearr
