import PairStage
import DimDyadic

noncomputable section
namespace Lorentz.Rearr
open Lorentz.Pair Lorentz.Geom
variable {d : ℕ} {α : ℝ}

def decayBase (α : ℝ) : ℝ := (2:ℝ)^(α/2)
def decayDenom (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (decayBase α)^(j+1) * expWeight (stageD d j) * stageJ j ^ 3
def decayRatio (d : ℕ) (α : ℝ) : ℝ := decayBase α * expWeight d * 2^3

lemma decayBase_pos (α : ℝ) : 0 < decayBase α := by unfold decayBase; positivity
lemma decayBase_gt (ha : 0 < α) : 1 < decayBase α :=
  Real.one_lt_rpow (by norm_num) (by positivity)
lemma decayRatio_pos (d : ℕ) (α : ℝ) : 0 < decayRatio d α := by
  have := decayBase_pos α
  have := expWeight_pos d
  unfold decayRatio
  positivity
lemma decayDenom_pos (d : ℕ) (α : ℝ) (j : ℕ) : 0 < decayDenom d α j := by
  have h := decayBase_pos α
  have h' := expWeight_pos (stageD d j)
  have hj := stageJ_pos j
  unfold decayDenom
  positivity

lemma stageA_eq_denom (d : ℕ) (α : ℝ) (j : ℕ) :
    stageA d α j = (decayDenom d α j)⁻¹ := by
  rw [stageA_eq, Real.rpow_neg (by norm_num)]
  unfold decayDenom decayBase
  rw [mul_inv, mul_inv, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  rw [show α * ((j : ℝ)+1) / 2 = α / 2 * ((j:ℝ)+1) by ring]

lemma decayDenom_grows (d : ℕ) (α : ℝ) (j : ℕ) :
    decayBase α * decayDenom d α j ≤ decayDenom d α (j+1) := by
  have he := expWeight_mono (show stageD d j ≤ stageD d (j+1) from
    Nat.mul_le_mul_left d (Nat.le_succ (j+1)))
  have hj : stageJ j ≤ stageJ (j+1) := by unfold stageJ; push_cast; linarith
  have hx := stageJ_pos j
  have hb := decayBase_pos α
  have hw := expWeight_pos (stageD d (j+1))
  unfold decayDenom
  rw [← mul_assoc, ← mul_assoc, ← pow_succ']
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
    (pow_le_pow_left₀ hx.le hj _) (by positivity) (by positivity)

lemma decayDenom_le (d : ℕ) (α : ℝ) (j : ℕ) :
    decayDenom d α (j+1) ≤ decayRatio d α * decayDenom d α j := by
  have hs : stageD d (j+1) = d + stageD d j := by
    unfold stageD
    rw [Nat.mul_succ, add_comm]
  have he : expWeight (stageD d (j+1)) ≤ expWeight d * expWeight (stageD d j) := by
    rw [hs]
    exact expWeight_add_le _ _
  have hj : stageJ (j+1) ≤ 2 * stageJ j := by
    unfold stageJ
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hb := decayBase_pos α
  have hx := stageJ_pos (j+1)
  have hw := expWeight_pos (stageD d j)
  have hw' := expWeight_pos d
  unfold decayDenom decayRatio
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ decayBase α^(j+1+1)))
    (pow_le_pow_left₀ hx.le hj 3) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ _ (j+1)]
  ring

theorem decay_stage_le (d : ℕ) (α : ℝ) (j : ℕ) :
    stageA d α (j+1) ≤ (decayBase α)⁻¹ * stageA d α j := by
  rw [stageA_eq_denom, stageA_eq_denom, ← mul_inv]
  exact inv_anti₀ (mul_pos (decayBase_pos α) (decayDenom_pos _ _ _)) (decayDenom_grows _ _ _)

theorem decay_stage_prev (d : ℕ) (α : ℝ) (j : ℕ) :
    stageA d α j ≤ decayRatio d α * stageA d α (j+1) := by
  rw [stageA_eq_denom, stageA_eq_denom, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (decayDenom_pos _ _ _) (decayDenom_pos _ _ _), one_mul]
  exact decayDenom_le _ _ _

theorem decay_stage_tail (d : ℕ) (α : ℝ) (i j : ℕ) :
    stageA d α (i+j) ≤ (decayBase α)⁻¹ ^ j * stageA d α i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (decay_stage_le d α (i+j)).trans
      (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr (decayBase_pos _).le))

end Lorentz.Rearr
