import PolyPairScale
import RearrDecayRatio

/-! Weight ratio estimates for polynomial overhead. -/

noncomputable section
namespace Lorentz.Rearr
open Lorentz.Pair Lorentz.Geom
variable {d : ℕ} {α : ℝ}

def decayDenomP (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (decayBase α)^(j+1) * linWeight (stageD d j) * stageJ j ^ 3
def decayRatioP (d : ℕ) (α : ℝ) : ℝ := decayBase α * linWeight d * 2^3

lemma decayRatio_posP (d : ℕ) (α : ℝ) : 0 < decayRatioP d α := by
  have := decayBase_pos α
  have := linWeight_pos d
  unfold decayRatioP
  positivity
lemma decayDenom_posP (d : ℕ) (α : ℝ) (j : ℕ) : 0 < decayDenomP d α j := by
  have h := decayBase_pos α
  have h' := linWeight_pos (stageD d j)
  have hj := stageJ_pos j
  unfold decayDenomP
  positivity

lemma stageA_eq_denomP (d : ℕ) (α : ℝ) (j : ℕ) :
    stageAP d α j = (decayDenomP d α j)⁻¹ := by
  rw [stageA_eqP, Real.rpow_neg (by norm_num)]
  unfold decayDenomP decayBase
  rw [mul_inv, mul_inv, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  rw [show α * ((j : ℝ)+1) / 2 = α / 2 * ((j:ℝ)+1) by ring]

lemma decayDenom_growsP (d : ℕ) (α : ℝ) (j : ℕ) :
    decayBase α * decayDenomP d α j ≤ decayDenomP d α (j+1) := by
  have he := linWeight_mono (show stageD d j ≤ stageD d (j+1) from
    Nat.mul_le_mul_left d (Nat.le_succ (j+1)))
  have hj : stageJ j ≤ stageJ (j+1) := by unfold stageJ; push_cast; linarith
  have hx := stageJ_pos j
  have hb := decayBase_pos α
  have hw := linWeight_pos (stageD d (j+1))
  unfold decayDenomP
  rw [← mul_assoc, ← mul_assoc, ← pow_succ']
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
    (pow_le_pow_left₀ hx.le hj _) (by positivity) (by positivity)

lemma decayDenom_leP (d : ℕ) (α : ℝ) (j : ℕ) :
    decayDenomP d α (j+1) ≤ decayRatioP d α * decayDenomP d α j := by
  have hs : stageD d (j+1) = d + stageD d j := by
    unfold stageD
    rw [Nat.mul_succ, add_comm]
  have he : linWeight (stageD d (j+1)) ≤ linWeight d * linWeight (stageD d j) := by
    rw [hs]
    exact linWeight_add_le _ _
  have hj : stageJ (j+1) ≤ 2 * stageJ j := by
    unfold stageJ
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hb := decayBase_pos α
  have hx := stageJ_pos (j+1)
  have hw := linWeight_pos (stageD d j)
  have hw' := linWeight_pos d
  unfold decayDenomP decayRatioP
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ decayBase α^(j+1+1)))
    (pow_le_pow_left₀ hx.le hj 3) (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ _ (j+1)]
  ring

theorem decay_stage_leP (d : ℕ) (α : ℝ) (j : ℕ) :
    stageAP d α (j+1) ≤ (decayBase α)⁻¹ * stageAP d α j := by
  rw [stageA_eq_denomP, stageA_eq_denomP, ← mul_inv]
  exact inv_anti₀ (mul_pos (decayBase_pos α) (decayDenom_posP _ _ _)) (decayDenom_growsP _ _ _)

theorem decay_stage_prevP (d : ℕ) (α : ℝ) (j : ℕ) :
    stageAP d α j ≤ decayRatioP d α * stageAP d α (j+1) := by
  rw [stageA_eq_denomP, stageA_eq_denomP, ← div_eq_mul_inv, ← one_div,
    div_le_div_iff₀ (decayDenom_posP _ _ _) (decayDenom_posP _ _ _), one_mul]
  exact decayDenom_leP _ _ _

theorem decay_stage_tailP (d : ℕ) (α : ℝ) (i j : ℕ) :
    stageAP d α (i+j) ≤ (decayBase α)⁻¹ ^ j * stageAP d α i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    exact (decay_stage_leP d α (i+j)).trans
      (mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr (decayBase_pos _).le))

end Lorentz.Rearr
