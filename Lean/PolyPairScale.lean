import PairStage
import PolyStage

/-! Grid costs in (18) for the linear weight on all dyadic stages. The numerical
constant depends on dimension, target dimension and a support radius only. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Rearr Net Lorentz.Norm Geom
variable {d : ℕ} {α B U : ℝ}

def stageAP (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  stageJ j / sqrt (stageUnroundedP d α j)

def stageCP (d : ℕ) (α B : ℝ) : ℝ :=
  32 * (16 + d * (16*π*B*(d+1:ℝ) + 1 + 2 + logConstantP d α))

theorem stageA_posP (ha : 0 < α) (d j : ℕ) : 0 < stageAP d α j :=
  div_pos (stageJ_pos j) (sqrt_pos.mpr (zero_lt_one.trans_le (stageUnrounded_ge_oneP ha d j)))

/-- Equivalent unrounded expression in (18). -/
theorem stageA_eqP (d : ℕ) (α : ℝ) (j : ℕ) :
    stageAP d α j =
      (2:ℝ)^(-(α*((j:ℝ)+1)/2)) * (linWeight (stageD d j))⁻¹ * (stageJ j ^ 3)⁻¹ := by
  have hw := linWeight_pos (stageD d j)
  have hj := stageJ_pos j
  unfold stageAP stageUnroundedP
  rw [sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq hw.le,
    show stageJ j ^ 8 = (stageJ j ^ 4)^2 by ring, sqrt_sq (by positivity)]
  rw [sqrt_eq_rpow, ← rpow_mul (by norm_num), rpow_neg (by norm_num), ← div_eq_mul_one_div]
  field_simp

theorem stageC_ge_oneP (d : ℕ) (ha : 0 < α) (hB : 0 < B) : 1 ≤ stageCP d α B := by
  have hl := logConstant_posP ha d
  unfold stageCP
  have hz : 0 ≤ d * (16*π*B*(d+1:ℝ) + 1 + 2 + logConstantP d α) := by positivity
  linarith only [hz]

theorem stage_error_posP (d : ℕ) (ha : 0 < α) (hB : 0 < B) (j : ℕ) :
    0 < stageCP d α B * stageAP d α j :=
  mul_pos (zero_lt_one.trans_le (stageC_ge_oneP d ha hB)) (stageA_posP ha d j)

theorem stage_grid_costP (hd : 1 ≤ d) (ha : 0 < α) (hB : 0 < B) (j : ℕ) :
    gridCost d B (stageFreq j) (stageCP d α B * stageAP d α j) *
      (4*exp (-(stageNP d α j:ℝ)*(stageCP d α B * stageAP d α j)^2/32)) ≤ 1/4 := by
  exact accuracy_cost (M := logConstantP d α) (stageUnrounded_ge_oneP ha d j)
    (show stageUnroundedP d α j ≤ (stageNP d α j:ℝ) from Nat.le_ceil _)
    (by positivity : 0 < 16*π*B*(d+1:ℝ)) (stageC_ge_oneP d ha hB) (stageJ_ge_one j)
    (stageFreq_ge_one j) (log_stageFreq j) (by linarith only [stageN_log_leP hd ha j]) rfl

#print axioms stageA_eqP
#print axioms stage_grid_costP
end
end Lorentz.Pair
