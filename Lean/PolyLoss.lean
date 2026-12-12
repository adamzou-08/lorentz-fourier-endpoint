import PolyStageCoeff
import RearrLoss

noncomputable section
namespace Lorentz.Rearr
variable {α C : ℝ} {d : ℕ}

def stageLossP (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  (scaleCoeff linWeight (2*(d:ℝ)/α) (stageM d α j) * ((stageEps α j)⁻¹)^3 *
     (1 + Real.log (stageNP d α j : ℝ))^2) / (stageNP d α j : ℝ)

def lossConstantP (d : ℕ) (α : ℝ) : ℝ := coefficientConstantP d α * (logConstantP d α)^2

theorem lossConstant_posP (d : ℕ) (ha : 0 < α) : 0 < lossConstantP d α :=
  mul_pos (coefficientConstant_posP d α) (pow_pos (logConstant_posP ha d) _)

theorem stageLoss_nonnegP (d : ℕ) (α : ℝ) (j : ℕ) : 0 ≤ stageLossP d α j := by
  have he := stageEps_pos α j
  unfold stageLossP scaleCoeff
  positivity

/-- The exact sample size, including rounding up, absorbs all three losses. -/
theorem stageLoss_leP (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    stageLossP d α j ≤ Lorentz.err (lossConstantP d α) j := by
  have hn := stageN_ge_oneP ha d j
  have hn0 := zero_lt_one.trans_le hn
  have hu : stageUnroundedP d α j ≤ (stageNP d α j:ℝ) := Nat.le_ceil _
  have hj := stageJ_pos j
  have he := stageEps_pos α j
  have hw := linWeight_pos (stageD d j)
  have hc := coefficientConstant_posP d α
  have hlog := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hn))
    (stageN_log_leP hd ha j) 2
  have hl := logConstant_posP ha d
  let H := (2:ℝ)^(α*((j:ℝ)+1)) * linWeight (stageD d j)^2
  have hH : 0 ≤ H := by unfold H; positivity
  have hU : 0 ≤ coefficientConstantP d α * H * stageJ j ^ (stageDelta α * α) *
      ((stageEps α j)⁻¹)^3 := by positivity
  unfold stageLossP
  rw [div_le_iff₀ hn0]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (stageCoeff_leP hd ha j) (by positivity))
    hlog (sq_nonneg _) hU).trans ?_
  change coefficientConstantP d α * H * _ * _ * _ ≤
    lossConstantP d α * (1/(stageJ j)^2) * (stageNP d α j : ℝ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu
    (show 0 ≤ lossConstantP d α * (1/(stageJ j)^2) from
      mul_nonneg (lossConstant_posP d ha).le (by positivity)))
  change _ ≤ lossConstantP d α * (1/(stageJ j)^2) * (H * stageJ j ^ 8)
  apply le_of_eq
  calc
    _ = lossConstantP d α * H *
      (stageJ j ^ (stageDelta α * α) * ((stageEps α j)⁻¹)^3 * (stageJ j)^2) := by
        unfold lossConstantP
        ring
    _ = lossConstantP d α * (1/(stageJ j)^2) * (H * stageJ j ^ 8) := by
        rw [stage_powers ha j]
        field_simp

end Lorentz.Rearr
