import PolyStageM
import RearrStageCoeff

noncomputable section
namespace Lorentz.Rearr
variable {α : ℝ} {d : ℕ}

def coefficientConstantP (d : ℕ) (α : ℝ) : ℝ :=
  shiftConstantP d^2 * ((2:ℝ)^(α/(d:ℝ)) * (17:ℝ)^α)

theorem coefficientConstant_posP (d : ℕ) (α : ℝ) : 0 < coefficientConstantP d α := by
  unfold coefficientConstantP
  have hs := shiftConstant_posP d
  positivity

theorem stageCoeff_leP (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    scaleCoeff linWeight (2*(d:ℝ)/α) (stageM d α j) ≤
      coefficientConstantP d α * ((2:ℝ)^(α*((j:ℝ)+1)) * linWeight (stageD d j)^2) *
      (stageJ j)^(stageDelta α * α) := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  unfold scaleCoeff
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    show (1:ℝ)/(2*(d:ℝ)/α)*2=α/(d:ℝ) by field_simp]
  have hw := pow_le_pow_left₀ (linWeight_pos _).le (stageM_weight_leP hd ha j) 2
  refine (mul_le_mul hw (stageM_rpow hd ha j) (by positivity) (by positivity)).trans_eq ?_
  unfold coefficientConstantP
  ring

end Lorentz.Rearr
