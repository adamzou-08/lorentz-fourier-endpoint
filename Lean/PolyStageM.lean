import PolyStage
import RearrStageM

noncomputable section
namespace Lorentz.Rearr
variable {α : ℝ} {d : ℕ}

def shiftConstantP (d : ℕ) : ℝ := 2 + 2 * shiftConstant d ^ 2

theorem shiftConstant_posP (d : ℕ) : 0 < shiftConstantP d := by
  unfold shiftConstantP
  positivity

theorem stageM_weight_leP (hd : 1 ≤ d) (ha : 0 < α) (j : ℕ) :
    linWeight (stageM d α j) ≤ shiftConstantP d * linWeight (stageD d j) := by
  have hb := stageM_sqrt_le hd ha j
  have hu := (Real.sqrt_le_iff.mp hb).2
  have hh := sq_nonneg (shiftConstant d - Real.sqrt (stageD d j))
  rw [add_sq, Real.sq_sqrt (by positivity)] at hu
  rw [sub_sq, Real.sq_sqrt (by positivity)] at hh
  have hn : 0 ≤ shiftConstant d ^ 2 * (stageD d j : ℝ) := by positivity
  unfold linWeight shiftConstantP
  linarith only [hu, hh, hn]

end Lorentz.Rearr
