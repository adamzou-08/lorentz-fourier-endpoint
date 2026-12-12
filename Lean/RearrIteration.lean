import RearrLoss
import GreedLFourier

noncomputable section
namespace Lorentz.Rearr
variable {α C : ℝ} {d : ℕ}

def recConstant (d : ℕ) (α C : ℝ) : ℝ := 1 + 2*C + (1+C)*C*lossConstant d α

theorem recConstant_pos (d : ℕ) (ha : 0 < α) (hC : 0 ≤ C) :
    0 < recConstant d α C := by
  have hl := lossConstant_pos d ha
  unfold recConstant
  positivity

theorem stage_inc_le (d : ℕ) (ha : 0 < α) (hC : 0 ≤ C) (j : ℕ) :
    (1 + C * (1 / stageJ j ^ 2)) * (1 + stageEps α j) ≤
      1 + Lorentz.inc (recConstant d α C) (stageDelta α) j := by
  have he := stageEps_pos α j
  have hj := stageJ_pos j
  have hl := lossConstant_pos d ha
  have h1 := mul_le_mul_of_nonneg_left (stageErr_le_eps ha j) hC
  have h2 := mul_le_mul_of_nonneg_left (stageEps_le_one ha j)
    (show 0 ≤ C * (1 / stageJ j ^ 2) by positivity)
  have h3 : 0 ≤ (1+C)*C*lossConstant d α * stageEps α j := by positivity
  have hinc : Lorentz.inc (recConstant d α C) (stageDelta α) j =
      recConstant d α C * stageEps α j := by
    unfold stageEps
    rw [Real.rpow_neg hj.le, ← one_div]
    rfl
  rw [hinc, recConstant]
  linarith only [h1, h2, h3]

theorem stage_err_le (hd : 1 ≤ d) (ha : 0 < α) (hC : 0 ≤ C) (j : ℕ) :
    (1 + C * (1 / stageJ j ^ 2)) * (C * stageLoss d α j) ≤
      Lorentz.err (recConstant d α C) j := by
  have hj := stageJ_pos j
  have h1 := (stageErr_le_eps ha j).trans (stageEps_le_one ha j)
  have h2 : 1 + C * (1 / stageJ j ^ 2) ≤ 1 + C :=
    add_le_add le_rfl (mul_le_of_le_one_right hC h1)
  have h3 := stageLoss_le hd ha j
  refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 hC)
    (mul_nonneg hC (stageLoss_nonneg _ _ _)) (by positivity)).trans ?_
  change (1+C) * (C*(lossConstant d α * (1/stageJ j ^ 2))) ≤
    recConstant d α C * (1/stageJ j ^ 2)
  rw [recConstant, add_mul]
  linarith only [show 0 ≤ (1+2*C) * (1/stageJ j ^ 2) by positivity]

theorem exact_stage_step (hd : 1 ≤ d) (ha : 0 < α) (hC : 0 ≤ C) (j : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    (1 + C * stageL α j ^ (-(2 / stageDelta α))) *
      ((1 + stageEps α j) * x + C * stageLoss d α j) ≤
      (1 + Lorentz.inc (recConstant d α C) (stageDelta α) j) * x +
      Lorentz.err (recConstant d α C) j := by
  have he := stageEps_pos α j
  have hl := stageLoss_nonneg d α j
  refine (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (stageSmooth_le ha j) hC))
    (by positivity : 0 ≤ ((1 + stageEps α j) * x + C * stageLoss d α j))).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (stage_inc_le d ha hC j) hx)
    (stage_err_le hd ha hC j)

/-- Deterministic implication (19) with the exact rounded sample size and every scale. -/
theorem uniform_stage_of_loss {u : ℕ → ℝ} (hd : 1 ≤ d) (ha : 0 < α) (hC : 0 ≤ C)
    (hu : ∀ j, 0 ≤ u j)
    (hrec : ∀ j, u (j+1) ≤ (1 + C * stageL α j ^ (-(2 / stageDelta α))) *
       ((1 + stageEps α j) * u j + C * stageLoss d α j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, u j ≤ M :=
  Lorentz.uniform_stage (recConstant_pos d ha hC).le (stageDelta_pos ha) hu
    (fun j => (hrec j).trans (exact_stage_step hd ha hC j (u j) (hu j)))

def sampleMultiplier (p : ℝ) := Net.sampleConst (2*p-1) * atomConstant expWeight p

theorem sampleMultiplier_pos {p : ℝ} (hp : 2 < p) :
    0 < sampleMultiplier p :=
  mul_pos (Net.sampleConst_pos (by linarith)) (atomConstant_pos _ hp)

theorem stage_localCost_eq (d : ℕ) (α : ℝ) (j : ℕ) :
    Net.localCost (2*(d:ℝ)/α) (stageEps α j) (stageM d α j) (stageN d α j) =
      sampleMultiplier (2*(d:ℝ)/α) * stageLoss d α j := by
  unfold Net.localCost Net.phaseCost sampleMultiplier stageLoss
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
  ring

theorem uniform_exact_stage {A : ℕ} {u : ℕ → ℝ} (hd : 1 ≤ d) (ha : 0 < α)
    (hp : 2 < 2*(d:ℝ)/α) (hC : 0 ≤ C) (hA : 2 / stageDelta α ≤ (A:ℝ))
    (hu : ∀ j, 0 ≤ u j)
    (hrec : ∀ j, u (j+1) ≤ (1 + C * (stageL α j ^ A)⁻¹) *
      ((1 + stageEps α j) * u j +
        Net.localCost (2*(d:ℝ)/α) (stageEps α j) (stageM d α j) (stageN d α j))) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, u j ≤ M := by
  let C' := max C (sampleMultiplier (2*(d:ℝ)/α))
  have hCC : C ≤ C' := le_max_left _ _
  have hCC' : sampleMultiplier (2*(d:ℝ)/α) ≤ C' := le_max_right _ _
  refine uniform_stage_of_loss hd ha (hC.trans hCC) hu ?_
  intro j
  have h1 := stageL_ge_one α j
  have hL := stageL_pos α j
  have he := stageEps_pos α j
  have hx := hu j
  have hcost := Net.localCost_nonneg hp he (stageM d α j) (stageN d α j)
  have hpow : (stageL α j ^ A)⁻¹ ≤ stageL α j ^ (-(2 / stageDelta α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hA)
  have hleft := add_le_add (le_refl (1:ℝ)) (mul_le_mul hCC hpow (by positivity) (hC.trans hCC))
  have hright : Net.localCost (2*(d:ℝ)/α) (stageEps α j) (stageM d α j) (stageN d α j) ≤
      C' * stageLoss d α j := by
    rw [stage_localCost_eq]
    exact mul_le_mul_of_nonneg_right hCC' (stageLoss_nonneg d α j)
  have hC' := hC.trans hCC
  exact (hrec j).trans (mul_le_mul hleft (add_le_add le_rfl hright) (by positivity)
    (by positivity))

end Lorentz.Rearr
