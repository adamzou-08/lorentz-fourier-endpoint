import PolyLoss
import PolyFourier

noncomputable section
namespace Lorentz.Rearr
variable {α C : ℝ} {d : ℕ}

def recConstantP (d : ℕ) (α C : ℝ) : ℝ := 1 + 2*C + (1+C)*C*lossConstantP d α

theorem recConstant_posP (d : ℕ) (ha : 0 < α) (hC : 0 ≤ C) :
    0 < recConstantP d α C := by
  have hl := lossConstant_posP d ha
  unfold recConstantP
  positivity

theorem stage_inc_leP (d : ℕ) (ha : 0 < α) (hC : 0 ≤ C) (j : ℕ) :
    (1 + C * (1 / stageJ j ^ 2)) * (1 + stageEps α j) ≤
      1 + Lorentz.inc (recConstantP d α C) (stageDelta α) j := by
  have he := stageEps_pos α j
  have hj := stageJ_pos j
  have hl := lossConstant_posP d ha
  have h1 := mul_le_mul_of_nonneg_left (stageErr_le_eps ha j) hC
  have h2 := mul_le_mul_of_nonneg_left (stageEps_le_one ha j)
    (show 0 ≤ C * (1 / stageJ j ^ 2) by positivity)
  have h3 : 0 ≤ (1+C)*C*lossConstantP d α * stageEps α j := by positivity
  have hinc : Lorentz.inc (recConstantP d α C) (stageDelta α) j =
      recConstantP d α C * stageEps α j := by
    unfold stageEps
    rw [Real.rpow_neg hj.le, ← one_div]
    rfl
  rw [hinc, recConstantP]
  linarith only [h1, h2, h3]

theorem stage_err_leP (hd : 1 ≤ d) (ha : 0 < α) (hC : 0 ≤ C) (j : ℕ) :
    (1 + C * (1 / stageJ j ^ 2)) * (C * stageLossP d α j) ≤
      Lorentz.err (recConstantP d α C) j := by
  have hj := stageJ_pos j
  have h1 := (stageErr_le_eps ha j).trans (stageEps_le_one ha j)
  have h2 : 1 + C * (1 / stageJ j ^ 2) ≤ 1 + C :=
    add_le_add le_rfl (mul_le_of_le_one_right hC h1)
  have h3 := stageLoss_leP hd ha j
  refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left h3 hC)
    (mul_nonneg hC (stageLoss_nonnegP _ _ _)) (by positivity)).trans ?_
  change (1+C) * (C*(lossConstantP d α * (1/stageJ j ^ 2))) ≤
    recConstantP d α C * (1/stageJ j ^ 2)
  rw [recConstantP, add_mul]
  linarith only [show 0 ≤ (1+2*C) * (1/stageJ j ^ 2) by positivity]

theorem exact_stage_stepP (hd : 1 ≤ d) (ha : 0 < α) (hC : 0 ≤ C) (j : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    (1 + C * stageL α j ^ (-(2 / stageDelta α))) *
      ((1 + stageEps α j) * x + C * stageLossP d α j) ≤
      (1 + Lorentz.inc (recConstantP d α C) (stageDelta α) j) * x +
      Lorentz.err (recConstantP d α C) j := by
  have he := stageEps_pos α j
  have hl := stageLoss_nonnegP d α j
  refine (mul_le_mul_of_nonneg_right
    (add_le_add (le_refl (1:ℝ)) (mul_le_mul_of_nonneg_left (stageSmooth_le ha j) hC))
    (by positivity : 0 ≤ ((1 + stageEps α j) * x + C * stageLossP d α j))).trans ?_
  rw [mul_add, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (stage_inc_leP d ha hC j) hx)
    (stage_err_leP hd ha hC j)

/-- Deterministic implication (19) with the exact rounded sample size and every scale. -/
theorem uniform_stage_of_lossP {u : ℕ → ℝ} (hd : 1 ≤ d) (ha : 0 < α) (hC : 0 ≤ C)
    (hu : ∀ j, 0 ≤ u j)
    (hrec : ∀ j, u (j+1) ≤ (1 + C * stageL α j ^ (-(2 / stageDelta α))) *
       ((1 + stageEps α j) * u j + C * stageLossP d α j)) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, u j ≤ M :=
  Lorentz.uniform_stage (recConstant_posP d ha hC).le (stageDelta_pos ha) hu
    (fun j => (hrec j).trans (exact_stage_stepP hd ha hC j (u j) (hu j)))

def sampleMultiplierP (p : ℝ) := Net.sampleConst (2*p-1) * atomConstant linWeight p

theorem sampleMultiplier_posP {p : ℝ} (hp : 2 < p) :
    0 < sampleMultiplierP p :=
  mul_pos (Net.sampleConst_pos (by linarith)) (atomConstant_pos _ hp)

theorem stage_localCost_eqP (d : ℕ) (α : ℝ) (j : ℕ) :
    Net.localCostP (2*(d:ℝ)/α) (stageEps α j) (stageM d α j) (stageNP d α j) =
      sampleMultiplierP (2*(d:ℝ)/α) * stageLossP d α j := by
  unfold Net.localCostP Net.phaseCostP sampleMultiplierP stageLossP
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
  ring

theorem uniform_exact_stageP {A : ℕ} {u : ℕ → ℝ} (hd : 1 ≤ d) (ha : 0 < α)
    (hp : 2 < 2*(d:ℝ)/α) (hC : 0 ≤ C) (hA : 2 / stageDelta α ≤ (A:ℝ))
    (hu : ∀ j, 0 ≤ u j)
    (hrec : ∀ j, u (j+1) ≤ (1 + C * (stageL α j ^ A)⁻¹) *
      ((1 + stageEps α j) * u j +
        Net.localCostP (2*(d:ℝ)/α) (stageEps α j) (stageM d α j) (stageNP d α j))) :
    ∃ M : ℝ, 0 < M ∧ ∀ j, u j ≤ M := by
  let C' := max C (sampleMultiplierP (2*(d:ℝ)/α))
  have hCC : C ≤ C' := le_max_left _ _
  have hCC' : sampleMultiplierP (2*(d:ℝ)/α) ≤ C' := le_max_right _ _
  refine uniform_stage_of_lossP hd ha (hC.trans hCC) hu ?_
  intro j
  have h1 := stageL_ge_one α j
  have hL := stageL_pos α j
  have he := stageEps_pos α j
  have hx := hu j
  have hcost := Net.localCost_nonnegP hp he (stageM d α j) (stageNP d α j)
  have hpow : (stageL α j ^ A)⁻¹ ≤ stageL α j ^ (-(2 / stageDelta α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hA)
  have hleft := add_le_add (le_refl (1:ℝ)) (mul_le_mul hCC hpow (by positivity) (hC.trans hCC))
  have hright : Net.localCostP (2*(d:ℝ)/α) (stageEps α j) (stageM d α j) (stageNP d α j) ≤
      C' * stageLossP d α j := by
    rw [stage_localCost_eqP]
    exact mul_le_mul_of_nonneg_right hCC' (stageLoss_nonnegP d α j)
  have hC' := hC.trans hCC
  exact (hrec j).trans (mul_le_mul hleft (add_le_add le_rfl hright) (by positivity)
    (by positivity))

end Lorentz.Rearr
