import PairEntropy
import GreedLStage

/-! Joint sampling for (9) and (18) on all dyadic stages. The numerical
constant depends on dimension, target dimension and a support radius only. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Rearr Net Lorentz.Norm Geom
variable {d : ℕ} {α B U : ℝ}

/-- Frequency ball for (18). The stage numbered j has length 2^(-j-1). -/
def stageFreq (j : ℕ) : ℝ := (2:ℝ) ^ (2 * (j+1))

def stageA (d : ℕ) (α : ℝ) (j : ℕ) : ℝ :=
  stageJ j / sqrt (stageUnrounded d α j)

def stageC (d : ℕ) (α B : ℝ) : ℝ :=
  32 * (16 + d * (16*π*B*(d+1:ℝ) + 1 + 2 + logConstant d α))

theorem stageFreq_ge_one (j : ℕ) : 1 ≤ stageFreq j := one_le_pow₀ one_le_two
theorem stageFreq_pos (j : ℕ) : 0 < stageFreq j := zero_lt_one.trans_le (stageFreq_ge_one j)

theorem log_stageFreq (j : ℕ) : log (stageFreq j) ≤ 2 * stageJ j := by
  rw [stageFreq, log_pow]
  push_cast
  have h : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (by unfold stageJ; linarith)

theorem stageA_pos (ha : 0 < α) (d j : ℕ) : 0 < stageA d α j :=
  div_pos (stageJ_pos j) (sqrt_pos.mpr (zero_lt_one.trans_le (stageUnrounded_ge_one ha d j)))

/-- Equivalent unrounded expression in (18). -/
theorem stageA_eq (d : ℕ) (α : ℝ) (j : ℕ) :
    stageA d α j =
      (2:ℝ)^(-(α*((j:ℝ)+1)/2)) * (expWeight (stageD d j))⁻¹ * (stageJ j ^ 3)⁻¹ := by
  have hw := expWeight_pos (stageD d j)
  have hj := stageJ_pos j
  unfold stageA stageUnrounded
  rw [sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq hw.le,
    show stageJ j ^ 8 = (stageJ j ^ 4)^2 by ring, sqrt_sq (by positivity)]
  rw [sqrt_eq_rpow, ← rpow_mul (by norm_num), rpow_neg (by norm_num), ← div_eq_mul_one_div]
  field_simp

theorem stageC_ge_one (d : ℕ) (ha : 0 < α) (hB : 0 < B) : 1 ≤ stageC d α B := by
  have hl := logConstant_pos ha d
  unfold stageC
  have hz : 0 ≤ d * (16*π*B*(d+1:ℝ) + 1 + 2 + logConstant d α) := by positivity
  linarith only [hz]

theorem stage_error_pos (d : ℕ) (ha : 0 < α) (hB : 0 < B) (j : ℕ) :
    0 < stageC d α B * stageA d α j :=
  mul_pos (zero_lt_one.trans_le (stageC_ge_one d ha hB)) (stageA_pos ha d j)

theorem stage_grid_cost (hd : 1 ≤ d) (ha : 0 < α) (hB : 0 < B) (j : ℕ) :
    gridCost d B (stageFreq j) (stageC d α B * stageA d α j) *
      (4*exp (-(stageN d α j:ℝ)*(stageC d α B * stageA d α j)^2/32)) ≤ 1/4 := by
  exact accuracy_cost (M := logConstant d α) (stageUnrounded_ge_one ha d j)
    (show stageUnrounded d α j ≤ (stageN d α j:ℝ) from Nat.le_ceil _)
    (by positivity : 0 < 16*π*B*(d+1:ℝ)) (stageC_ge_one d ha hB) (stageJ_ge_one j)
    (stageFreq_ge_one j) (log_stageFreq j) (by linarith only [stageN_log_le hd ha j]) rfl

theorem stage_fourier_failure (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hd : 1 ≤ d) (ha : 0 < α) (hB : 0 < B)
    (hμ : ∀ ξ ∈ μ.support, ‖ξ‖ ≤ B) (j : ℕ) :
    (iid (stageN d α j) μ).real
      {x | ¬ FourierGood μ (stageFreq j) (stageC d α B * stageA d α j) x} ≤ 1/4 :=
  (fourier_failure μ hμ (stage_sample_pos ha d j) hB (stageFreq_pos j)
    (stage_error_pos d ha hB j)).trans (stage_grid_cost hd ha hB j)

theorem joint_sample (ν : ProbabilityMeasure (Space d))
    (ha : 0 < α) (had : α < d) (j : ℕ) (hU : 0 ≤ U)
    (h : UniformEstimate (ν : Measure (Space d)) (2*d/α) U)
    (hμ : ∀ ξ ∈ (ν : Measure (Space d)).support, ‖ξ‖ ≤ B) (hB : 0 < B) :
    ∃ x : Fin (stageN d α j) → Space d,
      FourierGood (ν : Measure (Space d)) (stageFreq j) (stageC d α B * stageA d α j) x ∧
      LocalEstimate (empirical x) (cube (stageR α j / 2)) (2*d/α)
        ((1+stageEps α j)*U + localCost (2*d/α) (stageEps α j) (stageM d α j) (stageN d α j)) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    intro hd
    subst d
    norm_num at had
    exact ha.not_ge had.le)
  exact exists_stage_sample_fourier ν ha had j hU h hμ hB (stageFreq_pos j)
    (stage_error_pos d ha hB j) ((stage_grid_cost hd ha hB j).trans_lt (by norm_num))

#print axioms stageA_eq
#print axioms stage_fourier_failure
#print axioms joint_sample
end
end Lorentz.Pair
