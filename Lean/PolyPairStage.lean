import PolyPairScale
import PolySample

/-! Simultaneous sampling under the linear weight. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Rearr Net Lorentz.Norm Geom
variable {d : ℕ} {α B U : ℝ}

theorem stage_fourier_failureP (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hd : 1 ≤ d) (ha : 0 < α) (hB : 0 < B)
    (hμ : ∀ ξ ∈ μ.support, ‖ξ‖ ≤ B) (j : ℕ) :
    (iid (stageNP d α j) μ).real
      {x | ¬ FourierGood μ (stageFreq j) (stageCP d α B * stageAP d α j) x} ≤ 1/4 :=
  (fourier_failure μ hμ (stage_sample_posP ha d j) hB (stageFreq_pos j)
    (stage_error_posP d ha hB j)).trans (stage_grid_costP hd ha hB j)

theorem joint_sampleP (ν : ProbabilityMeasure (Space d))
    (ha : 0 < α) (had : α < d) (j : ℕ) (hU : 0 ≤ U)
    (h : UniformEstimateP (ν : Measure (Space d)) (2*d/α) U)
    (hμ : ∀ ξ ∈ (ν : Measure (Space d)).support, ‖ξ‖ ≤ B) (hB : 0 < B) :
    ∃ x : Fin (stageNP d α j) → Space d,
      FourierGood (ν : Measure (Space d)) (stageFreq j) (stageCP d α B * stageAP d α j) x ∧
      LocalEstimateP (empirical x) (cube (stageR α j / 2)) (2*d/α)
        ((1+stageEps α j)*U + localCostP (2*d/α) (stageEps α j) (stageM d α j) (stageNP d α j)) := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by
    intro hd
    subst d
    norm_num at had
    exact ha.not_ge had.le)
  exact exists_stage_sample_fourierP ν ha had j hU h hμ hB (stageFreq_pos j)
    (stage_error_posP d ha hB j) ((stage_grid_costP hd ha hB j).trans_lt (by norm_num))

#print axioms stage_fourier_failureP
#print axioms joint_sampleP
end
end Lorentz.Pair
