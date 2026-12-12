import GreedLStage
import PolyFourier
import PolyStage

/-! Selection with the polynomially weighted dyadic sample size. The two events
are intersected in a single product space, without an independence assumption.
The initial local estimate uses the norm of the actual synthesis operator. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory Lorentz.Pair Lorentz.Rearr Lorentz.Norm Lorentz.Geom

variable {d : ℕ} {α p U B R a : ℝ}

theorem exists_bounded_localP (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hp : 2 < p) {Q : Set (Space d)} (hQ : Bornology.IsBounded Q) :
    ∃ U, 0 ≤ U ∧ LocalEstimateP μ Q p U := by
  let ρ := (volume : Measure (Space d)).restrict Q
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  let L := fromL2 ρ (linSpecP hp)
  have hv : MemLp (fun ξ => L (phaseVector ρ ξ)) 2 μ :=
    (phaseVector_mem ρ μ).continuousLinearMap_comp L
  refine ⟨‖synthesis hv‖ ^ 2, sq_nonneg _, ?_⟩
  intro g hg
  exact (extension_energyP μ L (lin_energyMapP ρ hp) hg).symm.trans_le
    (function_bound hv le_rfl g hg)

theorem exists_dirac_localP (d : ℕ) {p : ℝ} (hp : 2 < p) (R : ℝ) :
    ∃ U, 0 ≤ U ∧ LocalEstimateP (Measure.dirac (0 : Space d)) (cube R) p U :=
  exists_bounded_localP _ hp bounded_cube

theorem stage_sample_posP (ha : 0 < α) (d j : ℕ) : 0 < stageNP d α j := by
  exact_mod_cast (zero_lt_one.trans_le (stageN_ge_oneP ha d j))

theorem exists_stage_sample_withP (ν : ProbabilityMeasure (Space d))
    (ha : 0 < α) (had : α < d) (j : ℕ) (hU : 0 ≤ U)
    (h : UniformEstimateP (ν : Measure (Space d)) (2*d/α) U)
    (P : (Fin (stageNP d α j) → Space d) → Prop)
    (hP : (iid (stageNP d α j) (ν : Measure (Space d))).real {x | ¬P x} < 11/12) :
    ∃ x : Fin (stageNP d α j) → Space d, P x ∧
      LocalEstimateP (empirical x) (cube (stageR α j / 2)) (2*d/α)
        ((1+stageEps α j)*U + localCostP (2*d/α) (stageEps α j) (stageM d α j) (stageNP d α j)) := by
  have hp : 2 < 2*(d:ℝ)/α := (lt_div_iff₀ ha).mpr (by linarith)
  exact exists_local_sampleP (ν : Measure (Space d)) hp (stage_sample_posP ha d j)
    (stageEps_pos α j) (stageEps_le_one ha j) hU bounded_cube (stage_volume_le d α j)
    (h _ measurableSet_cube bounded_cube) P hP

theorem exists_stage_sampleP (ν : ProbabilityMeasure (Space d))
    (ha : 0 < α) (had : α < d) (j : ℕ) (hU : 0 ≤ U)
    (h : UniformEstimateP (ν : Measure (Space d)) (2*d/α) U) :
    ∃ x : Fin (stageNP d α j) → Space d, (∀ i, x i ∈ (ν : Measure (Space d)).support) ∧
      LocalEstimateP (empirical x) (cube (stageR α j / 2)) (2*d/α)
        ((1+stageEps α j)*U + localCostP (2*d/α) (stageEps α j) (stageM d α j) (stageNP d α j)) := by
  refine exists_stage_sample_withP ν ha had j hU h
    (fun x => ∀ i, x i ∈ (ν : Measure (Space d)).support) ?_
  rw [measureReal_def, ae_iff.mp (sample_support (ν : Measure (Space d)) (stageNP d α j))]
  norm_num

theorem exists_stage_sample_fourierP (ν : ProbabilityMeasure (Space d))
    (ha : 0 < α) (had : α < d) (j : ℕ) (hU : 0 ≤ U)
    (h : UniformEstimateP (ν : Measure (Space d)) (2*d/α) U)
    (hμ : ∀ ξ ∈ (ν : Measure (Space d)).support, ‖ξ‖ ≤ B)
    (hB : 0 < B) (hR : 0 < R) (hacc : 0 < a)
    (hgrid : gridCost d B R a * (4*Real.exp (-(stageNP d α j:ℝ)*a^2/32)) < 11/12) :
    ∃ x : Fin (stageNP d α j) → Space d, FourierGood (ν : Measure (Space d)) R a x ∧
      LocalEstimateP (empirical x) (cube (stageR α j / 2)) (2*d/α)
        ((1+stageEps α j)*U + localCostP (2*d/α) (stageEps α j) (stageM d α j) (stageNP d α j)) := by
  exact exists_stage_sample_withP ν ha had j hU h (FourierGood (ν : Measure (Space d)) R a)
    ((fourier_failure _ hμ (stage_sample_posP ha d j) hB hR hacc).trans_lt hgrid)

#print axioms exists_dirac_localP
#print axioms exists_stage_sampleP
#print axioms exists_stage_sample_fourierP

end Lorentz.Net
