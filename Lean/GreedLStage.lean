import GreedLFourier
import Cube
import RearrLoss
import PairFourier

/-! Simultaneous selection at the prescribed dyadic stages. The two events
are intersected in a single product space, without an independence assumption.
The initial local estimate uses the norm of the actual synthesis operator. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory Lorentz.Pair Lorentz.Rearr Lorentz.Norm Lorentz.Geom

variable {n d : ℕ} {α p U B R a : ℝ}

theorem support_empirical_subset {μ : Measure (Space d)} {x : Sample n (Space d)}
    (h : ∀ i, x i ∈ μ.support) : (empirical x).support ⊆ μ.support :=
  Measure.support_subset_of_isClosed μ.isClosed_support
    (empirical_ae x (p := fun ξ => ξ ∈ μ.support) h)

theorem exists_bounded_local (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hp : 2 < p) {Q : Set (Space d)} (hQ : Bornology.IsBounded Q) :
    ∃ U, 0 ≤ U ∧ LocalEstimate μ Q p U := by
  let ρ := (volume : Measure (Space d)).restrict Q
  let _ : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  let L := fromL2 ρ (expSpec hp)
  have hv : MemLp (fun ξ => L (phaseVector ρ ξ)) 2 μ :=
    (phaseVector_mem ρ μ).continuousLinearMap_comp L
  refine ⟨‖synthesis hv‖ ^ 2, sq_nonneg _, ?_⟩
  intro g hg
  exact (extension_energy μ L (exp_energyMap ρ hp) hg).symm.trans_le
    (function_bound hv le_rfl g hg)

theorem exists_dirac_local (d : ℕ) {p : ℝ} (hp : 2 < p) (R : ℝ) :
    ∃ U, 0 ≤ U ∧ LocalEstimate (Measure.dirac (0 : Space d)) (cube R) p U :=
  exists_bounded_local _ hp bounded_cube

theorem stage_volume_le (d : ℕ) (α : ℝ) (j : ℕ) :
    ((volume : Measure (Space d)).restrict (cube (stageR α j / 2))).real Set.univ ≤
      2 ^ (stageM d α j + 1) := by
  have hR : 0 < stageR α j := mul_pos (stageL_pos α j) (by positivity)
  rw [measureReal_restrict_apply_univ, volume_cube (half_pos hR).le, mul_div_cancel₀ _ two_ne_zero]
  exact (stageR_pow_le d α j).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))

theorem stage_sample_pos (ha : 0 < α) (d j : ℕ) : 0 < stageN d α j := by
  exact_mod_cast (zero_lt_one.trans_le (stageN_ge_one ha d j))

theorem exists_stage_sample_with (ν : ProbabilityMeasure (Space d))
    (ha : 0 < α) (had : α < d) (j : ℕ) (hU : 0 ≤ U)
    (h : UniformEstimate (ν : Measure (Space d)) (2*d/α) U)
    (P : (Fin (stageN d α j) → Space d) → Prop)
    (hP : (iid (stageN d α j) (ν : Measure (Space d))).real {x | ¬P x} < 11/12) :
    ∃ x : Fin (stageN d α j) → Space d, P x ∧
      LocalEstimate (empirical x) (cube (stageR α j / 2)) (2*d/α)
        ((1+stageEps α j)*U + localCost (2*d/α) (stageEps α j) (stageM d α j) (stageN d α j)) := by
  have hp : 2 < 2*(d:ℝ)/α := (lt_div_iff₀ ha).mpr (by linarith)
  exact exists_local_sample (ν : Measure (Space d)) hp (stage_sample_pos ha d j)
    (stageEps_pos α j) (stageEps_le_one ha j) hU bounded_cube (stage_volume_le d α j)
    (h _ measurableSet_cube bounded_cube) P hP

theorem exists_stage_sample (ν : ProbabilityMeasure (Space d))
    (ha : 0 < α) (had : α < d) (j : ℕ) (hU : 0 ≤ U)
    (h : UniformEstimate (ν : Measure (Space d)) (2*d/α) U) :
    ∃ x : Fin (stageN d α j) → Space d, (∀ i, x i ∈ (ν : Measure (Space d)).support) ∧
      LocalEstimate (empirical x) (cube (stageR α j / 2)) (2*d/α)
        ((1+stageEps α j)*U + localCost (2*d/α) (stageEps α j) (stageM d α j) (stageN d α j)) := by
  refine exists_stage_sample_with ν ha had j hU h
    (fun x => ∀ i, x i ∈ (ν : Measure (Space d)).support) ?_
  rw [measureReal_def, ae_iff.mp (sample_support (ν : Measure (Space d)) (stageN d α j))]
  norm_num

theorem exists_stage_sample_fourier (ν : ProbabilityMeasure (Space d))
    (ha : 0 < α) (had : α < d) (j : ℕ) (hU : 0 ≤ U)
    (h : UniformEstimate (ν : Measure (Space d)) (2*d/α) U)
    (hμ : ∀ ξ ∈ (ν : Measure (Space d)).support, ‖ξ‖ ≤ B)
    (hB : 0 < B) (hR : 0 < R) (hacc : 0 < a)
    (hgrid : gridCost d B R a * (4*Real.exp (-(stageN d α j:ℝ)*a^2/32)) < 11/12) :
    ∃ x : Fin (stageN d α j) → Space d, FourierGood (ν : Measure (Space d)) R a x ∧
      LocalEstimate (empirical x) (cube (stageR α j / 2)) (2*d/α)
        ((1+stageEps α j)*U + localCost (2*d/α) (stageEps α j) (stageM d α j) (stageN d α j)) := by
  exact exists_stage_sample_with ν ha had j hU h (FourierGood (ν : Measure (Space d)) R a)
    ((fourier_failure _ hμ (stage_sample_pos ha d j) hB hR hacc).trans_lt hgrid)

#print axioms exists_dirac_local
#print axioms exists_stage_sample
#print axioms exists_stage_sample_fourier

end Lorentz.Net
