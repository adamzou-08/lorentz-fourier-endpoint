import LocalEnergy
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Metric
def cube {d : ℕ} (R : ℝ) := {x : Space d | ‖fun j : Fin d => x j‖ ≤ R}

theorem cube_eq (d : ℕ) (R : ℝ) :
    cube (d:=d) R = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' closedBall 0 R := by
  ext x
  simp [cube]

theorem compact_cube (d : ℕ) (R : ℝ) : IsCompact (cube (d:=d) R) := by
  rw [cube_eq]
  have he : (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' closedBall 0 R =
      (@WithLp.toLp 2 (Fin d → ℝ)) '' closedBall 0 R := by
    ext x
    exact ⟨fun h => ⟨_, h, rfl⟩, by rintro ⟨y,hy,rfl⟩; exact hy⟩
  rw [he]
  exact (isCompact_closedBall _ _).image (PiLp.continuous_toLp _ _)

theorem measurableSet_cube {R : ℝ} : MeasurableSet (cube (d:=d) R) :=
  (compact_cube d R).measurableSet

theorem bounded_cube {R : ℝ} : Bornology.IsBounded (cube (d:=d) R) :=
  (compact_cube d R).isBounded

theorem volume_cube {R : ℝ} (hr : 0 ≤ R) :
    volume.real (cube (d:=d) R) = (2*R)^d := by
  rw [cube_eq, measureReal_def, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_closedBall.nullMeasurableSet]
  have he : closedBall (0 : Fin d → ℝ) R = Icc (fun _ => -R) (fun _ => R) := by
    ext x
    simp only [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs,
      abs_le, mem_Icc, Pi.le_def, forall_and]
  rw [he, Real.volume_Icc_pi_toReal (show (fun _ : Fin d => -R) ≤ (fun _ => R) from
    fun _ => by linarith)]
  simp [two_mul]
end Lorentz
