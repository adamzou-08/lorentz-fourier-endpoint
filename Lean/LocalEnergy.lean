import WeakExtension
import RearrVolume
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Lorentz.Norm
def Xenergy (m : Measure (Space d)) (p : ℝ) (f : Space d → ℂ) : ℝ :=
  Xsq m (ENNReal.ofReal (2*p)) leftCoeff (rightCoeff (ENNReal.ofReal (2*p)))
    (scaleCoeff expWeight p) f

def LocalEstimate (ν : Measure (Space d)) (Q : Set (Space d)) (p U : ℝ) : Prop :=
  ∀ g : Space d → ℂ, MemLp g 2 ν →
    Xenergy (volume.restrict Q) p (extension ν g) ≤ U * (lpNorm g 2 ν)^2

def UniformEstimate (ν : Measure (Space d)) (p U : ℝ) : Prop :=
  ∀ Q : Set (Space d), MeasurableSet Q → Bornology.IsBounded Q → LocalEstimate ν Q p U

theorem extension_continuous (hg : MemLp g 2 (μ : Measure (Space d))) :
    Continuous (extension μ g) := by
  exact continuous_of_dominated (F:=fun x ξ => phase x ξ * g ξ)
    (fun x => (extension_int hg x).aestronglyMeasurable)
    (fun x => .of_forall fun ξ => by simp)
    (hg.integrable (by norm_num)).norm
    (.of_forall fun ξ => by unfold phase; fun_prop)

theorem extension_local_mem (hg : MemLp g 2 (μ : Measure (Space d)))
    {Q : Set (Space d)} (hb : Bornology.IsBounded Q) :
    MemLp (extension μ g) 2 (volume.restrict Q) := by
  let : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr (hb.measure_lt_top.ne)
  exact MemLp.of_bound (extension_continuous hg).aestronglyMeasurable
    (lpNorm g 2 (μ : Measure (Space d))) (.of_forall (norm_extension_le hg))

theorem rearr_cut {Q : Set (Space d)} (hQ : MeasurableSet Q) (f : Space d → ℂ) (t : ℝ) :
    rearr volume (Q.indicator f) t = rearr (volume.restrict Q) f t := by
  unfold rearr
  congr 1
  ext a
  change (0 ≤ a ∧ _ ) ↔ (0 ≤ a ∧ _)
  refine and_congr_right fun ha => ?_
  rw [Measure.restrict_apply' hQ]
  have he : {x | a < ‖Q.indicator f x‖} = {x | a < ‖f x‖} ∩ Q := by
    ext x
    by_cases hx : x ∈ Q
    · simp [hx]
    · simp [hx, ha.not_gt]
  rw [he]
end Lorentz
