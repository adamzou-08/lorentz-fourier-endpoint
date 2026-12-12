import LocalEnergy
import PolyWeight
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Lorentz.Norm
def XenergyP (m : Measure (Space d)) (p : ℝ) (f : Space d → ℂ) : ℝ :=
  Xsq m (ENNReal.ofReal (2*p)) leftCoeff (rightCoeff (ENNReal.ofReal (2*p)))
    (scaleCoeff linWeight p) f

def LocalEstimateP (ν : Measure (Space d)) (Q : Set (Space d)) (p U : ℝ) : Prop :=
  ∀ g : Space d → ℂ, MemLp g 2 ν →
    XenergyP (volume.restrict Q) p (extension ν g) ≤ U * (lpNorm g 2 ν)^2

def UniformEstimateP (ν : Measure (Space d)) (p U : ℝ) : Prop :=
  ∀ Q : Set (Space d), MeasurableSet Q → Bornology.IsBounded Q → LocalEstimateP ν Q p U

end Lorentz
