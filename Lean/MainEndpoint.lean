import Construction
import SmoothEmpirical
import FrameBuild
import RearrClassical
import DimObstruction
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Geom
open scoped MeasureTheory
/-- All dimensions and all real dimensions strictly between zero and d.
The same probability law works simultaneously for all secondary indices. -/
theorem endpoint {α : ℝ} (ha : 0 < α) (had : α < (d:ℝ)) :
    Endpoint d α := by
  obtain ⟨A,hA⟩ := exists_nat_gt (2 / stageDelta α)
  obtain ⟨b,hb⟩ := Smooth.empirical d A (index_gt ha had)
  obtain ⟨ν,C,ψ,hs,hC,hψ⟩ := Smooth.exists_frame d b
  obtain ⟨B,hB,h⟩ := hb ν C ψ hC hψ
  exact endpoint_of_smoother ha had hB hA.le hs h

/-- A statement with the Lorentz mass, Fourier integral, and exponents displayed,
using Mathlib's dimension, support, Lebesgue measure and L² conventions. -/
theorem fourier_extension {α : ℝ} (ha : 0 < α) (had : α < (d:ℝ)) :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      let m := (μ : Measure (EuclideanSpace ℝ (Fin d)))
      let F := m.support
      let p := 2 * (d:ℝ) / α
      let E := fun (g : Space d → ℂ) (x : Space d) =>
        ∫ ξ, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g ξ ∂m
      IsCompact F ∧ dimH F = ENNReal.ofReal α ∧
      Tendsto (fun r : ℝ => Real.log (coverCount F r) / (-Real.log r)) (𝓝[>] 0) (𝓝 α) ∧
      (∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧
        ∀ g : Space d → ℂ, MemLp g 2 m →
        (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (((t^(1/p)*rearr volume (E g) t)^s)/t)) ≤
          ENNReal.ofReal (C * (lpNorm g 2 m)^s)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ g : Space d → ℂ, MemLp g 2 m → ∀ t : ℝ,
        0 < t → t^(1/p) * rearr volume (E g) t ≤ C * lpNorm g 2 m) ∧
      (∀ u : ℝ, 0 < u → u < p → ∀ K : ℝ, ¬ StrongEstimate μ u K) := by
  obtain ⟨σ,hc,hh,_,hb,hs,hw⟩ := endpoint ha had
  refine ⟨σ,hc,hh,hb,?_,hw,?_⟩
  · intro s hsp
    obtain ⟨C,hC,hf⟩ := hs s hsp
    refine ⟨C,hC,fun g hg => ?_⟩
    have hi := hf g hg
    rw [lorentzMass_eq] at hi
    exact hi
  · have hσ : (σ : Measure (Space d)) (σ : Measure (Space d)).support = 1 :=
      (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp Measure.measure_compl_support
    exact fun _ hu hu' _ => no_smaller_strong ha hσ hh hu hu'
#print axioms endpoint
#print axioms fourier_extension
end Lorentz
