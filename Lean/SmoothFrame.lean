import SmoothUniform

/-! Parseval data on the single, unscaled smoothing measure. -/
noncomputable section
open MeasureTheory
namespace Lorentz.Smooth
variable {d : ℕ}

structure Frame (ν : ProbabilityMeasure (Space d)) (b : ℕ) (C : ℝ)
    (ψ : Mode d → Space d → ℂ) : Prop where
  mass : ∀ x, HasSum (fun i => ‖ψ i x‖^2) 1
  decay : ∀ i x, ‖ψ i x‖ * (1 + radius x.ofLp i)^b ≤ C
  expand : ∀ g : Space d → ℂ, MemLp g 2 (ν : Measure (Space d)) →
    ∃ c : Mode d → ℂ, HasSum (fun i => ‖c i‖^2) (∫ z, ‖g z‖^2 ∂(ν : Measure (Space d))) ∧
      ∀ x, HasSum (fun i => ψ i x * c i) (∫ z, phase x z * g z ∂(ν : Measure (Space d)))

end Lorentz.Smooth
