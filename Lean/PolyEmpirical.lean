import SmoothEmpirical
import PolyUniform

/-! Smoothing of finite input probabilities for the linear scale weight.
We use the same Parseval frame and the same atomwise coefficient choices. -/
noncomputable section
open MeasureTheory Filter Finset
namespace Lorentz.Smooth

variable {d : ℕ} {ρ ν σ : ProbabilityMeasure (Space d)} {p h L U : ℝ}
  {b A : ℕ} {C : ℝ} {ψ : Mode d → Space d → ℂ}

/-- Use one Parseval frame repeatedly on the fibres of the product probability. -/
theorem Frame.smoothingP (fr : Frame ν b C ψ)
    (hb : d + 2 ≤ b) (hA : 2 * A ≤ b) (hp : 2 < p)
    (hρ : (ρ : Measure (Space d)).support.Finite)
    (hh : 0 < h) (hL : 1 ≤ L) (hU : 0 ≤ U)
    (hl : LocalEstimateP (ρ : Measure (Space d)) (cube (L/(2*h))) p U)
    (hc : IsSmoothing ρ ν σ h) :
    UniformEstimateP (σ : Measure (Space d)) p
      ((1 + lossConst (Fin d) C b / L^A) * U) := by
  classical
  refine uniform_from_modesP hh hL hp hU hb hA hl hc ψ fr.mass fr.decay ?_
  intro g hg
  let G := fun ξ z => g (ξ + h • z)
  let coeff := fun ξ =>
    if H : MemLp (G ξ) 2 (ν : Measure (Space d)) then
      (fr.expand (G ξ) H).choose else 0
  refine ⟨fun i ξ => coeff ξ i, fun i => mem_on_atoms hρ _, ?_, ?_⟩
  · filter_upwards [hc.fibre_mem hg] with ξ hξ
    change MemLp (G ξ) 2 (ν : Measure (Space d)) at hξ
    dsimp only [coeff]
    rw [dite_eq_left hξ]
    exact (fr.expand (G ξ) hξ).choose_spec.1
  · intro x
    filter_upwards [hc.fibre_mem hg] with ξ hξ
    change MemLp (G ξ) 2 (ν : Measure (Space d)) at hξ
    dsimp only [coeff]
    rw [dite_eq_left hξ]
    exact (fr.expand (G ξ) hξ).choose_spec.2 (h • x)

/-- A single multiplier constant works for every finite input probability,
every bandwidth h, and every localization parameter L. -/
theorem empiricalP (d A : ℕ) {p : ℝ} (hp : 2 < p) :
    ∃ b : ℕ, ∀ ν : ProbabilityMeasure (Space d), ∀ C : ℝ, ∀ ψ : Mode d → Space d → ℂ,
    0 < C → Frame ν b C ψ → ∃ B : ℝ, 0 ≤ B ∧
      ∀ (ρ : ProbabilityMeasure (Space d)) (h L U : ℝ),
      (ρ : Measure (Space d)).support.Finite → 0 < h → 16 ≤ L → 0 ≤ U →
      LocalEstimateP (ρ : Measure (Space d)) (cube (L/h/2)) p U →
      ∃ σ : ProbabilityMeasure (Space d), IsSmoothing ρ ν σ h ∧
        UniformEstimateP (σ : Measure (Space d)) p ((1+B*(L^A)⁻¹)*U) := by
  let b := max (d + 2) (2 * A)
  refine ⟨b, ?_⟩
  intro ν C ψ _hC fr
  have hd : 0 ≤ latticeConst (Fin d) := latticeConst_nonneg
  refine ⟨lossConst (Fin d) C b, by unfold lossConst; dsimp; positivity, ?_⟩
  intro ρ h L U hρ hh hL hU hl
  let σ : ProbabilityMeasure (Space d) :=
    ⟨Measure.map (addNoise h) ((ρ : Measure (Space d)).prod (ν : Measure (Space d))),
      inferInstance⟩
  have hc : IsSmoothing ρ ν σ h := rfl
  refine ⟨σ, hc, ?_⟩
  rw [← div_eq_mul_inv]
  rw [div_div, mul_comm h (2:ℝ)] at hl
  exact fr.smoothingP (le_max_left _ _) (le_max_right _ _) hp hρ hh
    (by linarith) hU hl hc

end Lorentz.Smooth
