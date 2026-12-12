import RearrPolynomial
import RearrBall

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [SeminormedAddCommGroup F]
variable {μ : Measure X} {f : X → F} {p s : ℝ}

/-- The integral is the usual rearrangement expression with weight dt / t. -/
theorem lorentzMass_eq (μ : Measure X) (f : X → F) (p s : ℝ) :
    lorentzMass μ f p s =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (((t ^ (1/p) * rearr μ f t)^s) / t) := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [Real.mul_rpow (by positivity : 0 ≤ t ^ (1/p)) (rearr_nonneg _ _ _), ← Real.rpow_mul ht.le,
    show (1:ℝ)/p*s = s/p by ring, Real.rpow_sub ht, Real.rpow_one, div_mul_eq_mul_div]

theorem weightedBound_mono {W : ℕ → ℝ} {B C : ℝ}
    (h : weightedBound μ f W p B) (hB : 0 ≤ B) (hBC : B ≤ C) :
    weightedBound μ f W p C :=
  fun n => (h n).trans (pow_le_pow_left₀ hB hBC 2)

theorem lorentz_bound_separate (μ : Measure X) (F : Type*) [SeminormedAddCommGroup F]
    (hp : 0 < p) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → F) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ᵐ x ∂μ, ‖f x‖ ≤ A) → weightedBound μ f expWeight p B →
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (((t ^ (1/p) * rearr μ f t)^s) / t))
       ≤ ENNReal.ofReal (C * (A+B)^s) := by
  obtain ⟨C,hC,h⟩ := lorentzMass_uniform_exp μ F hp hs
  refine ⟨C,hC,?_⟩
  intro f A B hA hB hf hw
  rw [← lorentzMass_eq]
  exact h f (A+B) (add_nonneg hA hB)
    (hf.mono fun _ hx => hx.trans (le_add_of_nonneg_right hB))
    (weightedBound_mono hw hB (le_add_of_nonneg_left hA))

end Lorentz.Rearr
