import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open MeasureTheory Finset Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [SeminormedAddCommGroup F]

/-- Decreasing rearrangement at positive volume. Used for essentially bounded functions. -/
def rearr (μ : Measure X) (f : X → F) (t : ℝ) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ μ {x | a < ‖f x‖} ≤ ENNReal.ofReal t}

def weightedBound (μ : Measure X) (f : X → F) (W : ℕ → ℝ) (p B : ℝ) : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range n, (W k * ((2:ℝ)^k)^(1/p) * rearr μ f (2^k))^2 ≤ B^2

/-- The s-th power of the integral Lorentz quasi-norm for finite secondary index s. -/
def lorentzMass (μ : Measure X) (f : X → F) (p s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(s/p-1) * rearr μ f t ^ s)

variable {μ : Measure X} {f : X → F} {B a t r p : ℝ}

theorem rearr_nonneg (μ : Measure X) (f : X → F) (t : ℝ) : 0 ≤ rearr μ f t :=
  Real.sInf_nonneg fun _ hx => hx.1

theorem rearr_le_of_measure_le (ha : 0 ≤ a)
    (hm : μ {x | a < ‖f x‖} ≤ ENNReal.ofReal t) : rearr μ f t ≤ a :=
  csInf_le (show BddBelow {a : ℝ | 0 ≤ a ∧ μ {x | a < ‖f x‖} ≤ ENNReal.ofReal t} from
    ⟨0, fun _ hx => hx.1⟩) ⟨ha, hm⟩

theorem measure_above_aeBound (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) : μ {x | B < ‖f x‖} = 0 := by
  simpa only [ae_iff, not_le] using hf

theorem rearr_le_of_aeBound (hB : 0 ≤ B) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) (t : ℝ) :
    rearr μ f t ≤ B :=
  rearr_le_of_measure_le hB ((measure_above_aeBound hf).le.trans bot_le)

theorem rearr_antitone (hB : 0 ≤ B) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    Antitone (rearr μ f) := by
  intro t r htr
  apply le_csInf
  · exact ⟨B, hB, (measure_above_aeBound hf).le.trans bot_le⟩
  · intro x hx
    exact rearr_le_of_measure_le hx.1 (hx.2.trans (ENNReal.ofReal_le_ofReal htr))

theorem measure_gt_of_lt_rearr (ha : 0 ≤ a) (h : a < rearr μ f t) :
    ENNReal.ofReal t < μ {x | a < ‖f x‖} :=
  lt_of_not_ge fun he => h.not_ge (rearr_le_of_measure_le ha he)

end Lorentz.Rearr
