import Statement
import PolyEndpoint
import DimPolynomial
import PolyCoverCost

/-! Quantitative consequences for each of the two probability laws. -/
open MeasureTheory Filter Metric
open scoped MeasureTheory ENNReal
noncomputable section
namespace Lorentz
open Geom Rearr
variable {d : ℕ} {α : ℝ}

theorem exponential_cost (ha : 0 < α) (had : α < (d:ℝ)) :
    ∃ μ : ProbabilityMeasure (Space d),
      let F := (μ : Measure (Space d)).support
      IsCompact F ∧ dimH F = ENNReal.ofReal α ∧ AllIndices μ (index d α) ∧
      (∃ C : ℝ, 0 < C ∧ StrongEstimate μ (index d α) C) ∧
      Pair.FourierDecay μ α ∧
      Summable (fun j : ℕ => (2:ℝ)^(α*j) * expWeight (d*j)^2 / coverCount F (radius j)) := by
  obtain ⟨σ,hc,hd,_,_,hi,_,_,hf,_,⟨_,_,hU⟩,_⟩ := endpoint_geometry ha had
  have hp := zero_lt_two.trans (index_gt ha had)
  exact ⟨σ,hc,hd,hi,strong_of_finite hp (hi.1 _ hp),hf,cover_cost ha had σ hc hU⟩

theorem polynomial_cost (ha : 0 < α) (had : α < (d:ℝ)) :
    ∃ μ : ProbabilityMeasure (Space d),
      let F := (μ : Measure (Space d)).support
      IsCompact F ∧ dimH F = ENNReal.ofReal α ∧ AllIndicesP μ (index d α) ∧
      FiniteEstimate μ (index d α) 1 ∧ (∃ C : ℝ, 0 < C ∧ StrongEstimate μ (index d α) C) ∧
      Pair.FourierDecayP μ α ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
        coverCount F (radius j) ≤ C * (2:ℝ)^(α*j) * ((j:ℝ)+1)^10) ∧
      Summable (fun j : ℕ => (2:ℝ)^(α*j) * linWeight (d*j)^2 / coverCount F (radius j)) := by
  obtain ⟨σ,hc,hd,_,_,hi,hcov,_,hf,_,⟨_,_,hU⟩,_⟩ := polynomial_geometry ha had
  have hp := index_gt ha had
  exact ⟨σ,hc,hd,hi,hi.1 _ (by norm_num),strong_of_finite (zero_lt_two.trans hp)
    (hi.1 _ (by linarith)),hf,hcov.polynomial,cover_costP ha had σ hc hU⟩
end Lorentz
