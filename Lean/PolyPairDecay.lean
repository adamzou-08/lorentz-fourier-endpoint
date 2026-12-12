import PolyPairIterate
import PolyDecay

/-! The Fourier transform of a weak limit of the sampled, smoothed laws
satisfies the linear-weight estimate (2). Every finite stage satisfies
the same estimate uniformly, so no growth of the subsequence indices is needed. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Rearr Filter Topology
open Lorentz.Smooth (IsSmoothing)

theorem weak_fourier_decayP {d : ℕ} {α : ℝ} {σ μ : ProbabilityMeasure (Space d)}
    {ν : ℕ → ProbabilityMeasure (Space d)} {φ : ℕ → ℕ}
    (ha : 0 < α) (hσ : Rapid σ)
    (h0 : IsSmoothing ⟨Measure.dirac 0, inferInstance⟩ σ (ν 0) 1)
    (hstep : FourierStepsP ν σ α)
    (ht : Tendsto (ν ∘ φ) atTop (𝓝 μ)) :
    FourierDecayP μ α := by
  obtain ⟨l,K,hK,hl⟩ := decay_lower_existsP d ha
  obtain ⟨m,C,hC,hb⟩ := decay_sum_existsP d ha
  exact decay_from_sumP ha hK hl hC hb hσ h0 hstep ht

#print axioms weak_fourier_decayP
end
end Lorentz.Pair
