import PairIterate
import RearrDecay

/-! The Fourier transform of a weak limit of the sampled, smoothed laws
satisfies the exponential-weight estimate (2). Every finite stage satisfies
the same estimate uniformly, so no growth of the subsequence indices is needed. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Rearr Filter Topology
open Lorentz.Smooth (IsSmoothing)

theorem weak_fourier_decay {d : ℕ} {α : ℝ} {σ μ : ProbabilityMeasure (Space d)}
    {ν : ℕ → ProbabilityMeasure (Space d)} {φ : ℕ → ℕ}
    (ha : 0 < α) (hσ : Rapid σ)
    (h0 : IsSmoothing ⟨Measure.dirac 0, inferInstance⟩ σ (ν 0) 1)
    (hstep : FourierSteps ν σ α)
    (ht : Tendsto (ν ∘ φ) atTop (𝓝 μ)) :
    FourierDecay μ α := by
  obtain ⟨l,K,hK,hl⟩ := decay_lower_exists d ha
  obtain ⟨m,C,hC,hb⟩ := decay_sum_exists d ha
  exact decay_from_sum ha hK hl hC hb hσ h0 hstep ht

#print axioms weak_fourier_decay
end
end Lorentz.Pair
