import GreedLBridge
import PairIID

/-! The independent-sample operator estimate (9). The sample space carries
the product law, and every operator below uses the actual L² domain over
its indicated measure. The proof allows repetitions and uncountable duals. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory Lorentz.Pair

variable {Ω E : Type*} [TopologicalSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [MeasurableSingletonClass Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  {v : Ω → E} {n : ℕ} {H C ε : ℝ}

/-- Failure probability in (9), with the explicit constant sampleConst C. -/
theorem operator_failure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hs : Smooth E C) (hc : 0 ≤ C) (hn : 0 < n) (hv : Continuous v)
    (hH : 0 < H) (hb : ∀ x, ‖v x‖ ≤ H) (hp : 0 < ε) (he : ε ≤ 1) :
    (iid n μ).real {x : Fin n → Ω |
      (1+ε) * ‖synthesis (dictionary_mem μ hv hb)‖ ^ 2 +
        sampleConst C * H^2 * (1+Real.log n)^2 / (ε^3 * n) <
        ‖synthesis (sample_mem hn x hv hb)‖ ^ 2} ≤ 1/12 := by
  apply (measureReal_mono (μ := iid n μ) (failure_subset (μ := μ) hn hv hH hb hp C)).trans
  exact iid_bound μ (scoreTest v H) hn
    (splitConst_pos (by positivity : 0 ≤ 192 * (C+1))).le zero_lt_one hp he
    (scoreTest_continuous hv H) (scoreTest_bound hH hb) (scoreTest_split hs hc hn hH hb)

/-- The empirical operator norm estimate holds with probability at least 11/12. -/
theorem operator_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hs : Smooth E C) (hc : 0 ≤ C) (hn : 0 < n) (hv : Continuous v)
    (hH : 0 < H) (hb : ∀ x, ‖v x‖ ≤ H) (hp : 0 < ε) (he : ε ≤ 1) :
    11/12 ≤ (iid n μ).real {x : Fin n → Ω |
      ‖synthesis (sample_mem hn x hv hb)‖ ^ 2 ≤
      (1+ε) * ‖synthesis (dictionary_mem μ hv hb)‖ ^ 2 +
        sampleConst C * H^2 * (1+Real.log n)^2 / (ε^3 * n)} := by
  let A := (1+ε) * ‖synthesis (dictionary_mem μ hv hb)‖ ^ 2 +
    sampleConst C * H^2 * (1+Real.log n)^2 / (ε^3 * n)
  let B := {x : Fin n → Ω | A < ‖synthesis (sample_mem hn x hv hb)‖ ^ 2}
  have hB : MeasurableSet B := (isOpen_empirical_gt hn hv hb A).measurableSet
  have h : (iid n μ).real B ≤ 1/12 := operator_failure μ hs hc hn hv hH hb hp he
  have hsuc : 11/12 ≤ (iid n μ).real Bᶜ := by
    rw [probReal_compl_eq_one_sub hB]
    linarith
  refine hsuc.trans (measureReal_mono ?_)
  intro x hx
  simp only [Set.mem_compl_iff, B, A, Set.mem_ofPred_eq, not_lt] at hx
  exact hx

/-- A sample satisfying (9) and any additional constraint whose exceptional
probability is less than 11/12. No independence of the constraints is used. -/
theorem exists_operator_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hs : Smooth E C) (hc : 0 ≤ C) (hn : 0 < n) (hv : Continuous v)
    (hH : 0 < H) (hb : ∀ x, ‖v x‖ ≤ H) (hp : 0 < ε) (he : ε ≤ 1)
    (P : (Fin n → Ω) → Prop) (hP : (iid n μ).real {x | ¬P x} < 11/12) :
    ∃ x : Fin n → Ω, P x ∧ ‖synthesis (sample_mem hn x hv hb)‖ ^ 2 ≤
      (1+ε) * ‖synthesis (dictionary_mem μ hv hb)‖ ^ 2 +
        sampleConst C * H^2 * (1+Real.log n)^2 / (ε^3 * n) := by
  by_contra h
  apply hP.not_ge
  refine (operator_sample μ hs hc hn hv hH hb hp he).trans (measureReal_mono ?_)
  exact fun x hx hp' => h ⟨x,hp',hx⟩

#print axioms operator_failure
#print axioms operator_sample
#print axioms exists_operator_sample
end Lorentz.Net
