import GreedLEmpirical
import GreedLSplit
import PairArithmetic

/-! Continuous scalar tests for independent sampling and the operator event. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory Lorentz.Pair

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {v : Ω → E} {n : ℕ} {H C ε : ℝ}

/-- The numerical constant used with the unnormalized moments. -/
def sampleConst (C : ℝ) : ℝ := iidConst (splitConst (192 * (C + 1)))

theorem sampleConst_pos (hc : 0 ≤ C) : 0 < sampleConst C :=
  iidConst_pos (splitConst_pos (by positivity)).le

def scoreTest (v : Ω → E) (H : ℝ) (ℓ : UnitDual E) (x : Ω) : ℝ :=
  ‖test v H ℓ x‖ ^ 2

theorem scoreTest_bound (hH : 0 < H) (hv : ∀ x, ‖v x‖ ≤ H)
    (ℓ : UnitDual E) (x : Ω) : scoreTest v H ℓ x ∈ Set.Icc 0 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) (test_bound hH hv ℓ x)⟩

theorem scoreTest_continuous [TopologicalSpace Ω] (hv : Continuous v)
    (H : ℝ) (ℓ : UnitDual E) : Continuous (scoreTest v H ℓ) :=
  (test_continuous hv H ℓ).norm.pow 2

theorem scoreTest_split (hs : Smooth E C) (hc : 0 ≤ C) (hn : 0 < n)
    (hH : 0 < H) (hv : ∀ x, ‖v x‖ ≤ H) (t : Slot n → Ω)
    (η : ℝ) (hp : 0 < η) (he : η ≤ 1) :
    Usually n (1/16) (fun ω => ∀ ℓ : UnitDual E,
      pick ω (fun j => scoreTest v H ℓ (t j)) ≤
      (1+η)/2 * pool (fun j => scoreTest v H ℓ (t j)) +
      splitConst (192 * (C + 1)) * 1 * (1+Real.log n)^2 / η^3) := by
  let w : Slot n → E := fun i => (H:ℂ)⁻¹ • v (t i)
  have hw (i : Slot n) : ‖w i‖ ≤ 1 := by
    rw [show w i = (H:ℂ)⁻¹ • v (t i) from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hH.le, inv_mul_le_iff₀ hH, mul_one]
    exact hv _
  apply (paired_split hs hc hn w hw hp he).weaken le_rfl
  intro ω hω ℓ
  rw [mul_one]
  exact hω ℓ ℓ.property

variable [TopologicalSpace Ω] [SecondCountableTopology Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [MeasurableSingletonClass Ω] {μ : Measure Ω}

omit [MeasurableSingletonClass Ω] [NormedSpace ℂ E] in
theorem dictionary_mem (μ : Measure Ω) [IsFiniteMeasure μ] (hv : Continuous v)
    (hb : ∀ x, ‖v x‖ ≤ H) : MemLp v 2 μ :=
  MemLp.of_bound hv.aestronglyMeasurable H (Filter.Eventually.of_forall hb)

omit [MeasurableSingletonClass Ω] [NormedSpace ℂ E] in
theorem sample_mem (hn : 0 < n) (x : Fin n → Ω) (hv : Continuous v)
    (hb : ∀ x, ‖v x‖ ≤ H) : MemLp v 2 (empirical x) := by
  let _ := empirical_prob hn x
  exact dictionary_mem (empirical x) hv hb

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Dominate the operator failure event by the union of the scalar test events.
This inclusion needs no measurable selector for a maximizing functional. -/
theorem failure_subset [IsProbabilityMeasure μ] (hn : 0 < n) (hv : Continuous v)
    (hH : 0 < H) (hb : ∀ x, ‖v x‖ ≤ H) (he : 0 < ε) (C : ℝ) :
    {x : Fin n → Ω |
      (1+ε) * ‖synthesis (dictionary_mem μ hv hb)‖ ^ 2 +
        sampleConst C * H^2 * (1+Real.log n)^2 / (ε^3 * n) <
        ‖synthesis (sample_mem hn x hv hb)‖ ^ 2} ⊆
    {x : Fin n → Ω | ∃ ℓ : UnitDual E,
      (1+ε) * n * (∫ t, scoreTest v H ℓ t ∂μ) +
        iidConst (splitConst (192 * (C + 1))) * 1 * (1+Real.log n)^2 / ε^3 <
        ∑ i, scoreTest v H ℓ (x i)} := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  by_contra ht
  have h : ∀ ℓ : UnitDual E, (∑ i, ‖test v H ℓ (x i)‖ ^ 2) ≤
      (1+ε) * n * (∫ t, ‖test v H ℓ t‖ ^ 2 ∂μ) +
      iidConst (splitConst (192 * (C + 1))) * 1 * (1+Real.log n)^2 / ε^3 :=
    fun ℓ => le_of_not_gt (fun hℓ => ht ⟨ℓ, hℓ⟩)
  apply hx.not_ge
  refine (empirical_transfer (dictionary_mem μ hv hb) hn x (sample_mem hn x hv hb)
    hH (by positivity : 0 ≤ 1 + ε) h).trans_eq ?_
  unfold sampleConst
  ring


/-- The squared norm of the empirical synthesis map is lower semicontinuous.
This follows by expressing a strict superlevel as a union of open test sets. -/
theorem isOpen_empirical_gt (hn : 0 < n) (hv : Continuous v)
    (hb : ∀ x, ‖v x‖ ≤ H) (A : ℝ) :
    IsOpen {x : Fin n → Ω | A < ‖synthesis (sample_mem hn x hv hb)‖ ^ 2} := by
  let S (ℓ : UnitDual E) (x : Fin n → Ω) :=
    (∑ i, ‖ℓ.val (v (x i))‖ ^ 2) / (n:ℝ)
  have eq : {x : Fin n → Ω | A < ‖synthesis (sample_mem hn x hv hb)‖ ^ 2} =
      ⋃ ℓ : UnitDual E, {x | A < S ℓ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      by_contra ht
      apply hx.not_ge
      apply opNorm_sq_le_of_moments
      intro ℓ hℓ
      rw [empirical_integral]
      exact le_of_not_gt (fun hl => ht ⟨⟨ℓ,hℓ⟩,hl⟩)
    · rintro ⟨ℓ,hℓ⟩
      have hm := moment_le_opNorm_sq (sample_mem hn x hv hb) ℓ.property
      rw [empirical_integral] at hm
      exact hℓ.trans_le hm
  rw [eq]
  apply isOpen_iUnion
  intro ℓ
  apply isOpen_lt continuous_const
  exact (continuous_finsetSum Finset.univ (fun i _ =>
    (ℓ.val.continuous.comp (hv.comp (continuous_apply i))).norm.pow 2)).div_const _

#print axioms failure_subset
#print axioms isOpen_empirical_gt
end Lorentz.Net
