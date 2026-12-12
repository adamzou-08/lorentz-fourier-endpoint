import PairArithmetic
import PairFubini
import PairVariance

/-! Removal of the independent comparison sample. Bad sets are open
unions, hence measurable even for an uncountable family of tests. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Finset

variable {Ω ι : Type*} [TopologicalSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
variable {n : ℕ} {C H ε : ℝ}

omit [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem score_continuous {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (score (n := n) f) := by
  unfold score
  exact continuous_finsetSum univ (fun i _ => hf.comp (continuous_apply i))

/-- Uniform control by the population means, with no countability
restriction on the test family and with coefficient one plus epsilon. -/
theorem iid_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι → Ω → ℝ)
    (hn : 0 < n) (hC : 0 ≤ C) (hH : 0 < H) (hp : 0 < ε) (he : ε ≤ 1)
    (hcont : ∀ i, Continuous (f i)) (hf : ∀ i x, f i x ∈ Set.Icc 0 H)
    (hpair : ∀ (v : Slot n → Ω) (η : ℝ), 0 < η → η ≤ 1 →
      Usually n (1/16) (fun ω => ∀ i, pick ω (fun j => f i (v j)) ≤
        (1+η)/2 * pool (fun j => f i (v j)) + C * H * (1+log n)^2 / η^3)) :
    (iid n μ).real {x | ∃ i, (1+ε)*(n:ℝ)*(∫ y, f i y ∂μ) +
      iidConst C * H * (1+log n)^2 / ε^3 < ∑ j, f i (x j)} ≤ 1/12 := by
  let η := ε/8
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/8 := by unfold η; linarith
  let A : Set (Sample n Ω) := {x | ∃ i, (1+ε)*(n:ℝ)*(∫ y, f i y ∂μ) +
      iidConst C * H * (1+log n)^2 / ε^3 < score (f i) x}
  let B : Set (Double n Ω) := {q | ∃ i,
    (1+η)/2 * (score (f i) q.1 + score (f i) q.2) + C * H * (1+log n)^2 / η^3 <
      score (f i) q.1}
  have hsa (i : ι) := score_continuous (n := n) (hcont i)
  have ha : MeasurableSet A := by
    unfold A
    rw [Set.ofPred_exists]
    exact (isOpen_iUnion (fun i => isOpen_lt continuous_const (hsa i))).measurableSet
  have hb : MeasurableSet B := by
    unfold B
    rw [Set.ofPred_exists]
    apply IsOpen.measurableSet
    apply isOpen_iUnion
    intro i
    apply isOpen_lt _ ((hsa i).comp continuous_fst)
    exact (continuous_const.mul (((hsa i).comp continuous_fst).add
      ((hsa i).comp continuous_snd))).add continuous_const
  apply slices (iid n μ) ha hb
  · intro x hx
    obtain ⟨i,hi⟩ := hx
    have hg := ghost_good μ (f i) (hcont i).measurable (hf i) hH hη n
    refine hg.trans (measureReal_mono ?_)
    intro y hy
    refine ⟨i, lt_of_not_ge (fun hh => ?_)⟩
    have hl : 1 ≤ 1+log (n:ℝ) := le_add_of_nonneg_right (log_nonneg (by exact_mod_cast hn))
    have hm : 0 ≤ (n:ℝ)*(∫ y, f i y ∂μ) :=
      mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun y => (hf i y).1))
    have hcomp := compare_samples hC hH hη hη' hl hm hh hy
    rw [show 8*η = ε by unfold η; ring, ← mul_assoc (1+ε)] at hcomp
    exact (not_lt_of_ge hcomp) hi
  · apply orbit_bound μ hb
    intro q
    apply (hpair (slotGet q) η hη (by linarith)).weaken le_rfl
    intro ω hω hbad
    obtain ⟨i, hi⟩ := hbad
    rw [score_pool, score_pick] at hi
    exact (not_lt_of_ge (hω i)) hi

#print axioms iid_bound
end
end Lorentz.Pair
