import RearrBasic
import Mathlib.Tactic.FunProp
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {u : ℕ → X → F} {f : X → F}

/-- A strict lower bound for the limiting quantile persists at the same volume. -/
theorem eventually_rearr_ge
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (hb : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, ‖u i x‖ ≤ M)
    {a t : ℝ} (ha : 0 ≤ a) (hlt : a < rearr μ f t) :
    ∀ᶠ i in atTop, a ≤ rearr μ (u i) t := by
  let S (n : ℕ) := {x | ∀ i ≥ n, a < ‖u i x‖}
  have hm : Monotone S := fun _ _ h _ hx i hi => hx i (h.trans hi)
  have hsub : {x | a < ‖f x‖} ⊆ ⋃ n, S n := by
    intro x hx
    exact mem_iUnion.mpr (eventually_atTop.1 ((ht x).norm.eventually (lt_mem_nhds hx)))
  have hmass := (measure_gt_of_lt_rearr ha hlt).trans_le (measure_mono hsub)
  rw [hm.measure_iUnion] at hmass
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hmass
  filter_upwards [eventually_ge_atTop n] with i hi
  obtain ⟨M,hM,hMi⟩ := hb i
  apply le_csInf
  · exact ⟨M, hM, (measure_above_aeBound hMi).le.trans bot_le⟩
  intro b hb'
  by_contra! hba
  exact hn.not_ge ((measure_mono (show S n ⊆ {x | b < ‖u i x‖} from
    fun x hx => hba.trans (hx i hi))).trans hb'.2)

/-- Sequential closure of all simultaneous dyadic square estimates, with no loss. -/
theorem weightedBound_limit {W : ℕ → ℝ} {p B : ℝ} {D : ℕ → ℝ}
    (ht : ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (hb : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂μ, ‖u i x‖ ≤ M)
    (hD : Tendsto D atTop (𝓝 B)) (hw : ∀ i, weightedBound μ (u i) W p (D i)) :
    weightedBound μ f W p B := by
  intro n
  let A (k : ℕ) := W k * ((2:ℝ)^k)^(1/p)
  let S (e : ℝ) := ∑ k ∈ Finset.range n, (A k * max (rearr μ f (2^k) - e) 0)^2
  have hc : Continuous S := by unfold S; fun_prop
  have h0 : S 0 ≤ B^2 := by
    apply le_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    have heach : ∀ᶠ i in atTop, ∀ k ∈ Finset.range n,
        max (rearr μ f (2^k) - e) 0 ≤ rearr μ (u i) (2^k) := by
      rw [eventually_all_finset]
      intro k _
      by_cases h : 0 ≤ rearr μ f (2^k) - e
      · rw [max_eq_left h]
        exact eventually_rearr_ge ht hb h (sub_lt_self _ he)
      · simp only [max_eq_right (le_of_not_ge h)]
        exact Eventually.of_forall fun i => rearr_nonneg _ _ _
    apply ge_of_tendsto (hD.pow 2)
    filter_upwards [heach] with i hi
    refine le_trans (Finset.sum_le_sum ?_) (hw i n)
    intro k hk
    rw [mul_pow _ (max _ _), mul_pow _ (rearr _ _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (hi k hk) 2)
      (sq_nonneg _)
  simpa only [S, A, sub_zero, max_eq_left (rearr_nonneg _ _ _)] using h0
end Lorentz.Rearr
