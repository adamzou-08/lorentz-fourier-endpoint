import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Lorentz

theorem uniform_of_recursion {u a b : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (sa : Summable a) (sb : Summable b)
    (h : ∀ n, u (n+1) ≤ (1+a n) * u n + b n) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, u n ≤ M := by
  let w (n : ℕ) := a n + b n
  have hw : Summable w := sa.add sb
  have hn (n : ℕ) : 0 ≤ w n := add_nonneg (ha n) (hb n)
  have hz := hu 0
  have haux (n : ℕ) : u n + 1 ≤ (u 0 + 1) * Real.exp (∑ k ∈ Finset.range n, w k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
      have he : 1 + w n ≤ Real.exp (w n) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      have hfirst : u (n+1) + 1 ≤ (u n + 1) * (1 + w n) := by
        unfold w
        nlinarith [h n, ha n, mul_nonneg (hb n) (hu n)]
      exact hfirst.trans (mul_le_mul ih he (by have := hn n; positivity) (by positivity))
  refine ⟨(u 0 + 1) * Real.exp (∑' n, w n), by positivity, fun n => ?_⟩
  refine le_trans (le_add_of_nonneg_right zero_le_one) ((haux n).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (hw.sum_le_tsum _ (fun i _ => hn i))) (by positivity)

def inc (C δ : ℝ) (j : ℕ) : ℝ := C * (1 / ((j:ℝ) + 2) ^ (1+δ))

def err (C : ℝ) (j : ℕ) : ℝ := C * (1 / ((j:ℝ) + 2) ^ (2:ℕ))

theorem uniform_stage {u : ℕ → ℝ} {C δ : ℝ} (hc : 0 ≤ C) (hd : 0 < δ)
    (hu : ∀ n, 0 ≤ u n)
    (h : ∀ n, u (n+1) ≤ (1+inc C δ n) * u n + err C n) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, u n ≤ M := by
  apply uniform_of_recursion hu (fun n => by unfold inc; positivity)
    (fun n => by unfold err; positivity) _ _ h
  · have ht := (summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + δ by linarith))
    unfold inc
    simpa only [Nat.cast_add, Nat.cast_ofNat] using ht.mul_left C
  · have ht := (summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
    unfold err
    simpa only [Nat.cast_add, Nat.cast_ofNat] using ht.mul_left C
end Lorentz
