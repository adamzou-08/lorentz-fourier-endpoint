import PairTail
open Finset Real
namespace Lorentz.Pair
noncomputable section

theorem ratio_bound {η : ℝ} (hp : 0 < η) (he : η ≤ 1) :
    (1+η/64)*((1+η/64)/(1-2*(η/64)))^2 ≤ 1+η := by
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by
    exact pow_pos (by linarith) 2)]
  have h1 := mul_le_mul_of_nonneg_left he hp.le
  have h2 := mul_le_mul_of_nonneg_left he (sq_nonneg η)
  nlinarith [sq_nonneg η, pow_pos hp 3]

theorem levels_exists {n : ℕ} (hn : 0 < n) {τ : ℝ} (hp : 0 < τ) (ht : τ ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ (K:ℝ) ≤ 4*(1+log (n:ℝ))/τ ∧ (n:ℝ) ≤ (1+τ)^K := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by positivity
  have hl := log_nonneg h1
  have ha := log_pos (show 1 < 1+τ by linarith)
  let u := log (n:ℝ) / log (1+τ)
  have hu : 0 ≤ u := by unfold u; positivity
  let K := ⌈u⌉₊ + 1
  have hlo : u ≤ (K:ℝ) := by
    dsimp [K]
    push_cast
    linarith [Nat.le_ceil u]
  have hhi : (K:ℝ) ≤ u+2 := by
    dsimp [K]
    push_cast
    linarith [Nat.ceil_lt_add_one hu]
  refine ⟨K, Nat.succ_pos _, ?_, ?_⟩
  · have hc : u*τ ≤ 2*log (n:ℝ) := by
      have hb := mul_le_mul_of_nonneg_left (log_half hp ht) hu
      rw [show u * log (1+τ) = log n by exact div_mul_cancel₀ _ ha.ne'] at hb
      linarith
    exact (le_div_iff₀ hp).mpr (by
      linarith [mul_le_mul_of_nonneg_right hhi hp.le])
  · have hm := (div_le_iff₀ ha).mp hlo
    rw [← log_pow] at hm
    exact (log_le_log_iff h0 (by positivity)).mp hm

end
end Lorentz.Pair
