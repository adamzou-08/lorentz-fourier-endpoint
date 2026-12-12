import PairNet
open Finset Real
namespace Lorentz.Pair
noncomputable section

variable {n K : ℕ} {τ C : ℝ}

theorem gap_budget (hn : 0 < n) (hc : 0 ≤ C) (hp : 0 < τ) (ht : τ ≤ 1) (j : ℕ) :
    gap τ j * HitBudget C n τ (mesh τ (j+1)) ≤
      6 * (2*C+64) * (1+log n) / τ^2 := by
  have hu := mesh_pos hp (j+1)
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have hb : 0 ≤ HitBudget C n τ (mesh τ (j+1)) := by
    unfold HitBudget
    positivity
  refine (mul_le_mul_of_nonneg_right (gap_bounds hp ht j).2 hb).trans (le_of_eq ?_)
  unfold HitBudget
  field_simp
  ring

theorem sum_budget (hn : 0 < n) (hc : 0 ≤ C) (hp : 0 < τ) (ht : τ ≤ 1)
    (hk : (K:ℝ) ≤ 4*(1+log n)/τ) (hK : (n:ℝ) ≤ (1+τ)^K) :
    (n:ℝ)*(mesh τ K)^2 +
      (∑ j ∈ range K, gap τ j * HitBudget C n τ (mesh τ (j+1))) ≤
        (1+24*(2*C+64)) * (1+log n)^2 / τ^3 := by
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have h0 : (n:ℝ)*(mesh τ K)^2 ≤ 1 := by
    have h1 : (n:ℝ)*mesh τ K ≤ 1 := by
      rw [mesh, ← mul_div_assoc, mul_one, div_le_one (by positivity)]
      exact hK
    rw [sq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h1 (mesh_pos hp _).le).trans (by
      rw [one_mul]
      exact mesh_le hp _)
  have h2 := sum_le_sum (s := range K) (fun j _ => gap_budget hn hc hp ht j)
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : 1 ≤ (1+log n)^2 / τ^3 :=
    (one_le_div (by positivity : 0 < τ^3)).mpr
      ((pow_le_one₀ hp.le ht).trans (one_le_pow₀ (by linarith)))
  refine (add_le_add (h0.trans h3) (h2.trans
    (mul_le_mul_of_nonneg_right hk (by positivity)))).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem pick_top (ω : Flip n) (hp : 0 < τ) (K : ℕ) (z : Vector n)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    pick ω (fun i => ‖z i‖^2) ≤ (n:ℝ)*(mesh τ K)^2 +
      ∑ j ∈ range K, gap τ j * pick ω (fun i => mark (mesh τ (j+1)) (z i)) := by
  unfold pick
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
    layer_top hp K (z (i,ω i)) (hz _))
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm] at hs
  simp only [← mul_sum] at hs
  exact hs

theorem pool_bottom (hp : 0 < τ) (ht : τ < 1/2) (K : ℕ) (z : Vector n) :
    ∑ j ∈ range K, gap τ j * pool (fun i => mark ((1-2*τ)*mesh τ (j+1)) (z i)) ≤
      factor τ ^ 2 * pool (fun i => ‖z i‖^2) := by
  unfold pool
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [sum_comm]
  exact sum_le_sum (fun b _ => layer_bottom hp ht K (z (i,b)))

theorem combine (hn : 0 < n) (hc : 0 ≤ C) (hp : 0 < τ) (ht : τ < 1/2)
    (hk : (K:ℝ) ≤ 4*(1+log n)/τ) (hK : (n:ℝ) ≤ (1+τ)^K)
    (ω : Flip n) (z : Vector n) (hz : ∀ i, ‖z i‖ ≤ 1)
    (h : ∀ j ∈ range K, pick ω (fun i => mark (mesh τ (j+1)) (z i)) ≤ (1+τ)/2 *
      pool (fun i => mark ((1-2*τ)*mesh τ (j+1)) (z i)) + HitBudget C n τ (mesh τ (j+1))) :
    pick ω (fun i => ‖z i‖^2) ≤ (1+τ)/2 * factor τ ^ 2 * pool (fun i => ‖z i‖^2) +
      (1+24*(2*C+64)) * (1+log n)^2 / τ^3 := by
  have ht1 : τ ≤ 1 := by linarith
  have hs := sum_le_sum (s := range K) fun j hj =>
    mul_le_mul_of_nonneg_left (h j hj) (gap_bounds hp ht1 j).1
  simp only [mul_add, sum_add_distrib, mul_left_comm (gap τ _) ((1+τ)/2), ← mul_sum] at hs
  have hlow := mul_le_mul_of_nonneg_left (pool_bottom hp ht K z)
    (show (0:ℝ) ≤ (1+τ)/2 by positivity)
  linarith only [hs, hlow, sum_budget hn hc hp ht1 hk hK, pick_top ω hp K z hz]

end
end Lorentz.Pair
