import PairCombine

/-! Simultaneous uniform empirical control, equation (12) of the
Lorentz endpoint draft. The quantities are sums, to avoid division by n.
The exceptional set has cardinality at most 2^n / 16. -/
namespace Lorentz.Pair
noncomputable section
open Real Finset

theorem split_bound {n : ℕ} {C η : ℝ} (hn : 0 < n) (hC : 0 ≤ C) (hp : 0 < η) (he : η ≤ 1)
    (Z : Set (Vector n)) (hZ : ∀ z ∈ Z, ∀ i, ‖z i‖ ≤ 1) (hnet : Net Z C) :
    Usually n (1/16) (fun ω => ∀ z ∈ Z,
      pick ω (fun i => ‖z i‖^2) ≤ (1+η)/2 * pool (fun i => ‖z i‖^2) +
        splitConst C * (1+log n)^2 / η^3) := by
  let τ := η/64
  have ht : 0 < τ := by unfold τ; positivity
  have ht2 : τ < 1/2 := by unfold τ; linarith
  have ht1 : τ ≤ 1 := by linarith
  obtain ⟨K,hk0,hk,hK⟩ := levels_exists hn ht ht1
  have hall := Usually.union (range K) fun j _ =>
    single_level hn hC ht ht1 (mesh_pos ht (j+1)) (mesh_le ht (j+1)) hk0 hk Z hnet
  have hd : ((range K).card:ℝ)*(1/(16*K)) ≤ 1/16 := by
    rw [card_range]
    exact le_of_eq (by field_simp)
  apply hall.weaken hd
  intro ω hω z hz
  apply (combine hn hC ht ht2 hk hK ω z (hZ z hz) (fun j hj => hω j hj z hz)).trans
  apply add_le_add
  · have hpool : 0 ≤ pool (fun i => ‖z i‖^2) :=
      sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
    apply mul_le_mul_of_nonneg_right _ hpool
    unfold factor τ
    linarith only [ratio_bound hp he]
  · unfold splitConst τ
    apply le_of_eq
    field_simp

#print axioms split_bound
end
end Lorentz.Pair
