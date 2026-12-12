import GreedLNet
import PairSelect

/-! Direct application of the greedy approximation to the paired random sample.
The exceptional set is independent of the functional. -/

noncomputable section
namespace Lorentz.Net
open Lorentz.Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {C η H : ℝ} {n : ℕ}

/-- Equation (12) as an estimate on unnormalized sums over the dictionary. -/
theorem paired_split (hs : Smooth E C) (hc : 0 ≤ C) (hn : 0 < n)
    (v : Slot n → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hp : 0 < η) (he : η ≤ 1) :
    Usually n (1/16) (fun ω => ∀ ℓ : E →L[ℂ] ℂ, ‖ℓ‖ ≤ 1 →
      pick ω (fun i => ‖ℓ (v i)‖^2) ≤ (1+η)/2 * pool (fun i => ‖ℓ (v i)‖^2) +
        splitConst (192 * (C+1)) * (1+Real.log n)^2 / η^3) := by
  have h := split_bound hn (show 0 ≤ 192 * (C+1) by positivity) hp he (evalSet v)
    (eval_bound hv) (paired_net hs hc hn v hv)
  exact h.weaken le_rfl (fun _ hw ℓ hℓ => hw _ ⟨ℓ,hℓ,rfl⟩)

theorem picked_scale (ω : Flip n) (hH : 0 < H) (v : Slot n → E) (ℓ : E →L[ℂ] ℂ) :
    H ^ 2 * pick ω (fun i => ‖ℓ ((H:ℂ)⁻¹ • v i)‖^2) =
      pick ω (fun i => ‖ℓ (v i)‖^2) := by
  simp only [pick, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le,
    mul_pow, inv_pow, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hH.ne'), one_mul]

theorem pooled_scale (hH : 0 < H) (v : Slot n → E) (ℓ : E →L[ℂ] ℂ) :
    H ^ 2 * pool (fun i => ‖ℓ ((H:ℂ)⁻¹ • v i)‖^2) =
      pool (fun i => ‖ℓ (v i)‖^2) := by
  simp only [pool, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le,
    mul_pow, inv_pow, ← Finset.mul_sum]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hH.ne'), one_mul]

/-- Both the normalization of the dictionary by H and that of sample means by n
are made explicit. Only the additive term pays H squared. -/
theorem paired_means (hs : Smooth E C) (hc : 0 ≤ C) (hn : 0 < n)
    (v : Slot n → E) (hH : 0 < H) (hv : ∀ i, ‖v i‖ ≤ H) (hp : 0 < η) (he : η ≤ 1) :
    Usually n (1/16) (fun ω => ∀ ℓ : E →L[ℂ] ℂ, ‖ℓ‖ ≤ 1 →
      pick ω (fun i => ‖ℓ (v i)‖^2) / n ≤
        (1+η) * (pool (fun i => ‖ℓ (v i)‖^2) / (2 * n)) +
        splitConst (192 * (C+1)) * H ^ 2 * (1+Real.log n)^2 / (η^3 * n)) := by
  let w : Slot n → E := fun i => (H:ℂ)⁻¹ • v i
  have hw (i : Slot n) : ‖w i‖ ≤ 1 := by
    rw [show w i = (H:ℂ)⁻¹ • v i from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hH.le, inv_mul_le_iff₀ hH, mul_one]
    exact hv i
  apply (paired_split hs hc hn w hw hp he).weaken le_rfl
  intro ω hω ℓ hℓ
  have h := mul_le_mul_of_nonneg_left (hω ℓ hℓ) (sq_nonneg H)
  unfold w at h
  rw [picked_scale ω hH v ℓ, mul_add, mul_left_comm (H^2) ((1+η)/2), pooled_scale hH v ℓ] at h
  refine (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ n)).trans_eq ?_
  ring

#print axioms paired_split
#print axioms paired_means
end Lorentz.Net
