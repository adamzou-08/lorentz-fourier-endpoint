import RearrDecayRatio

noncomputable section
namespace Lorentz.Rearr
open Lorentz.Pair Lorentz.Geom
variable {d m : ℕ} {α : ℝ}

def decayScaled (d : ℕ) (α : ℝ) (m j : ℕ) : ℝ :=
  ((2:ℝ)^j)^m * stageA d α j

theorem decay_scaled_step (ha : 0 < α) (hm : 2 * decayRatio d α < 2^m) (j : ℕ) :
    2 * decayScaled d α m j ≤ decayScaled d α m (j+1) := by
  have h := mul_le_mul_of_nonneg_right hm.le (stageA_pos ha d (j+1)).le
  have h' := (mul_le_mul_of_nonneg_left (decay_stage_prev d α j)
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [← mul_assoc] at h'
  unfold decayScaled
  rw [pow_succ, mul_pow, mul_assoc, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (h'.trans h) (by positivity)

theorem decay_scaled_sum (ha : 0 < α) (hm : 2 * decayRatio d α < 2^m) (i : ℕ) :
    (∑ j ∈ Finset.range i, decayScaled d α m j) ≤ decayScaled d α m i := by
  induction i with
  | zero => simpa [decayScaled] using (stageA_pos ha d 0).le
  | succ i ih =>
    rw [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans ((two_mul _).symm.le.trans (decay_scaled_step ha hm i))

theorem decay_scaled_initial (ha : 0 < α) (hm : 2 * decayRatio d α < 2^m) (i : ℕ) :
    stageA d α 0 ≤ decayScaled d α m i := by
  induction i with
  | zero => simp [decayScaled]
  | succ i ih =>
    have hj := stageA_pos ha d i
    have h0 : 0 ≤ decayScaled d α m i := by unfold decayScaled; positivity
    exact ih.trans ((le_mul_of_one_le_left h0 one_le_two).trans (decay_scaled_step ha hm i))

theorem decay_lower_exists (d : ℕ) {α : ℝ} (ha : 0 < α) :
    ∃ (l : ℕ) (K : ℝ), 0 < K ∧ ∀ j : ℕ, ((2:ℝ)^(j+1)) ^ l * stageA d α j ≥ 1 / K := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2 * decayRatio d α) (show (1:ℝ)<2 by norm_num)
  have h0 := stageA_pos ha d 0
  refine ⟨m,(stageA d α 0)⁻¹, by positivity, fun j => ?_⟩
  rw [one_div, inv_inv]
  refine (decay_scaled_initial ha hm j).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ j)) _) (stageA_pos ha d j).le

theorem decay_head_term (d : ℕ) (ha : 0 < α) (m i j : ℕ)
    (t : ℝ) (ht : (2:ℝ)^i ≤ t) :
    ((2:ℝ)^i)^m * (stageA d α j * ((1 + radius (j+1) * t)^m)⁻¹) ≤
      (2:ℝ)^m * decayScaled d α m j := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hr := radius_pos (j+1)
  have h : (2:ℝ)^i ≤ 2^(j+1) * (1 + radius (j+1) * t) := by
    rw [radius, one_div, inv_pow, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
    exact ht.trans (le_add_of_nonneg_left (by positivity))
  have h' := pow_le_pow_left₀ (by positivity) h m
  rw [mul_pow] at h'
  have h'' : ((2:ℝ)^i)^m * ((1 + radius (j+1)*t)^m)⁻¹ ≤ (2^(j+1))^m := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact h'
  unfold decayScaled
  rw [mul_left_comm, ← mul_assoc ((2:ℝ)^m)]
  rw [pow_succ', mul_pow] at h''
  exact (mul_le_mul_of_nonneg_left h'' (stageA_pos ha d j).le).trans_eq (mul_comm _ _)

theorem decay_head (ha : 0 < α) (hm : 2 * decayRatio d α < 2^m)
    (i : ℕ) (t : ℝ) (ht : (2:ℝ)^i ≤ t) :
    ∑ j ∈ Finset.range i, stageA d α j * ((1 + radius (j+1)*t)^m)⁻¹ ≤
      (2:ℝ)^m * stageA d α i := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < ((2:ℝ)^i)^m)).mp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => decay_head_term d ha m i j t ht)).trans ?_
  rw [← Finset.mul_sum, mul_left_comm (((2:ℝ)^i) ^ m)]
  exact mul_le_mul_of_nonneg_left (decay_scaled_sum ha hm i) (by positivity)

theorem decay_initial (ha : 0 < α) (hm : 2 * decayRatio d α < 2^m)
    (i : ℕ) (t : ℝ) (ht : (2:ℝ)^i ≤ t) :
    ((1+t)^m)⁻¹ ≤ (stageA d α 0)⁻¹ * stageA d α i := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hi := stageA_pos ha d 0
  rw [← div_eq_inv_mul, le_div_iff₀ hi, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  refine (decay_scaled_initial ha hm i).trans ?_
  unfold decayScaled
  rw [mul_comm (stageA d α i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (ht.trans (le_add_of_nonneg_left zero_le_one)) m) (stageA_pos ha d i).le

theorem decay_tail (d : ℕ) (ha : 0 < α) (m i n : ℕ)
    (t : ℝ) (ht : (2:ℝ)^i ≤ t) :
    ∑ j ∈ Finset.range n, stageA d α (i+j) * ((1 + radius (i+j+1)*t)^m)⁻¹ ≤
      (1 - (decayBase α)⁻¹)⁻¹ * stageA d α i := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hq := inv_lt_one_of_one_lt₀ (decayBase_gt ha)
  have h0 := (inv_pos.mpr (decayBase_pos α)).le
  have hg := summable_geometric_of_lt_one h0 hq
  have hsum := hg.sum_le_tsum (Finset.range n) (fun _ _ => pow_nonneg h0 _)
  rw [tsum_geometric_of_lt_one h0 hq] at hsum
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (stageA_pos ha d i).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 : 1 ≤ 1 + radius (i+j+1) * t :=
    le_add_of_nonneg_right (mul_nonneg (radius_pos _).le ht0.le)
  exact (mul_le_of_le_one_right (stageA_pos ha d (i+j)).le
    (inv_le_one_of_one_le₀ (one_le_pow₀ h1))).trans (decay_stage_tail d α i j)

/-- Discrete dyadic summation of the smoothed empirical errors and the initial term. -/
theorem decay_sum_exists (d : ℕ) {α : ℝ} (ha : 0 < α) :
    ∃ (m : ℕ) (K : ℝ), 0 < K ∧ ∀ (i n : ℕ) (t : ℝ), (2:ℝ)^i ≤ t →
      ((1+t)^m)⁻¹ + ∑ j ∈ Finset.range n, stageA d α j * ((1 + radius (j+1) * t)^m)⁻¹ ≤
        K * stageA d α i := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2 * decayRatio d α) (show (1:ℝ)<2 by norm_num)
  have h0 := stageA_pos ha d 0
  have hq := sub_pos.mpr (inv_lt_one_of_one_lt₀ (decayBase_gt ha))
  refine ⟨m, (stageA d α 0)⁻¹ + (2^m + (1 - (decayBase α)⁻¹)⁻¹), by positivity, ?_⟩
  intro i n t ht
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [add_mul, add_mul]
  refine add_le_add (decay_initial ha hm i t ht) ?_
  let f (j : ℕ) := stageA d α j * ((1 + radius (j+1) * t)^m)⁻¹
  refine le_trans (b := ∑ j ∈ Finset.range (i+n), f j) ?_ ?_
  · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left _ _))
      (fun j _ _ => ?_)
    have hj := stageA_pos ha d j
    have hr := radius_pos (j+1)
    positivity
  rw [Finset.sum_range_add]
  exact add_le_add (decay_head ha hm i t ht) (decay_tail d ha m i n t ht)

end Lorentz.Rearr
