import PairDecay

/-! Classical global Fourier decay as a consequence of the dyadic bound. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Rearr

theorem FourierDecay.classical {d : ℕ} {α : ℝ} {μ : ProbabilityMeasure (Space d)}
    (h : FourierDecay μ α) (ha : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space d, ‖freq (μ : Measure (Space d)) (-x)‖ ≤
      C * (1 + ‖x‖)^(-(α/2)) := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨(C+1) * (4:ℝ)^(α/2), by positivity, fun x => ?_⟩
  have h' : ∃ j : ℕ, 1 + ‖x‖ ≤ 4*(2:ℝ)^j ∧
      ‖freq (μ : Measure (Space d)) (-x)‖ ≤ (C+1)*(((2:ℝ)^j)^(α/2))⁻¹ := by
    by_cases h2 : ‖x‖ < 2
    · refine ⟨0, by norm_num; linarith only [h2], ?_⟩
      simp only [pow_zero, Real.one_rpow, inv_one, mul_one]
      exact (freq_norm_le _ _).trans (le_add_of_nonneg_left hC.le)
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (one_le_two.trans (not_lt.mp h2))
      (show (1:ℝ) < 2 by norm_num)
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun he => by
      rw [he] at hj'
      exact h2 (by simpa using hj')
    refine ⟨j, ?_, ?_⟩
    · rw [pow_succ] at hj'
      linarith only [hj', one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
    have hh := hb j hj1 x hj
    rw [rpow_neg (by norm_num), show α * (j:ℝ) / 2 = j * (α / 2) by ring,
      rpow_natCast_mul (by norm_num)] at hh
    have hw : 1 ≤ expWeight (d*j) := one_le_exp (sqrt_nonneg _)
    have hw' := zero_lt_one.trans_le hw
    have hj' : 1 ≤ ((j:ℝ)+1)^3 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    refine hh.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      ?_ (by positivity) (by positivity))
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hj')).trans
      (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hw))
  obtain ⟨j,hx,hj⟩ := h'
  refine hj.trans ?_
  rw [rpow_neg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
    div_le_iff₀ (by positivity), ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hx (by positivity)

#print axioms FourierDecay.classical
end
end Lorentz.Pair
