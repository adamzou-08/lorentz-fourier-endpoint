import RearrUniform

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [SeminormedAddCommGroup F]
variable {μ : Measure X} {f : X → F} {B p s : ℝ} {W : ℕ → ℝ}

/-- Weighted pointwise Young inequality for the polynomial endpoint. -/
theorem young_polynomial {x w : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hw : 0 < w) (hs : 2/3 < s) :
    x^s ≤ (w*x)^2 + w^(-(3/2*s)) := by
  by_cases h : x ≤ w ^ (-(3/2 : ℝ))
  · apply le_add_of_nonneg_of_le (sq_nonneg _)
    rw [← neg_mul, Real.rpow_mul hw.le]
    exact Real.rpow_le_rpow hx h (by linarith)
  have hx' : 0 < x := lt_trans (by positivity) (lt_of_not_ge h)
  have hw' : 1 ≤ w^2 * x^(4/3 : ℝ) := by
    have h' := Real.rpow_le_rpow (show 0 ≤ w^(-(3/2 : ℝ)) by positivity)
      (le_of_not_ge h) (show (0:ℝ) ≤ 4/3 by norm_num)
    rw [← Real.rpow_mul hw.le, show (-(3/2:ℝ))*(4/3) = -2 by norm_num, Real.rpow_neg hw.le,
      Real.rpow_two] at h'
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < w^2)).mp h'
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_ge hx' hx1 hs.le).trans ?_
  calc
    _ ≤ (w^2*x^(4/3:ℝ))*x^(2/3:ℝ) := le_mul_of_one_le_left (by positivity) hw'
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hx', show (4/3:ℝ)+2/3=2 by norm_num, Real.rpow_two, mul_pow]

theorem lorentzMass_uniform_polynomial (μ : Measure X) (F : Type*) [SeminormedAddCommGroup F]
    (hp : 0 < p) (hs : 2/3 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → F) (B : ℝ), 0 ≤ B → (∀ᵐ x ∂μ, ‖f x‖ ≤ B) →
      weightedBound μ f (fun k => 1+(k:ℝ)) p B →
      lorentzMass μ f p s ≤ ENNReal.ofReal (C * B ^ s) := by
  let W : ℕ → ℝ := fun k => 1 + (k : ℝ)
  let Z : ℕ → ℝ := fun k => W k ^ (-(3/2*s))
  have hw (k : ℕ) : 0 < W k := by unfold W; positivity
  have hz (k : ℕ) : 0 ≤ Z k := Real.rpow_nonneg (hw _).le _
  have hzsum : Summable Z := polynomial_summable _ (by linarith)
  have hn : 0 ≤ ∑' k, Z k := tsum_nonneg hz
  have hs0 : 0 < s := by linarith
  refine ⟨1 / (s/p) + ((2:ℝ)^(s/p) / (s/p)) * (1 + ∑' k, Z k), by positivity, ?_⟩
  intro f B hB hf hbound
  change weightedBound μ f W p B at hbound
  let x : ℕ → ℝ := fun k => sample μ f p k / B
  have hx (k : ℕ) : 0 ≤ x k := div_nonneg (sample_nonneg _ _ _ _) hB
  have hu (k : ℕ) : sample μ f p k ≤ B := by
    refine le_trans ?_ (sample_mul_weight_le hB hw hbound k)
    exact le_mul_of_one_le_left (sample_nonneg _ _ _ _) (by unfold W; simp)
  have hx1 (k : ℕ) : x k ≤ 1 := by
    unfold x
    rcases hB.eq_or_lt with e|h
    · simp [← e]
    exact (div_le_one h).mpr (hu k)
  have hterm (k : ℕ) : sample μ f p k = B * x k := by
    unfold x
    rcases hB.eq_or_lt with e|h
    · have hz' := (hu k).trans e.ge
      rw [← e, zero_mul]
      exact hz'.antisymm (sample_nonneg _ _ _ _)
    exact (mul_div_cancel₀ _ h.ne').symm
  have hx2 (n : ℕ) : ∑ k ∈ Finset.range n, (W k * x k)^2 ≤ 1 := by
    rcases hB.eq_or_lt with e|h
    · simp [x, ← e]
    refine (mul_le_mul_iff_of_pos_left (by positivity : 0 < B^2)).mp ?_
    rw [Finset.mul_sum, mul_one]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hbound n)
    rw [← mul_pow, mul_left_comm B, ← hterm k]
    unfold sample
    rw [mul_assoc]
  have hxs (n : ℕ) : ∑ k ∈ Finset.range n, x k ^ s ≤ 1 + ∑' k, Z k := by
    refine le_trans (Finset.sum_le_sum (fun k _ => young_polynomial (hx k) (hx1 k) (hw k) hs)) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (hx2 n) (hzsum.sum_le_tsum _ (fun k _ => hz k))
  have hsum := summable_of_sum_range_le (f := fun k => x k ^ s)
    (fun k => Real.rpow_nonneg (hx k) _) hxs
  have htail : (∑' k, ENNReal.ofReal (sample μ f p k ^ s)) ≤
      ENNReal.ofReal (B^s * (1 + ∑' k, Z k)) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hsum.tsum_le_of_sum_range_le hxs) (Real.rpow_nonneg hB s)))
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun k => Real.rpow_nonneg (hx k) _) hsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k => ?_
    rw [hterm k, Real.mul_rpow hB (hx k), ENNReal.ofReal_mul (by positivity)]
  refine (lorentzMass_le_samples hB hf hp hs0).trans
    ((add_le_add le_rfl (mul_le_mul' le_rfl htail)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Lorentz.Rearr
