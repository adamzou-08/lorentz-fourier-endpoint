import PairFourier
import RearrStage
/-! Numerical estimates giving an explicit, stage-independent constant for (18). -/
namespace Lorentz.Pair
noncomputable section
open Real Rearr

variable {d : ℕ} {α B U n R J c M K a : ℝ}

theorem exp_cover_cost (hK : 0 < K)
    (h : 16 + d * log K ≤ n*a^2/32) :
    K ^ d * (4*exp (-n*a^2/32)) ≤ 1/4 := by
  have h' : 16 * K^d ≤ exp (n*a^2/32) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity), log_pow]
    exact (add_le_add_left (log_le_self (by norm_num)) _).trans h
  rw [neg_mul, neg_div, exp_neg, ← mul_assoc, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h']

theorem accuracy_grid_log (hU : 1 ≤ U) (hn : U ≤ n)
    (hK : 0 < K) (hc : 1 ≤ c) (hJ : 1 ≤ J) (hR : 1 ≤ R)
    (hr : log R ≤ 2 * J) (hl : log n ≤ M * J) :
    log (K*R/(c * (J / sqrt U)) + 1) ≤ (K + 1 + 2 + M) * J := by
  have hu := zero_lt_one.trans_le hU
  have hn1 := hU.trans hn
  have hnp := zero_lt_one.trans_le hn1
  have hrp := zero_lt_one.trans_le hR
  have hjp := zero_lt_one.trans_le hJ
  have hcp := zero_lt_one.trans_le hc
  have ha : (c * (J / sqrt U))⁻¹ ≤ n := by
    rw [← mul_div_assoc, inv_div]
    calc
      _ ≤ sqrt U := div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hc hJ)
      _ ≤ U := (Real.sqrt_le_left hu.le).mpr (by nlinarith only [hU])
      _ ≤ n := hn
  have h : K*R/(c * (J / sqrt U)) + 1 ≤ (K + 1)*R*n := by
    rw [div_eq_mul_inv]
    have hrn := one_le_mul_of_one_le_of_one_le hR hn1
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ K*R)) hrn).trans_eq
      (by ring)
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_mul (by positivity) hnp.ne', log_mul (by positivity) hrp.ne']
  have h1 : log (K+1) ≤ (K+1)*J :=
    (log_le_self (by positivity)).trans (le_mul_of_one_le_right (by positivity) hJ)
  linarith only [h1, hr, hl]

theorem accuracy_budget (hU : 1 ≤ U) (hn : U ≤ n) (hJ : 1 ≤ J) :
    c^2 * J /32 ≤ n*(c * (J / sqrt U))^2/32 := by
  have hu := zero_lt_one.trans_le hU
  rw [mul_pow, div_pow, Real.sq_sqrt hu.le, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ hu).mpr ?_) (by norm_num)
  calc
    _ ≤ c ^ 2 * J ^ 2 * n := by
      have hs : J ≤ J^2 := by nlinarith only [hJ]
      have hj := zero_lt_one.trans_le hJ
      gcongr
    _ = _ := by ring

theorem accuracy_cost (hU : 1 ≤ U) (hn : U ≤ n)
    (hK : 0 < K) (hc : 1 ≤ c) (hJ : 1 ≤ J) (hR : 1 ≤ R)
    (hr : log R ≤ 2 * J) (hl : log n ≤ M * J)
    (hbudget : c = 32 * (16 + d * (K + 1 + 2 + M))) :
    (K*R/(c * (J / sqrt U)) + 1)^d *
      (4*exp (-n*(c * (J / sqrt U))^2/32)) ≤ 1/4 := by
  have hu := zero_lt_one.trans_le hU
  have hj := zero_lt_one.trans_le hJ
  have hp := zero_lt_one.trans_le hc
  have hrp := zero_lt_one.trans_le hR
  refine exp_cover_cost (by positivity) (le_trans ?_ (accuracy_budget hU hn hJ))
  have h1 := accuracy_grid_log hU hn hK hc hJ hR hr hl
  have h2 : c ≤ c^2 := by nlinarith only [hc]
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
  have h4 := mul_le_mul_of_nonneg_right h2 hj.le
  have h5 := congrArg (· * J) hbudget
  linarith only [hJ, h3, h4, h5]

#print axioms accuracy_cost
end
end Lorentz.Pair
