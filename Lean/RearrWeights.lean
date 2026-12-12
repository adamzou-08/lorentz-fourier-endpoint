import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Lorentz.Rearr

theorem exp_sqrt_summable (s : ℝ) (hs : 0 < s) :
    Summable (fun k : ℕ => (Real.exp (Real.sqrt k)) ^ (-s)) := by
  apply (summable_nat_add_iff 1).mp
  have hs2 : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ)^2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun n => by positivity)
    (fun n => ?_) (hs2.mul_left (24/s^4))
  set x : ℝ := ((n + 1 : ℕ) : ℝ)
  have hx : 0 < x := by unfold x; positivity
  change Real.exp (Real.sqrt x) ^ (-s) ≤ 24 / s^4 * (1 / x^2)
  rw [← Real.exp_mul, mul_neg, Real.exp_neg]
  have hb := Real.pow_div_factorial_le_exp (Real.sqrt x * s) (show 0 ≤ Real.sqrt x * s by positivity) 4
  have hb' : x ^ 2 * s^4 / 24 ≤ Real.exp (Real.sqrt x * s) := by
    convert hb using 1
    norm_num [Nat.factorial, mul_pow, show (Real.sqrt x)^4 = x^2 by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hx.le]]
  rw [← one_div]
  refine (one_div_le_one_div_of_le (by positivity) hb').trans_eq ?_
  field_simp

theorem polynomial_summable (s : ℝ) (hs : 1 < s) :
    Summable (fun k : ℕ => (1 + (k : ℝ)) ^ (-s)) := by
  have hb := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)
  refine hb.congr (fun n => ?_)
  simp only [Nat.cast_add, Nat.cast_one]
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + (n : ℝ)), add_comm]

end Lorentz.Rearr
