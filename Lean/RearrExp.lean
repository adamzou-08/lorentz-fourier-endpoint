import RearrX
import RearrUniform

open MeasureTheory Lorentz.Norm
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr

theorem exp_sqrt_weight_summable {p : ℝ} (hp : 2 < p) :
    Summable (fun k => scaleCoeff (fun j => Real.exp (Real.sqrt j)) p k * leftCoeff k) := by
  have hp0 : 0 < p := by linarith
  let u := (1 - 2/p) * Real.log 2 / 2
  have hu : 0 < u := by
    have hc : 0 < 1 - 2/p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
    exact div_pos (mul_pos hc (Real.log_pos (by norm_num))) (by norm_num)
  have hg := (summable_geometric_of_lt_one (Real.exp_pos (-u)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).mul_left (Real.exp (1/u))
  refine Summable.of_nonneg_of_le (fun k => by unfold scaleCoeff leftCoeff; positivity)
    (fun k => ?_) hg
  have hs : 2 * Real.sqrt k ≤ u * (k:ℝ) + 1/u := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hu]
    have hsq := sq_nonneg (u * Real.sqrt k - 1)
    rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  unfold leftCoeff scaleCoeff
  have h2 : (0:ℝ) < 2^k := by positivity
  rw [Real.rpow_def_of_pos h2, Real.log_pow,
    show ((2:ℝ)^k)⁻¹ = Real.exp (-((k:ℝ) * Real.log 2)) by
      rw [← Real.log_pow, Real.exp_neg, Real.exp_log h2],
    ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul,
    ← Real.exp_add, Real.exp_le_exp]
  push_cast
  unfold u at hs ⊢
  simp only [div_eq_mul_inv] at hs ⊢
  linarith only [hs]

theorem weightedBound_exp_of_Xsq {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} {B p : ℝ}
    (hf : MemLp f 2 μ) (hp : 2 < p)
    (hX : 2 * Xsq μ (ENNReal.ofReal (2*p)) leftCoeff (rightCoeff (ENNReal.ofReal (2*p)))
        (scaleCoeff (fun k => Real.exp (Real.sqrt k)) p) f ≤ B^2) :
    weightedBound μ f (fun k => Real.exp (Real.sqrt k)) p B :=
  weightedBound_of_Xsq hf (ENNReal.one_le_ofReal.mpr (by linarith))
    ENNReal.ofReal_ne_top (exp_sqrt_weight_summable hp) hX

end Lorentz.Rearr
