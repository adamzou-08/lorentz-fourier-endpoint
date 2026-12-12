import RearrVolume
import RearrPolynomial

open MeasureTheory Lorentz.Norm
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
variable {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} {B p : ℝ}

def linWeight (k : ℕ) : ℝ := 1 + (k:ℝ)

lemma linWeight_ge_one (k : ℕ) : 1 ≤ linWeight k :=
  le_add_of_nonneg_right (by positivity)

lemma linWeight_pos (k : ℕ) : 0 < linWeight k := zero_lt_one.trans_le (linWeight_ge_one k)

lemma linWeight_mono : Monotone linWeight :=
  fun _ _ h => add_le_add le_rfl (Nat.cast_le.mpr h)

lemma linWeight_add_le (m n : ℕ) : linWeight (m+n) ≤ linWeight m * linWeight n := by
  unfold linWeight
  rw [Nat.cast_add]
  linarith only [show 0 ≤ (m:ℝ)*n by positivity]

lemma linWeight_le_exp (k : ℕ) : linWeight k ≤ 3 * expWeight k := by
  have he := Real.pow_div_factorial_le_exp (Real.sqrt k) (Real.sqrt_nonneg _) 2
  rw [Real.sq_sqrt (by positivity)] at he
  norm_num [Nat.factorial] at he
  unfold linWeight expWeight
  linarith only [he, Real.one_le_exp (Real.sqrt_nonneg (k:ℝ))]

theorem lin_weight_summable (hp : 2 < p) :
    Summable (fun k => scaleCoeff linWeight p k * leftCoeff k) := by
  refine Summable.of_nonneg_of_le (fun k => by unfold scaleCoeff leftCoeff; positivity)
    (fun k => ?_) ((exp_sqrt_weight_summable hp).mul_left 9)
  have hw := pow_le_pow_left₀ (linWeight_pos k).le (linWeight_le_exp k) 2
  unfold scaleCoeff leftCoeff
  rw [mul_pow, mul_pow (Real.exp _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (sq_nonneg (((2:ℝ)^k)^(1/p)))) (by positivity)).trans_eq ?_
  unfold expWeight
  ring

theorem Xsq_atom_lin {m : ℕ} (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (hp : 2 < p) (hm : μ.real Set.univ ≤ 2^(m+1)) :
    Xsq μ (ENNReal.ofReal (2*p)) leftCoeff (rightCoeff (ENNReal.ofReal (2*p)))
      (scaleCoeff linWeight p) f ≤ atomConstant linWeight p * scaleCoeff linWeight p m :=
  Xsq_atom_bound hfm hf hp hm (fun k => (linWeight_pos k).le) linWeight_mono
    linWeight_add_le (lin_weight_summable hp)

theorem weightedBound_lin_of_Xsq (hf : MemLp f 2 μ) (hp : 2 < p)
    (hX : 2 * Xsq μ (ENNReal.ofReal (2*p)) leftCoeff (rightCoeff (ENNReal.ofReal (2*p)))
        (scaleCoeff linWeight p) f ≤ B^2) :
    weightedBound μ f linWeight p B :=
  weightedBound_of_Xsq hf (ENNReal.one_le_ofReal.mpr (by linarith))
    ENNReal.ofReal_ne_top (lin_weight_summable hp) hX

end Lorentz.Rearr
