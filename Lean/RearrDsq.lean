import RearrBasic
import NormCore

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
variable {μ : Measure X} [IsFiniteMeasure μ] {f a b : X → F} {B t p : ℝ}
  {W : ℕ → ℝ} {r : ℝ≥0∞}

theorem lOne_restrict_le (ha : MemLp a r μ) (hr : 1 ≤ r) (hrf : r ≠ ∞)
    (S : Set X) (ht : 0 < t) (hS : t ≤ μ.real S) :
    lpNorm a 1 (μ.restrict S) ≤ μ.real S * (lpNorm a r μ / t^(1/r.toReal)) := by
  have hrr : 1 ≤ r.toReal := by
    simpa using ENNReal.toReal_mono hrf hr
  have hu : 0 ≤ 1 / (1:ℝ≥0∞).toReal - 1 / r.toReal := by
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]
    exact div_le_self (by norm_num) hrr
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr (ha.restrict S).aestronglyMeasurable
  have he' := he.trans (mul_le_mul' (eLpNorm_mono_measure (μ := μ) a Measure.restrict_le_self) le_rfl)
  have hlt := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ha.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg hu
      (measure_ne_top _ _))) he'
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
      ENNReal.toReal_one, div_one, toReal_eLpNorm, toReal_eLpNorm] at hlt
  change _ ≤ _ * μ.real S ^ (1 - 1 / r.toReal) at hlt
  rw [Real.rpow_sub (ht.trans_le hS), Real.rpow_one] at hlt
  refine hlt.trans ?_
  rw [mul_div_assoc', mul_div_assoc', mul_comm (lpNorm a r μ)]
  exact div_le_div_of_nonneg_left (mul_nonneg (ht.trans_le hS).le lpNorm_nonneg)
    (by positivity) (Real.rpow_le_rpow ht.le hS (by positivity))

theorem rearr_le_decomp (hf : MemLp f 2 μ) (ha : MemLp a 2 μ) (hb : MemLp b r μ)
    (heq : f = a+b) (ht : 0 < t) (hr : 1 ≤ r) (hrf : r ≠ ∞) :
    rearr μ f t ≤ lpNorm a 2 μ / t^(1/(2:ℝ)) + lpNorm b r μ / t^(1/r.toReal) := by
  let L := lpNorm a 2 μ / t^(1/(2:ℝ)) + lpNorm b r μ / t^(1/r.toReal)
  have hL : 0 ≤ L := by
    unfold L
    exact add_nonneg (div_nonneg lpNorm_nonneg (by positivity))
      (div_nonneg lpNorm_nonneg (by positivity))
  by_contra! h
  obtain ⟨c,hc,hct⟩ := exists_between (show L < rearr μ f t from h)
  let S := {x | c < ‖f x‖}
  have hS : t ≤ μ.real S := by
    have hv := measure_gt_of_lt_rearr (hL.trans hc.le) hct
    have hv' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hv
    rw [ENNReal.toReal_ofReal ht.le] at hv'
    exact hv'.le
  have hS0 : NullMeasurableSet S μ :=
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  have hh : μ.real S * c ≤ lpNorm f 1 (μ.restrict S) := by
    rw [lpNorm_one_eq_integral_norm (hf.restrict S).aestronglyMeasurable]
    have hh' : (fun _ : X => c) ≤ᵐ[μ.restrict S] (fun x => ‖f x‖) := by
      filter_upwards [ae_restrict_mem₀ hS0] with x hx
      exact le_of_lt hx
    have hh'' := integral_mono_ae (integrable_const c)
      (((hf.restrict S).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).norm) hh'
    rwa [integral_const, smul_eq_mul, measureReal_restrict_apply MeasurableSet.univ,
         univ_inter] at hh''
  have ha' := lOne_restrict_le ha (by norm_num) (by simp) S ht hS
  rw [ENNReal.toReal_ofNat] at ha'
  have hb' := lOne_restrict_le hb hr hrf S ht hS
  rw [heq] at hh
  have hsum := (lpNorm_add_le ((ha.restrict S).mono_exponent
     (by norm_num : (1:ℝ≥0∞) ≤ 2)) le_rfl (g := b)).trans (add_le_add ha' hb')
  rw [← mul_add] at hsum
  exact (mul_lt_mul_of_pos_left hc (ht.trans_le hS)).not_ge (hh.trans hsum)

theorem rearr_sq_le_Dsq (hf : MemLp f 2 μ) (ht : 0 < t) (hr : 1 ≤ r) (hrf : r ≠ ∞) :
    rearr μ f t ^ 2 ≤ 2 * Lorentz.Norm.Dsq μ r t⁻¹ (t^(-(2/r.toReal))) f := by
  rw [← add_zero (2 * _)]
  refine Lorentz.Norm.transfer_one hf (by norm_num) ?_
  intro a b ha hb heq
  rw [add_zero]
  have h := rearr_le_decomp hf ha hb heq ht hr hrf
  have hh := pow_le_pow_left₀ (rearr_nonneg _ _ _) h 2
  have hsq (x y : ℝ) : (x+y)^2 ≤ 2 * (x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  refine (hh.trans (hsq _ _)).trans_eq ?_
  unfold Lorentz.Norm.cost
  rw [div_pow, div_pow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le,
    Nat.cast_ofNat, show (1:ℝ)/2*2=1 by norm_num, Real.rpow_one,
    show (1:ℝ)/r.toReal*2=2/r.toReal by ring, Real.rpow_neg ht.le]
  ring

end Lorentz.Rearr
