import LocalEnergy
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Physical-space half of the Gaussian test. Every local energy bound
controls the full collection of normalized Gaussian averages. Only the
indices k = d j are needed. The constants are uniform in the truncation. -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace Lorentz
open Lorentz.Norm Rearr

namespace Gaussian
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {w : Ω → ℝ} {a b f : Ω → ℂ} {t p : ℝ}

/-- The high-exponent component of a trial decomposition, by Hölder.
The only information used on the weight is its mass and a pointwise bound. -/
theorem right_integral (hp : 2 < p) (ht : 0 < t)
    (hw : AEStronglyMeasurable w μ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hm : ∫ x, w x ∂μ ≤ t) (hb : MemLp b (ENNReal.ofReal (2*p)) μ) :
    t⁻¹ * (∫ x, w x * ‖b x‖^2 ∂μ) ≤ t ^ (-(1/p)) * lpNorm b (ENNReal.ofReal (2*p)) μ ^ 2 := by
  let q := Real.conjExponent p
  have hp0 : 0 < p := by linarith
  have hpq : q.HolderConjugate p := (Real.HolderConjugate.conjExponent (by linarith : 1 < p)).symm
  have hq := (Real.holderConjugate_iff.mp hpq).1
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hw' : MemLp w (ENNReal.ofReal q) μ :=
    MemLp.of_bound hw 1 (.of_forall fun x => by rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)
  have he : ENNReal.ofReal p = ENNReal.ofReal (2*p)/2 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
      mul_div_cancel_left₀ _ two_ne_zero]
  have hb' : MemLp (fun x => ‖b x‖^2) (ENNReal.ofReal p) μ := he.symm ▸ sq_mem hb
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (.of_forall hw0) (.of_forall (fun x => sq_nonneg ‖b x‖)) hw' hb'
  have hwq : (∫ x, w x ^ q ∂μ) ≤ t := by
    refine (integral_mono_of_nonneg
      (.of_forall (fun x => Real.rpow_nonneg (hw0 x) q))
      (hw'.integrable (by simpa using ENNReal.ofReal_le_ofReal hq.le)) ?_).trans hm
    exact .of_forall fun x => Real.rpow_le_self_of_le_one (hw0 x) (hw1 x) hq.le
  have hbp : (∫ x, (‖b x‖^2) ^ p ∂μ) ^ (1/p) = lpNorm b (ENNReal.ofReal (2*p)) μ ^ 2 := by
    rw [← sq_lp _ hb.aestronglyMeasurable, ← he,
      lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top hb'.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, one_div]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
  rw [hbp] at h
  have hc : t⁻¹ * t^(1/q) = t^(-(1/p)) := by
    rw [inv_mul_eq_div, ← Real.rpow_sub_one ht.ne']
    congr 1
    rw [one_div, one_div]
    linarith only [hpq.inv_add_inv_eq_one]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans ?_
  rw [← mul_assoc, ← hc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg (fun x => Real.rpow_nonneg (hw0 x) _)) hwq
      (by positivity)) (by positivity)) (sq_nonneg _)

private lemma weighted_integrable (hw : AEStronglyMeasurable w μ)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (ha : MemLp a 2 μ) :
    Integrable (fun x => w x * ‖a x‖^2) μ := by
  have hi := ha.integrable_norm_rpow'
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hi
  exact hi.bdd_mul hw (.of_forall fun x => by rw [Real.norm_of_nonneg (hw0 x)]; exact hw1 x)

theorem dsq_integral (hp : 2 < p) (ht : 0 < t)
    (hw : AEStronglyMeasurable w μ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hm : ∫ x, w x ∂μ ≤ t) (hf : MemLp f 2 μ) :
    t⁻¹ * (∫ x, w x * ‖f x‖^2 ∂μ) ≤
      2 * Dsq μ (ENNReal.ofReal (2*p)) t⁻¹ (t ^ (-(1/p))) f := by
  rw [← add_zero (2 * _)]
  refine transfer_one hf zero_le_two ?_
  intro a b ha hb he
  have haint : (∫ x, w x * ‖a x‖^2 ∂μ) ≤ lpNorm a 2 μ ^ 2 := by
    have hi := ha.integrable_norm_rpow'
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hi
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) ha.aestronglyMeasurable,
      ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt
        (integral_nonneg fun _ => by positivity)]
    simp only [Real.rpow_two]
    exact integral_mono_of_nonneg (.of_forall (fun x => mul_nonneg (hw0 x) (sq_nonneg _)))
      hi (.of_forall fun x => mul_le_of_le_one_left (sq_nonneg _) (hw1 x))
  have hbint := right_integral hp ht hw hw0 hw1 hm hb
  have hb2 : MemLp b 2 μ := hb.mono_exponent (by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (2:ℝ) ≤ 2*p))
  have hsum : (∫ x, w x * ‖f x‖^2 ∂μ) ≤
      2 * ((∫ x, w x * ‖a x‖^2 ∂μ) + (∫ x, w x * ‖b x‖^2 ∂μ)) := by
    have hi := weighted_integrable hw hw0 hw1 ha
    have hj := weighted_integrable hw hw0 hw1 hb2
    rw [← integral_add hi hj, ← integral_const_mul]
    refine integral_mono (weighted_integrable hw hw0 hw1 hf) ((hi.add hj).const_mul 2) ?_
    intro x
    simp only [he, Pi.add_apply, ← mul_add, mul_left_comm (2:ℝ) (w x)]
    apply mul_le_mul_of_nonneg_left _ (hw0 x)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (a x) (b x)) 2).trans
      (by nlinarith only [sq_nonneg (‖a x‖ - ‖b x‖)])
  unfold cost
  rw [add_zero]
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr ht.le)).trans ?_
  rw [mul_left_comm, mul_add t⁻¹]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left haint
    (inv_nonneg.mpr ht.le)) hbint) zero_le_two

variable {d : ℕ} {R α : ℝ} {Q : Set (Space d)} {F : Space d → ℂ}

def weight (R : ℝ) (x : Space d) := Real.exp (-Real.pi * ‖x‖^2 / R^2)

lemma weight_pos (R : ℝ) (x : Space d) : 0 < weight R x := Real.exp_pos _

lemma weight_le_one (R : ℝ) (x : Space d) : weight R x ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) (sq_nonneg _))

lemma weight_integral (hR : 0 < R) (d : ℕ) : ∫ x : Space d, weight R x = R ^ d := by
  have he : weight R = fun x : Space d => Real.exp (-(Real.pi/R^2) * ‖x‖ ^ 2) := by
    ext x
    unfold weight
    congr 1
    ring
  rw [he, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin, div_div_eq_mul_div, mul_div_cancel_left₀ _ Real.pi_pos.ne',
    ← Real.rpow_natCast_mul hR.le, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Real.rpow_natCast]

lemma integrable_weight (hR : 0 < R) (d : ℕ) : Integrable (weight R : Space d → ℝ) := by
  by_contra h
  exact (pow_pos hR d).ne' ((weight_integral hR d).symm.trans (integral_undef h))

theorem dyadic_integral [IsFiniteMeasure (volume.restrict Q)]
    (hp : 2 < p) (hF : MemLp F 2 (volume.restrict Q)) (j : ℕ) :
    (((2:ℝ)^j)^d)⁻¹ * (∫ x in Q, weight (2^j) x * ‖F x‖ ^ 2) ≤
      2 * Dsq (volume.restrict Q) (ENNReal.ofReal (2*p)) (leftCoeff (d*j))
       (rightCoeff (ENNReal.ofReal (2*p)) (d*j)) F := by
  have hR : 0 < (2:ℝ)^j := by positivity
  have hw0 : ∀ x : Space d, 0 ≤ weight (2^j) x := fun _ => (weight_pos _ _).le
  have hi := integrable_weight hR d
  have hm := (setIntegral_le_integral (s := Q) hi (.of_forall hw0)).trans_eq (weight_integral hR d)
  have hd := dsq_integral hp (pow_pos hR d) hi.aestronglyMeasurable.restrict hw0
    (weight_le_one _) hm hF
  have hp0 : 0 < p := by linarith
  unfold leftCoeff rightCoeff
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*p),
    show (2:ℝ)/(2*p) = 1/p by field_simp, mul_comm d j, pow_mul]
  exact hd

theorem dyadic_coeff (ha : 0 < α) (had : α < d) (j : ℕ) :
    (2:ℝ)^(α*j) * expWeight (d*j)^2 = scaleCoeff expWeight (2*d/α) (d*j) := by
  have hd : (0:ℝ) < d := ha.trans had
  unfold scaleCoeff
  rw [mul_pow, mul_comm _ (expWeight _ ^ 2), ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 2)]
  congr 2
  push_cast
  field_simp

theorem partial_sum [IsFiniteMeasure (volume.restrict Q)] (ha : 0 < α) (had : α < d)
    (hF : MemLp F 2 (volume.restrict Q)) (n : ℕ) :
    (∑ j ∈ Finset.range n, (2:ℝ)^(α*j) * expWeight (d*j)^2 * (((2:ℝ)^j)^d)⁻¹ *
      (∫ x in Q, weight (2^j) x * ‖F x‖ ^ 2)) ≤ 2 * Xenergy (volume.restrict Q) (2*d/α) F := by
  let p := 2*(d:ℝ)/α
  have hp : 2 < p := (lt_div_iff₀ ha).mpr (by linarith)
  let r := ENNReal.ofReal (2*p)
  have hd : 0 < d := by exact_mod_cast ha.trans had
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff r k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff expWeight p k := sq_nonneg _
  have ht := Xsq_summable (r := r) hu hv hw (exp_sqrt_weight_summable hp) hF
  have hs := ht.sum_le_tsum ((Finset.range n).image (fun j => d*j))
    (fun k _ => mul_nonneg (hw k) (Dsq_nonneg (hu k) (hv k) hF))
  rw [Finset.sum_image (fun i _ j _ h => Nat.mul_left_cancel hd h)] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [dyadic_coeff ha had, mul_assoc, mul_left_comm (2:ℝ) (scaleCoeff _ _ _)]
  exact mul_le_mul_of_nonneg_left (dyadic_integral hp hF j) (hw _)

lemma tendsto_balls (hR : 0 < R) (hF : Continuous F) {M : ℝ}
    (hbound : ∀ x, ‖F x‖ ≤ M) :
    Tendsto (fun i : ℕ => ∫ x in closedBall (0 : Space d) i, weight R x * ‖F x‖ ^ 2)
      atTop (𝓝 (∫ x, weight R x * ‖F x‖ ^ 2)) := by
  have hi : Integrable (fun x => weight R x * ‖F x‖ ^ 2) :=
    (integrable_weight hR d).mul_bdd (hF.norm.pow 2).aestronglyMeasurable
      (c := M ^ 2) (.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound x) _)
  have h := tendsto_setIntegral_of_monotone
    (s := fun i : ℕ => closedBall (0 : Space d) i) (fun _ => measurableSet_closedBall)
    (fun _ _ hij => closedBall_subset_closedBall (Nat.cast_le.mpr hij)) hi.integrableOn
  rw [iUnion_closedBall_nat, setIntegral_univ] at h
  exact h

end Gaussian

open Gaussian
variable {d : ℕ} {α U : ℝ}

/-- The truncated Gaussian series for any input. The right-hand side
is independent of the number of scales and the radius of the cutoff. -/
theorem gaussian_partial (ha : 0 < α) (had : α < d) (ν : ProbabilityMeasure (Space d))
    (h : UniformEstimate (ν : Measure (Space d)) (2*d/α) U)
    {g : Space d → ℂ} (hg : MemLp g 2 (ν : Measure (Space d))) (n : ℕ) :
    (∑ j ∈ Finset.range n, (2:ℝ)^(α*j) * expWeight (d*j)^2 * (((2:ℝ)^j)^d)⁻¹ *
      (∫ x, weight (2^j) x * ‖extension ν g x‖ ^ 2)) ≤
        2 * (U * lpNorm g 2 (ν : Measure (Space d)) ^ 2) := by
  let Q (i : ℕ) := closedBall (0 : Space d) i
  let T (j i : ℕ) := (2:ℝ)^(α*j) * expWeight (d*j)^2 * (((2:ℝ)^j)^d)⁻¹ *
    (∫ x in Q i, weight (2^j) x * ‖extension ν g x‖ ^ 2)
  refine le_of_tendsto (tendsto_finsetSum (f := T) (x := atTop) (Finset.range n) ?_) ?_
  · intro j _
    exact (tendsto_balls (by positivity : 0 < (2:ℝ)^j) (extension_continuous hg)
      (norm_extension_le hg)).const_mul _
  · apply Eventually.of_forall
    intro i
    have hb : Bornology.IsBounded (Q i) := isBounded_closedBall
    let _ : IsFiniteMeasure (volume.restrict (Q i)) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    exact (partial_sum ha had (extension_local_mem hg hb) n).trans
      (mul_le_mul_of_nonneg_left (h _ measurableSet_closedBall hb g hg) zero_le_two)

/-- Physical-space upper bound for (20). No regularity assumption on the
support and no estimate on Fourier decay is needed. -/
theorem gaussian_upper (ha : 0 < α) (had : α < d) (ν : ProbabilityMeasure (Space d))
    (h : UniformEstimate (ν : Measure (Space d)) (2*d/α) U) :
    Summable (fun j : ℕ => (2:ℝ)^(α*j) * (Rearr.expWeight (d*j))^2 * (((2:ℝ)^j)^d)⁻¹ *
      (∫ x : Space d, Real.exp (-Real.pi * ‖x‖^2 / ((2:ℝ)^j)^2) *
        ‖extension (ν : Measure (Space d)) (fun _ => 1) x‖^2)) := by
  refine summable_of_sum_range_le ?_ (gaussian_partial ha had ν h (memLp_const (1:ℂ)))
  intro j
  exact mul_nonneg (by positivity) (integral_nonneg (fun x => by positivity))

#print axioms gaussian_partial
#print axioms gaussian_upper
end Lorentz
