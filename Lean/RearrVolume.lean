import RearrScale
import RearrExp

open MeasureTheory Lorentz.Norm
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
variable {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} {p : ℝ}
  {W : ℕ → ℝ} {m : ℕ}

def atomConstant (W : ℕ → ℝ) (p : ℝ) : ℝ :=
  ((2:ℝ)^(1/p)) / ((2:ℝ)^(1/p)-1) +
    2 * ∑' n, scaleCoeff W p n * leftCoeff n

lemma atomConstant_pos (W : ℕ → ℝ) (hp : 2 < p) : 0 < atomConstant W p := by
  have hp0 : 0 < p := by linarith
  have hy := Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) (show (0:ℝ) < 1/p by positivity)
  have hn : 0 ≤ ∑' n, scaleCoeff W p n * leftCoeff n :=
    tsum_nonneg (fun n => by unfold scaleCoeff leftCoeff; positivity)
  exact add_pos_of_pos_of_nonneg (div_pos (by positivity) (sub_pos.mpr hy)) (by positivity)

lemma lpNorm_sq_two_le (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hm : μ.real Set.univ ≤ 2^(m+1)) :
    lpNorm f 2 μ ^ 2 ≤ 2^(m+1) := by
  have ht := lpNorm_sq_le_volume (r := 2) hfm hf (by norm_num) (by simp)
  rw [ENNReal.toReal_ofNat, div_self (by norm_num : (2:ℝ) ≠ 0), Real.rpow_one] at ht
  exact ht.trans hm

lemma lpNorm_sq_real_le (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hp : 2 < p) (hm : μ.real Set.univ ≤ 2^(m+1)) :
    lpNorm f (ENNReal.ofReal (2*p)) μ ^ 2 ≤ ((2:ℝ)^(1/p))^(m+1) := by
  have hp0 : 0 < p := by linarith
  have ht := lpNorm_sq_le_volume (r := ENNReal.ofReal (2*p)) hfm hf
    (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by positivity), show (2:ℝ)/(2*p)=1/p by field_simp] at ht
  refine (ht.trans (Real.rpow_le_rpow (by positivity) hm (by positivity))).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 2),
    mul_comm ((m+1:ℕ):ℝ), Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ 2)]

theorem Xsq_atom_bound (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (hp : 2 < p) (hm : μ.real Set.univ ≤ 2^(m+1))
    (hW : ∀ k, 0 ≤ W k) (hmono : Monotone W)
    (ha : ∀ i j, W (i+j) ≤ W i * W j)
    (hc : Summable (fun k => scaleCoeff W p k * leftCoeff k)) :
    Xsq μ (ENNReal.ofReal (2*p)) leftCoeff (rightCoeff (ENNReal.ofReal (2*p)))
      (scaleCoeff W p) f ≤ atomConstant W p * scaleCoeff W p m := by
  let r := ENNReal.ofReal (2*p)
  let y := (2:ℝ)^(1/p)
  have hp0 : 0 < p := by linarith
  have hy : 1 < y := Real.one_lt_rpow (by norm_num) (by positivity)
  have hyp : 0 < y := zero_lt_one.trans hy
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff r k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff W p k := sq_nonneg _
  have hf2 : MemLp f 2 μ := MemLp.of_bound hfm 1 hf
  have hfr : MemLp f r μ := MemLp.of_bound hfm 1 hf
  let A (k : ℕ) := scaleCoeff W p k * Dsq μ r (leftCoeff k) (rightCoeff r k) f
  have hA : Summable A := Xsq_summable hu hv hw hc hf2
  have head : ∑ k ∈ Finset.range m, A k ≤ (y / (y-1)) * scaleCoeff W p m := by
    calc
      _ ≤ ∑ k ∈ Finset.range m, ((W m)^2 * y^(m+1)) * y^k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm := (Finset.mem_range.mp hk).le
        have hkk := (Dsq_le_right (hu k) (hv k) hfr).trans
          (mul_le_mul_of_nonneg_left (lpNorm_sq_real_le hfm hf hp hm) (hv k))
        have hcoeff : scaleCoeff W p k ≤ (W m)^2 * (y^k)^2 := by
          rw [scaleCoeff_rpow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hW _) (hmono hkm) _) (sq_nonneg _)
        refine (mul_le_mul hcoeff hkk (Dsq_nonneg (hu k) (hv k) hf2) (by positivity)).trans_eq ?_
        unfold r
        rw [rightCoeff_rpow hp]
        change (W m)^2 * (y^k)^2 * ((y^k)⁻¹ * y^(m+1)) = _
        field_simp
      _ ≤ (W m)^2 * y^(m+1) * (y^m / (y-1)) := by
        rw [← Finset.mul_sum, geom_sum_eq hy.ne']
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one)
          (sub_pos.mpr hy).le) (by positivity)
      _ = _ := by
        rw [scaleCoeff_rpow, pow_succ]
        unfold y
        ring
  have tail : ∑' n, A (n+m) ≤
      (2 * ∑' n, scaleCoeff W p n * leftCoeff n) * scaleCoeff W p m := by
    have hA' : Summable (fun n => A (n+m)) := (summable_nat_add_iff m).mpr hA
    rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
    refine hA'.tsum_le_tsum (fun n => ?_) ((hc.mul_right _).mul_left _)
    have hd := (Dsq_le_left (r := r) (hu (n+m)) (hv (n+m)) hf2).trans
      (mul_le_mul_of_nonneg_left (lpNorm_sq_two_le hfm hf hm) (hu _))
    refine (mul_le_mul (scaleCoeff_add_le hW ha p n m) hd
      (Dsq_nonneg (hu _) (hv _) hf2) (mul_nonneg (hw _) (hw _))).trans_eq ?_
    unfold leftCoeff
    rw [pow_add, pow_succ]
    field_simp
  change (∑' k, A k) ≤ _
  rw [← hA.sum_add_tsum_nat_add m, atomConstant, add_mul]
  exact add_le_add head tail

theorem Xsq_atom_exp (hfm : AEStronglyMeasurable f μ) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1)
    (hp : 2 < p) (hm : μ.real Set.univ ≤ 2^(m+1)) :
    Xsq μ (ENNReal.ofReal (2*p)) leftCoeff (rightCoeff (ENNReal.ofReal (2*p)))
      (scaleCoeff expWeight p) f ≤ atomConstant expWeight p * scaleCoeff expWeight p m :=
  Xsq_atom_bound hfm hf hp hm (fun k => (expWeight_pos k).le) expWeight_mono
    expWeight_add_le (exp_sqrt_weight_summable hp)

end Lorentz.Rearr
