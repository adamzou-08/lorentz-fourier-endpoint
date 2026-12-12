import NormBonami
import NormSmooth

/-!
Integrate the two-point bound, use convexity on the left and Minkowski in
L^(r/2) on the right, and apply the quotient and series transfer.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Lorentz.Norm
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {r : ℝ≥0∞} {f g : Ω → E}

private lemma lp_power (hr0 : r ≠ 0) (hrt : r ≠ ∞) (hf : MemLp f r μ) :
    lpNorm f r μ ^ r.toReal = ∫ x, ‖f x‖ ^ r.toReal ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal hr0 hrt hf.aestronglyMeasurable,
    Real.rpow_inv_rpow (integral_nonneg fun _ => by positivity)
      (ENNReal.toReal_pos hr0 hrt).ne']

private lemma avg_sq_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 2 ≤ p) :
    ((a ^ 2 + b ^ 2) / 2) ^ (p/2) ≤ (a ^ p + b ^ p) / 2 := by
  have hm := (convexOn_rpow (by linarith : 1 ≤ p/2)).2
    (mem_Ici.mpr (sq_nonneg a)) (mem_Ici.mpr (sq_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, square_half ha p, square_half hb p] at hm
  rw [show (a ^ 2 + b ^ 2)/2 = 1/2 * a ^ 2 + 1/2 * b ^ 2 by ring]
  exact hm.trans_eq (by ring)

variable [InnerProductSpace ℝ E]

theorem lp_midpoint (μ : Measure Ω) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hr : 2 ≤ r) (hrt : r ≠ ∞) :
    Midpoint μ r (r.toReal - 1) E := by
  intro f g hf hg
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hr)
  have hr' : 2 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
  have hC : 0 ≤ r.toReal - 1 := by linarith
  have hq : 1 ≤ r / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
    exact hr
  have hq0 : r / 2 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have hqt : r / 2 ≠ ∞ := ENNReal.div_ne_top hrt (by norm_num)
  let A := fun x => ‖f x‖ ^ 2
  let B := fun x => ‖g x‖ ^ 2
  let Z := A + (r.toReal - 1) • B
  have hA : MemLp A (r/2) μ := sq_mem hf
  have hB : MemLp B (r/2) μ := sq_mem hg
  have hZ : MemLp Z (r/2) μ := hA.add (hB.const_smul _)
  have hZ0 : ∀ x, 0 ≤ Z x := fun x =>
    add_nonneg (sq_nonneg _) (mul_nonneg hC (sq_nonneg _))
  have hZT : lpNorm Z (r/2) μ ≤ lpNorm f r μ ^ 2 + (r.toReal - 1) * lpNorm g r μ ^ 2 := by
    refine (lpNorm_add_le (g := (r.toReal - 1) • B) hA hq).trans_eq ?_
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hC,
      sq_lp r hf.aestronglyMeasurable, sq_lp r hg.aestronglyMeasurable]
  have hq' : (r/2).toReal = r.toReal / 2 := by simp
  have hpower := lp_power hq0 hqt hZ
  have hint := hZ.integrable_norm_rpow hq0 hqt
  rw [hq'] at hpower hint
  have hp := hf.add hg
  have hm := hf.sub hg
  have hbound : lpNorm (f+g) r μ ^ r.toReal + lpNorm (f-g) r μ ^ r.toReal ≤
      2 * lpNorm Z (r/2) μ ^ (r.toReal / 2) := by
    rw [lp_power hr0 hrt hp, lp_power hr0 hrt hm, hpower, ← integral_add
      (hp.integrable_norm_rpow hr0 hrt) (hm.integrable_norm_rpow hr0 hrt),
      ← integral_const_mul]
    refine integral_mono ((hp.integrable_norm_rpow hr0 hrt).add
      (hm.integrable_norm_rpow hr0 hrt)) (hint.const_mul _) ?_
    intro x
    simp only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hZ0 x)]
    exact bonami hr' (f x) (g x)
  have hfinal := (Real.rpow_le_rpow_iff
    (by positivity : 0 ≤ (lpNorm (f+g) r μ ^ 2 + lpNorm (f-g) r μ ^ 2) / 2)
    (lpNorm_nonneg (f := Z) (p := r/2) (μ := μ)) (by linarith : 0 < r.toReal/2)).mp
    ((avg_sq_rpow lpNorm_nonneg lpNorm_nonneg hr').trans (by linarith only [hbound]))
  linarith only [hfinal,hZT]

theorem Xsq_midpoint {u v w : ℕ → ℝ} (hr : 2 ≤ r) (hrt : r ≠ ∞)
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k))
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Xsq μ r u v w (f + g) + Xsq μ r u v w (f - g) ≤
      2 * Xsq μ r u v w f + 2 * (r.toReal - 1) * Xsq μ r u v w g := by
  have hr' : 2 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
  exact Xsq_midpoint_of_lp hu hv hw hs (by linarith) (lp_midpoint μ E hr hrt) hf hg

end Lorentz.Norm
