import NormTriangle

/-!
Equivalence with L² on a finite measure space. Only the lower bound uses the
finite measure of the domain. The first scale has both trial coefficients 1.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Lorentz.Norm

structure Spec where
  r : ℝ≥0∞
  u : ℕ → ℝ
  v : ℕ → ℝ
  w : ℕ → ℝ
  hr : 2 ≤ r
  hrt : r ≠ ∞
  hu : ∀ k, 0 ≤ u k
  hv : ∀ k, 0 ≤ v k
  hw : ∀ k, 0 ≤ w k
  hs : Summable (fun k => w k * u k)
  hu0 : u 0 = 1
  hv0 : v 0 = 1
  hw0 : 0 < w 0

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {r : ℝ≥0∞} {f : Ω → E}

def volumeFactor (μ : Measure Ω) (r : ℝ≥0∞) : ℝ :=
  (μ univ).toReal ^ (1 / (2 : ℝ) - 1 / r.toReal)

variable [IsFiniteMeasure μ]

lemma lpNorm_lower_exponent (hr : 2 ≤ r) (hrt : r ≠ ∞) (hf : MemLp f r μ) :
    lpNorm f 2 μ ≤ lpNorm f r μ * volumeFactor μ r := by
  have hr' : 2 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
  have he : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / r.toReal := by
    simp only [ENNReal.toReal_ofNat]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hr')
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg he (measure_ne_top μ univ)))
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr hf.aestronglyMeasurable)
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, volumeFactor,
    toReal_eLpNorm] using h

theorem Dsq_lower (hr : 2 ≤ r) (hrt : r ≠ ∞) (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 ≤ (1 + volumeFactor μ r ^ 2) * Dsq μ r 1 1 f := by
  rw [← add_zero ((1 + _) * _)]
  refine transfer_one hf (by positivity) ?_
  intro a b ha hb he
  have h : lpNorm f 2 μ ≤ lpNorm a 2 μ + lpNorm b r μ * volumeFactor μ r := by
    rw [he]
    exact (lpNorm_add_le ha (by norm_num)).trans
      (add_le_add le_rfl (lpNorm_lower_exponent hr hrt hb))
  refine (pow_le_pow_left₀ lpNorm_nonneg h 2).trans ?_
  unfold cost
  linarith only [sq_nonneg (lpNorm a 2 μ * volumeFactor μ r - lpNorm b r μ)]

theorem Xsq_lower (P : Spec) (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 ≤
      ((1 + volumeFactor μ P.r ^ 2) / P.w 0) * Xsq μ P.r P.u P.v P.w f := by
  have h : P.w 0 * Dsq μ P.r 1 1 f ≤ Xsq μ P.r P.u P.v P.w f := by
    have h0 := (Xsq_summable (r := P.r) P.hu P.hv P.hw P.hs hf).le_tsum 0
      (fun k _ => mul_nonneg (P.hw k) (Dsq_nonneg (P.hu k) (P.hv k) hf))
    rw [P.hu0,P.hv0] at h0
    exact h0
  refine (Dsq_lower P.hr P.hrt hf).trans ?_
  have hpos := P.hw0
  have hle := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (1 + volumeFactor μ P.r ^ 2) / P.w 0 by positivity)
  refine le_trans (le_of_eq ?_) hle
  field_simp

end Lorentz.Norm
