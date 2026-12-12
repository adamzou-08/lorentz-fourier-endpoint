import NormCore

/-!
Restriction is contractive and zero extension is isometric for the genuine
infimum in (3). No assumption of finite measure or summability is needed for
the equality, which holds separately at each scale.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Lorentz.Norm
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ ν : Measure Ω} {r : ℝ≥0∞} {f g : Ω → E} {u v : ℝ} {s : Set Ω}

theorem Dsq_mono_measure (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : MemLp f 2 μ) (h : ν ≤ μ) :
    Dsq ν r u v f ≤ Dsq μ r u v f := by
  rw [← one_mul (Dsq μ r u v f), ← add_zero (1 * _)]
  refine transfer_one hf zero_le_one ?_
  intro a b ha hb e
  rw [one_mul,add_zero]
  refine (Dsq_le_cost hu hv (ha.mono_measure h) (hb.mono_measure h) e).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg
      (ENNReal.toReal_mono ha.eLpNorm_ne_top (eLpNorm_mono_measure a h)) 2) hu)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg
      (ENNReal.toReal_mono hb.eLpNorm_ne_top (eLpNorm_mono_measure b h)) 2) hv)

private theorem Dsq_ae_le (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : MemLp g 2 μ) (h : f =ᵐ[μ] g) :
    Dsq μ r u v f ≤ Dsq μ r u v g := by
  rw [← one_mul (Dsq μ r u v g), ← add_zero (1 * _)]
  refine transfer_one hg zero_le_one ?_
  intro a b ha hb e
  rw [one_mul,add_zero]
  have he : f - b =ᵐ[μ] a := h.mono fun x hx => by
    rw [Pi.sub_apply, hx, e, Pi.add_apply, add_sub_cancel_right]
  refine (Dsq_le_cost hu hv (ha.ae_eq he.symm) hb (sub_add_cancel _ _).symm).trans_eq ?_
  simp only [cost, ← toReal_eLpNorm, eLpNorm_congr_ae he]

theorem Dsq_congr (hu : 0 ≤ u) (hv : 0 ≤ v) (hf : MemLp f 2 μ) (h : f =ᵐ[μ] g) :
    Dsq μ r u v f = Dsq μ r u v g :=
  le_antisymm (Dsq_ae_le hu hv (hf.ae_eq h) h) (Dsq_ae_le hu hv hf h.symm)

theorem Dsq_indicator (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : MeasurableSet s)
    (hf : MemLp f 2 (μ.restrict s)) :
    Dsq μ r u v (s.indicator f) = Dsq (μ.restrict s) r u v f := by
  apply le_antisymm
  · rw [← one_mul (Dsq (μ.restrict s) r u v f), ← add_zero (1 * _)]
    refine transfer_one hf zero_le_one ?_
    intro a b ha hb e
    rw [one_mul,add_zero]
    have he : s.indicator f = s.indicator a + s.indicator b := by
      ext x
      by_cases h : x ∈ s <;> simp [e,h]
    refine (Dsq_le_cost hu hv ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr ha)
      ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hb) he).trans_eq ?_
    simp only [cost, ← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  · have h : f =ᵐ[μ.restrict s] s.indicator f :=
      (indicator_ae_eq_restrict hs.nullMeasurableSet).symm
    rw [Dsq_congr hu hv hf h]
    exact Dsq_mono_measure hu hv ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hf)
      Measure.restrict_le_self

theorem Xsq_indicator {u v w : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hs : MeasurableSet s) (hf : MemLp f 2 (μ.restrict s)) :
    Xsq μ r u v w (s.indicator f) = Xsq (μ.restrict s) r u v w f :=
  tsum_congr fun k => congrArg (fun z => w k * z) (Dsq_indicator (hu k) (hv k) hs hf)

end Lorentz.Norm
