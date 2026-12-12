import PairHoeffding
import GreedLEmpirical

/-! Hoeffding's inequality transferred to the exact empirical integral,
including repeated points. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Finset Lorentz.Net
variable {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}

theorem scalar_error (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    (iid n μ).real {x | a < |(∫ y, f y ∂empirical x) - ∫ y, f y ∂μ|} ≤
      2*Real.exp (-(n:ℝ)*a^2/2) := by
  have h1 := one_sided μ hn f hf hb ha
  have h2 := one_sided μ hn (fun x => -f x) hf.neg (fun x => by simpa using hb x) ha
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  intro x hx
  simp only [Set.mem_ofPred_eq, empirical_integral] at hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, score, sum_neg_distrib, integral_neg, neg_div]
  rcases lt_abs.mp hx with hh | hh
  · exact Or.inl hh
  · exact Or.inr (by linarith)

theorem complex_error (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (f : Ω → ℂ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    (iid n μ).real {x | a < ‖(∫ y, f y ∂empirical x) - ∫ y, f y ∂μ‖} ≤
      4*Real.exp (-(n:ℝ)*a^2/8) := by
  have h1 := scalar_error μ hn (fun x => (f x).re) (Complex.continuous_re.measurable.comp hf)
    (fun x => (Complex.abs_re_le_norm _).trans (hb x)) (half_pos ha)
  have h2 := scalar_error μ hn (fun x => (f x).im) (Complex.continuous_im.measurable.comp hf)
    (fun x => (Complex.abs_im_le_norm _).trans (hb x)) (half_pos ha)
  have hi (ν : Measure Ω) [IsProbabilityMeasure ν] : Integrable f ν :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  refine (measureReal_mono ?_).trans (((measureReal_union_le _ _).trans (add_le_add h1 h2)).trans ?_)
  · intro x hx
    let _ := empirical_prob hn x
    have hy := hx.trans_le (Complex.norm_le_abs_re_add_abs_im _)
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    have hre (ν : Measure Ω) [IsProbabilityMeasure ν] :
        (∫ y, (f y).re ∂ν) = (∫ y, f y ∂ν).re := integral_re (hi ν)
    have him (ν : Measure Ω) [IsProbabilityMeasure ν] :
        (∫ y, (f y).im ∂ν) = (∫ y, f y ∂ν).im := integral_im (hi ν)
    rw [hre (empirical x), hre μ, him (empirical x), him μ]
    rw [Complex.sub_re, Complex.sub_im] at hy
    by_contra! hc
    linarith
  · rw [show -(n:ℝ)*(a/2)^2/2 = -(n:ℝ)*a^2/8 by ring]
    linarith

theorem finite_error (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (T : Finset ι) (f : ι → Ω → ℂ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i x, ‖f i x‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    (iid n μ).real {x | ∃ i ∈ T, a < ‖(∫ y, f i y ∂empirical x) - ∫ y, f i y ∂μ‖} ≤
      (T.card:ℝ)*(4*Real.exp (-(n:ℝ)*a^2/8)) := by
  let A (i : ι) := {x : Sample n Ω | a < ‖(∫ y, f i y ∂empirical x) - ∫ y, f i y ∂μ‖}
  have h := measureReal_biUnion_finset_le (μ := iid n μ) T A
  have hs := sum_le_sum (s := T) (fun i _ => complex_error μ hn (f i) (hf i) (hb i) ha)
  rw [sum_const, nsmul_eq_mul] at hs
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h.trans hs)
  rintro x ⟨i,hi,hx⟩
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi,hx⟩⟩

#print axioms finite_error
end
end Lorentz.Pair
