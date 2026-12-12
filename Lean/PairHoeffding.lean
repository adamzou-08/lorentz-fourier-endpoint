import Mathlib.Probability.Moments.SubGaussian
import PairLaw
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
namespace Lorentz.Pair
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

theorem one_sided (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < n)
    (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    (iid n μ).real {x | a < score f x / n - ∫ y, f y ∂μ} ≤
      Real.exp (-(n:ℝ)*a^2/2) := by
  let P := iid n μ
  let m := ∫ y, f y ∂μ
  let X (i : Fin n) (x : Sample n Ω) := f (x i) - m
  have hind : iIndepFun X P := iIndepFun_pi (μ := fun _ : Fin n => μ)
    (X := fun _ y => f y - m) (fun _ => (hf.sub measurable_const).aemeasurable)
  have hsub (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      HasSubgaussianMGF (X i) 1 P := by
    have hm := measurePreserving_eval (fun _ : Fin n => μ) i
    have he : (∫ x : Sample n Ω, f (x i) ∂P) = m := by
      have h := integral_map (μ := Measure.pi (fun _ : Fin n => μ)) hm.measurable.aemeasurable
        (f := f) hf.aestronglyMeasurable
      rw [hm.map_eq] at h
      exact h.symm
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun x => f (x i))
      (a := -1) (b := 1) (hf.comp hm.measurable).aemeasurable
      (Filter.Eventually.of_forall fun x => abs_le.mp (hb (x i)))
    rw [he] at h
    have hc : (‖(1:ℝ)-(-1)‖₊ / 2)^2 = (1:ℝ≥0) := by
      apply NNReal.eq
      norm_num
    rw [hc] at h
    exact h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (c := fun _ => 1) (s := univ) hsub (mul_pos hn' ha).le
  refine (measureReal_mono ?_).trans (h.trans (le_of_eq ?_))
  · intro x hx
    change a < score f x / n - m at hx
    change (n:ℝ)*a ≤ ∑ i, X i x
    have hx' := (lt_div_iff₀ hn').mp (show a+m < score f x / n by linarith)
    unfold X
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold score at hx'
    linarith
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast]
    congr 1
    field_simp

end
end Lorentz.Pair
