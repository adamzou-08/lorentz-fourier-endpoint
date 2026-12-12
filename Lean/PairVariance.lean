import PairLaw
import Mathlib.Probability.Moments.Variance

/-! Chebyshev for the independent copy of a scalar test. The variables
range in [0,H] so their variance is at most H times their mean. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {H η : ℝ}

theorem ghost_good (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc 0 H)
    (hH : 0 < H) (hp : 0 < η) (n : ℕ) :
    3/4 ≤ (iid n μ).real
      {x | score f x ≤ (1+η) * ((n:ℝ) * (∫ y, f y ∂μ)) + H/η} := by
  let P := iid n μ
  let m := (n:ℝ) * (∫ y, f y ∂μ)
  have hm : 0 ≤ m := mul_nonneg (by positivity)
    (integral_nonneg fun x => (hb x).1)
  have hLp : MemLp f 2 μ :=
    MemLp.of_bound hf.aestronglyMeasurable H (Filter.Eventually.of_forall fun x =>
      (Real.norm_of_nonneg (hb x).1).le.trans (hb x).2)
  have hpiece (i : Fin n) : MemLp (fun x : Sample n Ω => f (x i)) 2 P :=
    hLp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  have hscore : MemLp (score (n := n) f) 2 P :=
    memLp_finsetSum (f := fun (i : Fin n) (x : Sample n Ω) => f (x i))
      univ (fun i _ => hpiece i)
  have hmean : (∫ x, score f x ∂P) = m := by
    unfold score
    rw [integral_finsetSum univ (fun i _ => (hpiece i).integrable one_le_two)]
    have hs (i : Fin n) : (∫ x : Sample n Ω, f (x i) ∂P) = ∫ x, f x ∂μ := by
      have hm := measurePreserving_eval (fun _ : Fin n => μ) i
      have h := integral_map (μ := Measure.pi (fun _ : Fin n => μ)) hm.measurable.aemeasurable
        (f := f) hf.aestronglyMeasurable
      rw [hm.map_eq] at h
      exact h.symm
    simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hvar : variance (score (n := n) f) P ≤ H*m := by
    have hv := variance_le_sub_mul_sub
      (μ := μ) (Filter.Eventually.of_forall hb) hf.aemeasurable
    have hv' : variance f μ ≤ H * (∫ y, f y ∂μ) := by
      nlinarith [sq_nonneg (∫ y, f y ∂μ)]
    have hj := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hLp)
    rw [show score (n := n) f =
          ∑ i : Fin n, fun x : Sample n Ω => f (x i) by
        funext x
        simp only [score, Finset.sum_apply]]
    unfold P iid
    rw [hj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold m
    linarith only [mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  let c := η*m+H/η
  have hc : 0 < c := by unfold c; positivity
  have hbnd : variance (score (n := n) f) P / c^2 ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : 0 < c^2)]
    have hi : (η*m)*(H/η) = H*m := by field_simp
    unfold c
    nlinarith only [hvar, sq_nonneg (η*m-H/η), hi]
  have htail := meas_ge_le_variance_div_sq hscore hc
  rw [hmean] at htail
  let G : Set (Sample n Ω) := {x | score f x ≤ (1+η)*m+H/η}
  have hG : MeasurableSet G := by
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_fun_sum
    exact fun i _ => hf.comp (measurable_pi_apply i)
  have hs : P Gᶜ ≤ ENNReal.ofReal (1/4) := by
    refine (measure_mono ?_).trans (htail.trans (ENNReal.ofReal_le_ofReal hbnd))
    intro x hx
    change ¬score f x ≤ (1+η)*m+H/η at hx
    change c ≤ |score f x-m|
    apply le_trans _ (le_abs_self _)
    unfold c
    linarith
  have hrs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  change P.real Gᶜ ≤ _ at hrs
  rw [measureReal_compl hG, probReal_univ, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/4)] at hrs
  change 3/4 ≤ P.real G
  linarith

#print axioms ghost_good
end
end Lorentz.Pair
