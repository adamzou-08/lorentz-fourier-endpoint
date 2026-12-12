import WeakExtension
import DimCover
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Covering-number lower bound for Gaussian energy

A least cover gives a measurable partition after removing the preceding
balls. Its diagonal blocks in the product space carry total mass at least
the reciprocal of the covering number. Their diameter bound gives the
Gaussian estimate, with no regularity condition on the probability.
-/

open MeasureTheory Set Metric
open scoped ENNReal Function
noncomputable section
namespace Lorentz.Geom

variable {X : Type*} [MetricSpace X] {r : ℝ} {F : Set X}

theorem compact_external_ne_top (hF : IsCompact F) (hr : 0 < r) :
    externalCoveringNumber r.toNNReal F ≠ ⊤ := by
  obtain ⟨t, _, ht, hc⟩ := hF.finite_cover_balls hr
  have hcov : IsCover r.toNNReal F t := by
    rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal r hr.le]
    exact hc.trans (iUnion₂_mono fun _ _ => ball_subset_closedBall)
  exact ne_top_of_le_ne_top (encard_ne_top_iff.mpr ht) hcov.externalCoveringNumber_le_encard

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem close_pair_mass (hF : IsCompact F) (hμ : μ F = 1) (hr : 0 < r) :
    1 / coverCount F r ≤ (μ.prod μ).real {p : X × X | dist p.1 p.2 ≤ 2*r} := by
  obtain ⟨s, hs, he⟩ := least_cover_exists hr.le (compact_external_ne_top hF hr)
  let B : Fin s.card → Set X := fun i => closedBall (s.equivFin.symm i : X) r
  let T := disjointed B
  have hdis : Pairwise (Disjoint on T) := disjoint_disjointed B
  have hm : ∀ i, MeasurableSet (T i) := by
    intro i
    rw [show T = disjointed B from rfl, disjointed_eq_inter_compl]
    exact measurableSet_closedBall.inter
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurableSet_closedBall.compl)
  have hcov : F ⊆ ⋃ i, T i := by
    rw [show T = disjointed B from rfl, iUnion_disjointed]
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨s.equivFin ⟨y,hy⟩, by simpa only [B, Equiv.symm_apply_apply]⟩
  have hone : 1 ≤ ∑ i, μ.real (T i) := by
    rw [← measureReal_iUnion_fintype hdis hm]
    have hf : μ.real F = 1 := by rw [Measure.real, hμ, ENNReal.toReal_one]
    exact hf.symm.le.trans (measureReal_mono hcov)
  have hcs : 1 ≤ (s.card : ℝ) * ∑ i, μ.real (T i) ^ 2 := by
    have hc := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => μ.real (T i))
    rw [Finset.card_univ, Fintype.card_fin] at hc
    simpa only [one_pow] using (pow_le_pow_left₀ zero_le_one hone 2).trans hc
  have hcard : 0 < (s.card : ℝ) := by
    by_contra! hx
    exact zero_lt_one.not_ge (hcs.trans (mul_nonpos_of_nonpos_of_nonneg hx (by positivity)))
  let U := fun i => T i ×ˢ T i
  have hdu : Pairwise (Disjoint on U) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hdis hij) hx.1 hy.1
  have hmu : ∀ i, MeasurableSet (U i) := fun i => (hm i).prod (hm i)
  have hsub : (⋃ i, U i) ⊆ {p : X × X | dist p.1 p.2 ≤ 2*r} := by
    rintro ⟨x,y⟩ hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    change dist x y ≤ 2*r
    rw [two_mul]
    exact (dist_triangle_right x y (s.equivFin.symm i : X)).trans
      (add_le_add (mem_closedBall.mp (disjointed_subset B i hi.1))
        (mem_closedBall.mp (disjointed_subset B i hi.2)))
  refine le_trans ?_ (measureReal_mono (μ:=μ.prod μ) hsub)
  rw [measureReal_iUnion_fintype hdu hmu, ← he]
  simp only [U, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rw [div_le_iff₀ hcard, mul_comm]
  simpa only [Measure.real, sq] using hcs

variable {d : ℕ}

/-- Gaussian energy at frequency scale R from a least cover of the support. -/
theorem gaussian_lower (ν : ProbabilityMeasure (Space d))
    (hS : IsCompact (ν : Measure (Space d)).support) {R : ℝ} (hR : 0 < R) :
    Real.exp (-4*Real.pi) / coverCount (ν : Measure (Space d)).support (1/R) ≤
      ∫ y, ∫ z, Real.exp (-Real.pi * R^2 * ‖y-z‖^2)
        ∂(ν : Measure (Space d)) ∂(ν : Measure (Space d)) := by
  let μ := (ν : Measure (Space d))
  let A := {p : Space d × Space d | dist p.1 p.2 ≤ 2*(1/R)}
  have hA : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
  have hμ : μ μ.support = 1 :=
    (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp Measure.measure_compl_support
  have hm : 1 / coverCount μ.support (1/R) ≤ (μ.prod μ).real A :=
    close_pair_mass hS hμ (by positivity)
  let f := fun p : Space d × Space d => Real.exp (-Real.pi * R^2 * ‖p.1-p.2‖^2)
  have hf : Integrable f (μ.prod μ) := by
    refine Integrable.of_bound (show Continuous f by unfold f; fun_prop).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun p => ?_
    unfold f
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have hl : ∀ p ∈ A, Real.exp (-4*Real.pi) ≤ f p := by
    intro p hp
    change dist p.1 p.2 ≤ 2*(1/R) at hp
    rw [dist_eq_norm, ← mul_div_assoc, mul_one, le_div_iff₀ hR] at hp
    have hs := pow_le_pow_left₀ (by positivity) hp 2
    rw [mul_pow] at hs
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  calc
    Real.exp (-4*Real.pi) / coverCount μ.support (1/R)
        = 1 / coverCount μ.support (1/R) * Real.exp (-4*Real.pi) := by ring
    _ ≤ (μ.prod μ).real A * Real.exp (-4*Real.pi) :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ = ∫ _p in A, Real.exp (-4*Real.pi) ∂μ.prod μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ p in A, f p ∂μ.prod μ :=
      setIntegral_mono_on (integrable_const _).integrableOn hf.integrableOn hA hl
    _ ≤ ∫ p, f p ∂μ.prod μ :=
      setIntegral_le_integral hf (Filter.Eventually.of_forall fun p => (Real.exp_pos _).le)
    _ = _ := integral_prod f hf

end Lorentz.Geom
