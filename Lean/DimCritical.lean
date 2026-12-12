import DimDyadic

/-!
# Infinite critical Hausdorff measure

A weight tending to infinity in the dyadic mass estimate implies a
uniform little-o bound at the critical power. Thus every positive-mass
set has infinite Hausdorff measure at that power. In particular, the
restriction of the critical Hausdorff measure to such a set is never
sigma-finite, including for sets which need not be Borel.
-/

open MeasureTheory Filter Set Topology Metric
open scoped MeasureTheory ENNReal Topology

noncomputable section
namespace Lorentz.Geom

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {F : Set X} {α : ℝ} {w : ℕ → ℝ}

/-- At small enough radii the scaled measure obeys the power bound with constant one. -/
theorem DyadicMass.scaled_ball_bound (h : DyadicMass μ α w) (ha : 0 < α)
    (hw : Tendsto w atTop atTop) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x : X,
      (ENNReal.ofReal c • μ) (closedBall x r) ≤ ENNReal.ofReal (r^α) := by
  obtain ⟨C, hC, hcov⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hcov.and (hw.eventually (eventually_ge_atTop (max 1 (c*C*(2:ℝ)^α)))))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (radius_pos N)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr hrN hr1 x
  change 0 < r at hr
  change r < radius N at hrN
  change r < 1 at hr1
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one hr hr1.le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hNj : N ≤ j := by
    by_contra! h
    have hmon : radius N ≤ radius (j + 1) :=
      pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h
    exact hrN.not_ge (hmon.trans hj.le)
  obtain ⟨hm, hwt⟩ := hN j hNj
  obtain ⟨hw1, hw2⟩ := max_le_iff.mp hwt
  have hwp := zero_lt_one.trans_le hw1
  have hcomp : radius j ≤ 2 * r := by
    rw [pow_succ] at hj
    unfold radius
    linarith only [hj]
  have hball := (measure_mono (closedBall_subset_closedBall hj')).trans (hm x)
  rw [smul_apply, smul_eq_mul]
  refine (mul_le_mul_right hball (ENNReal.ofReal c)).trans ?_
  rw [← ENNReal.ofReal_mul hc, ← radius_rpow, ← mul_div_assoc, ← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity : 0 < w j ^ 2)]
  calc
    c * C * radius j ^ α ≤ c * C * (2*r)^α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_pos j).le hcomp ha.le) (by positivity)
    _ = r^α * (c*C*(2:ℝ)^α) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
      ring
    _ ≤ r^α * w j ^ 2 :=
      mul_le_mul_of_nonneg_left (hw2.trans (by nlinarith only [hw1])) (by positivity)

variable [BorelSpace X]

/-- Positive mass implies infinite Hausdorff measure at the critical exponent. -/
theorem DyadicMass.hausdorff_eq_top (h : DyadicMass μ α w) (ha : 0 < α)
    (hw : Tendsto w atTop atTop) (hF : μ F ≠ 0) : μH[α] F = ∞ := by
  apply top_unique
  rw [← ENNReal.top_mul hF, ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
  apply iSup_le
  intro n
  have hl := le_hausdorff_of_ball_bound ha
    (h.scaled_ball_bound ha hw (n:ℝ) (Nat.cast_nonneg _)) F
  rwa [smul_apply, smul_eq_mul, ENNReal.ofReal_natCast] at hl

/-- No positive-mass set carries a sigma-finite restriction of critical Hausdorff measure. -/
theorem DyadicMass.not_sigmaFinite (h : DyadicMass μ α w) (ha : 0 < α)
    (hw : Tendsto w atTop atTop) (hF : μ F ≠ 0) :
    ¬ SigmaFinite ((μH[α]).restrict F) := by
  intro hσ
  let η := (μH[α]).restrict F
  have hnull (n : ℕ) : μ (spanningSets η n ∩ F) = 0 := by
    by_contra hn
    have hlt := measure_spanningSets_lt_top η n
    change ((μH[α]).restrict F) (spanningSets η n) < ∞ at hlt
    rw [Measure.restrict_apply (measurableSet_spanningSets η n),
      h.hausdorff_eq_top ha hw hn] at hlt
    exact lt_irrefl _ hlt
  have hz := measure_iUnion_null hnull
  rw [← iUnion_inter, iUnion_spanningSets, univ_inter] at hz
  exact hF hz

theorem exp_sqrt_weight_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun j : ℕ => Real.exp (Real.sqrt ((d:ℝ)*j))) atTop atTop := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  exact Real.tendsto_exp_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd'))

end Lorentz.Geom
