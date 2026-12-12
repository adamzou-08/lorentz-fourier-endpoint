import DimBall
import DimGeometry
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Metric Geom

/-- The volume of half a frequency test ball, factored to expose its dependence on r. -/
theorem frequency_volume (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * (r^d)⁻¹) <
        volume (closedBall (0 : Space d) (16*r)⁻¹) := by
  let V := volume.real (closedBall (0 : Space d) 1)
  have hv : 0 < V := ENNReal.toReal_pos
    (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  refine ⟨(16^d:ℝ)⁻¹ * V / 2, by positivity, ?_⟩
  intro r hr
  refine lt_of_lt_of_le ?_ (ENNReal.ofReal_toReal_le (a:=volume (closedBall (0 : Space d) (16*r)⁻¹)))
  have hp : 0 < volume.real (closedBall (0 : Space d) (16*r)⁻¹) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ (by positivity)).ne'
      measure_closedBall_lt_top.ne
  apply (ENNReal.ofReal_lt_ofReal_iff hp).mpr
  rw [Measure.addHaar_real_closedBall' volume _ (by positivity), finrank_euclideanSpace_fin]
  rw [inv_pow, mul_pow, mul_inv]
  change (16^d:ℝ)⁻¹ * V / 2 * (r^d)⁻¹ < (16^d:ℝ)⁻¹ * (r^d)⁻¹ * V
  have hz : 0 < (16^d:ℝ)⁻¹ * (r^d)⁻¹ * V := by positivity
  linarith

theorem ball_quantile {r t : ℝ} (hr : 0 < r)
    (ht : ENNReal.ofReal t < volume (closedBall (0 : Space d) (16*r)⁻¹))
    (y : Space d) :
    (μ : Measure (Space d)).real (closedBall y r) / 2 ≤
    rearr volume (extension μ ((closedBall y r).indicator (fun _ => (1:ℂ)))) t := by
  let g := (closedBall y r).indicator (fun _ => (1:ℂ))
  have hg := indicator_one_mem μ (s:=closedBall y r) measurableSet_closedBall
  apply le_csInf
  · refine ⟨lpNorm g 2 (μ : Measure (Space d)), lpNorm_nonneg, ?_⟩
    exact (measure_above_aeBound (μ:=volume)
      (.of_forall (norm_extension_le hg))).le.trans bot_le
  intro a ha
  by_contra! h
  apply ht.not_ge
  refine (measure_mono ?_).trans ha.2
  intro x hx
  exact h.trans_le (ball_test μ y x r hr (by simpa only [mem_closedBall, dist_zero_right] using hx))

def WeakEstimate (μ : ProbabilityMeasure (Space d)) (p K : ℝ) : Prop :=
  ∀ g : Space d → ℂ, MemLp g 2 (μ : Measure (Space d)) → ∀ t : ℝ, 0 < t →
    t ^ (1/p) * rearr volume (extension μ g) t ≤ K * lpNorm g 2 (μ : Measure (Space d))

private theorem algebra_mass {m L u K : ℝ} (hL : L ^ 2 = m) (hu : 0 < u)
    (h : u * (m / 2) ≤ K * L) : m ≤ (2 * K)^2 / u^2 := by
  have hm : 0 ≤ m := hL ▸ sq_nonneg L
  rcases hm.eq_or_lt with h0|hp
  · rw [← h0]; positivity
  have h2 := pow_le_pow_left₀ (show 0 ≤ u * (m/2) by positivity) h 2
  rw [mul_pow K L, hL] at h2
  apply (le_div_iff₀ (by positivity : 0 < u^2)).mpr
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [h2]

theorem ball_of_weak {p K : ℝ} (h : WeakEstimate μ p K) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ y : Space d,
      (μ : Measure (Space d)) (closedBall y r) ≤ ENNReal.ofReal (C * r ^ (2*d/p)) := by
  obtain ⟨c,hc,ht⟩ := frequency_volume d
  refine ⟨(2*K)^2 / (c^(1/p))^2 + 1, by positivity, ?_⟩
  intro r hr y
  let t := c * (r^d)⁻¹
  have htp : 0 < t := by unfold t; positivity
  have hs := h _ (indicator_one_mem μ (s:=closedBall y r) measurableSet_closedBall) t htp
  have hh := algebra_mass (lpNorm_indicator_one_sq μ (s:=closedBall y r) measurableSet_closedBall)
    (show 0 < t^(1/p) by positivity)
    ((mul_le_mul_of_nonneg_left (ball_quantile hr (ht r hr) y) (by positivity)).trans hs)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure (Space d)) (closedBall y r))]
  apply ENNReal.ofReal_le_ofReal
  refine hh.trans ?_
  have heq : (2*K)^2 / (t^(1/p))^2 = (2*K)^2 / (c^(1/p))^2 * r^(2*d/p) := by
    unfold t
    rw [Real.mul_rpow hc.le (by positivity), Real.inv_rpow (by positivity), mul_pow _ (_⁻¹),
      inv_pow, ← div_div, div_inv_eq_mul]
    congr 1
    rw [← Real.rpow_natCast_mul hr.le, ← Real.rpow_mul_natCast hr.le]
    congr 1
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem growth_of_weak {p K : ℝ} (h : WeakEstimate μ p K) :
    BallGrowth (μ : Measure (Space d)) (2*d/p) := by
  obtain ⟨C,hC,hb⟩ := ball_of_weak h
  intro b _ hb'
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with r hr hr' y
  exact (hb r hr y).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
       (show 0 < r from hr) (show r < 1 from hr').le hb'.le) hC.le))
end Lorentz
