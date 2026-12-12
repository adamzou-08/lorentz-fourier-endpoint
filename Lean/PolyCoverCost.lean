import CoverCost
import PolyEnergy

/-!
# Necessary covering cost with the linear weight

The Gaussian test works with any square-sum weight having a summable
left-hand energy bound. With the linear weight it forces an overhead
strictly larger than the third power of the dyadic level whenever that
overhead is expressed as a single power.
-/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
namespace Lorentz
open Lorentz.Norm Rearr Geom Gaussian
variable {d : ℕ} {α U C β : ℝ} {W : ℕ → ℝ}

/-- The local version needs only summability of the upper estimate using the L² component. -/
theorem Gaussian.partial_sum_weighted {Q : Set (Space d)} [IsFiniteMeasure (volume.restrict Q)]
    {F : Space d → ℂ} (ha : 0 < α) (had : α < d)
    (hsum : Summable (fun k => scaleCoeff W (2*d/α) k * leftCoeff k))
    (hF : MemLp F 2 (volume.restrict Q)) (n : ℕ) :
    (∑ j ∈ Finset.range n, (2:ℝ)^(α*j) * W (d*j)^2 * (((2:ℝ)^j)^d)⁻¹ *
      (∫ x in Q, weight (2^j) x * ‖F x‖ ^ 2)) ≤
        2 * Xsq (volume.restrict Q) (ENNReal.ofReal (2*(2*d/α))) leftCoeff
          (rightCoeff (ENNReal.ofReal (2*(2*d/α)))) (scaleCoeff W (2*d/α)) F := by
  let p := 2*(d:ℝ)/α
  have hp : 2 < p := (lt_div_iff₀ ha).mpr (by linarith)
  let r := ENNReal.ofReal (2*p)
  have hd : 0 < d := by exact_mod_cast ha.trans had
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff r k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff W p k := sq_nonneg _
  have ht := Xsq_summable (r := r) hu hv hw hsum hF
  have hs := ht.sum_le_tsum ((Finset.range n).image (fun j => d*j))
    (fun k _ => mul_nonneg (hw k) (Dsq_nonneg (hu k) (hv k) hF))
  rw [Finset.sum_image (fun i _ j _ h => Nat.mul_left_cancel hd h)] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcoeff : (2:ℝ)^(α*j) * W (d*j)^2 = scaleCoeff W p (d*j) := by
    have hd' : (0:ℝ) < d := ha.trans had
    unfold scaleCoeff p
    rw [mul_pow, mul_comm _ (W _ ^ 2), ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ 2)]
    congr 2
    push_cast
    field_simp
  rw [hcoeff, mul_assoc, mul_left_comm (2:ℝ) (scaleCoeff _ _ _)]
  exact mul_le_mul_of_nonneg_left (dyadic_integral hp hF j) (hw _)

/-- One fixed input suffices for the necessary covering estimate. -/
theorem gaussian_upperP (ha : 0 < α) (had : α < d) (ν : ProbabilityMeasure (Space d))
    (h : UniformEstimateP (ν : Measure (Space d)) (2*d/α) U) :
    Summable (fun j : ℕ => (2:ℝ)^(α*j) * linWeight (d*j)^2 * (((2:ℝ)^j)^d)⁻¹ *
      (∫ x : Space d, Real.exp (-Real.pi * ‖x‖^2 / ((2:ℝ)^j)^2) *
        ‖extension (ν : Measure (Space d)) (fun _ => 1) x‖^2)) := by
  let g := fun _ : Space d => (1:ℂ)
  have hg : MemLp g 2 (ν : Measure (Space d)) := memLp_const _
  have hp : 2 < 2*(d:ℝ)/α := (lt_div_iff₀ ha).mpr (by linarith)
  let Q (i : ℕ) := closedBall (0 : Space d) i
  let T (j i : ℕ) := (2:ℝ)^(α*j) * linWeight (d*j)^2 * (((2:ℝ)^j)^d)⁻¹ *
    (∫ x in Q i, weight (2^j) x * ‖extension ν g x‖ ^ 2)
  refine summable_of_sum_range_le (c:=2 * (U * lpNorm g 2 (ν : Measure (Space d)) ^ 2))
    (fun j => mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)) ?_
  intro n
  refine le_of_tendsto (tendsto_finsetSum (f := T) (x := atTop) (Finset.range n) ?_) ?_
  · intro j _
    exact (tendsto_balls (by positivity : 0 < (2:ℝ)^j) (extension_continuous hg)
      (norm_extension_le hg)).const_mul _
  · apply Eventually.of_forall
    intro i
    have hb : Bornology.IsBounded (Q i) := isBounded_closedBall
    let _ : IsFiniteMeasure (volume.restrict (Q i)) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    exact (partial_sum_weighted ha had (lin_weight_summable hp) (extension_local_mem hg hb) n).trans
      (mul_le_mul_of_nonneg_left (h _ measurableSet_closedBall hb g hg) zero_le_two)

/-- Equation (20) for the linear weight. -/
theorem cover_costP (ha : 0 < α) (had : α < d) (ν : ProbabilityMeasure (Space d))
    (hS : IsCompact (ν : Measure (Space d)).support)
    (h : UniformEstimateP (ν : Measure (Space d)) (2*d/α) U) :
    Summable (fun j : ℕ => (2:ℝ)^(α*j) * linWeight (d*j)^2 /
      coverCount (ν : Measure (Space d)).support (radius j)) :=
  cover_cost_of_gaussian ν hS (fun _ => by positivity) (gaussian_upperP ha had ν h)

theorem cover_cost_betaP (ha : 0 < α) (had : α < d) (ν : ProbabilityMeasure (Space d))
    (hS : IsCompact (ν : Measure (Space d)).support)
    (h : UniformEstimateP (ν : Measure (Space d)) (2*d/α) U)
    (hcov : ∀ᶠ j : ℕ in atTop, coverCount (ν : Measure (Space d)).support (radius j) ≤
      C * (2:ℝ)^(α*j) * linWeight (d*j)^2 * ((j:ℝ)+1)^β) : 1 < β := by
  refine cover_cost_exponent hS (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
    (cover_costP ha had ν hS h) (C:=C) ?_
  filter_upwards [hcov] with j hj
  rwa [← mul_assoc C]

/-- For a pure power correction, two powers are already spent on the linear weight. -/
theorem cover_cost_powerP (ha : 0 < α) (had : α < d) (ν : ProbabilityMeasure (Space d))
    (hS : IsCompact (ν : Measure (Space d)).support)
    (h : UniformEstimateP (ν : Measure (Space d)) (2*d/α) U) (hC : 0 ≤ C)
    (hcov : ∀ᶠ j : ℕ in atTop, coverCount (ν : Measure (Space d)).support (radius j) ≤
      C * (2:ℝ)^(α*j) * ((j:ℝ)+1)^β) : 3 < β := by
  suffices 1 < β - 2 by linarith
  refine cover_cost_betaP ha had ν hS h (C:=C) ?_
  filter_upwards [hcov] with j hj
  have hd : 1 ≤ d := by exact_mod_cast (ha.trans had : (0:ℝ) < d)
  have hw : (j:ℝ)+1 ≤ linWeight (d*j) := by
    rw [linWeight, add_comm]
    exact add_le_add le_rfl (Nat.cast_le.mpr (le_mul_of_one_le_left (Nat.zero_le j) hd))
  refine hj.trans ?_
  rw [mul_assoc (C * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ((j:ℝ)+1)^β = ((j:ℝ)+1)^2 * ((j:ℝ)+1)^(β-2) := by
      rw [← Real.rpow_two, ← Real.rpow_add (by positivity : 0 < (j:ℝ)+1)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2) (by positivity)

end Lorentz
