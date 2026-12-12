import GaussLower
import GaussTransform
import GaussianUpper
import Mathlib.Analysis.PSeries

/-!
# Necessary covering cost

The Gaussian identity and the diagonal-block estimate turn the series
of weighted Gaussian averages into a summable reciprocal covering cost.
The comparison with the p-series uses an eventual upper bound, so finitely
many coarse scales have no bearing on the conclusion.
-/

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
noncomputable section
namespace Lorentz
open Geom Rearr

variable {d : ℕ} {α U C β : ℝ}

theorem cover_cost_of_gaussian (ν : ProbabilityMeasure (Space d))
    (hS : IsCompact (ν : Measure (Space d)).support)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (h : Summable (fun j : ℕ => a j * (((2:ℝ)^j)^d)⁻¹ *
      (∫ x : Space d, Real.exp (-Real.pi * ‖x‖^2 / ((2:ℝ)^j)^2) *
        ‖extension (ν : Measure (Space d)) (fun _ => 1) x‖^2))) :
    Summable (fun j : ℕ => a j / coverCount (ν : Measure (Space d)).support (radius j)) := by
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (ha j) (Nat.cast_nonneg _))
    (fun j => ?_) (h.div_const (Real.exp (-4 * Real.pi)))
  have hR : 0 < (2:ℝ)^j := by positivity
  rw [le_div_iff₀ (Real.exp_pos _), mul_assoc (a j), gauss_transform ν hR,
    show radius j = 1 / (2:ℝ)^j by rw [radius, one_div, inv_pow, one_div]]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (gaussian_lower ν hS hR) (ha j))

theorem compact_coverCount_pos {X : Type*} [MetricSpace X] {F : Set X} {r : ℝ}
    (hF : IsCompact F) (hne : F.Nonempty) (hr : 0 < r) :
    0 < coverCount F r := by
  obtain ⟨s,hs,he⟩ := least_cover_exists hr.le (compact_external_ne_top hF hr)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy,_⟩ := mem_iUnion₂.mp (hs hx)
  rw [← he]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨y,hy⟩)

/-- Even an eventual bound by C times the numerator times (j+1)^β forces β > 1. -/
theorem cover_cost_exponent {X : Type*} [MetricSpace X] {F : Set X}
    (hF : IsCompact F) (hne : F.Nonempty) {a : ℕ → ℝ}
    (hsum : Summable (fun j : ℕ => a j / coverCount F (radius j)))
    (hcov : ∀ᶠ j : ℕ in atTop, coverCount F (radius j) ≤ C * a j * ((j:ℝ)+1)^β) :
    1 < β := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hcov
  apply Real.summable_nat_rpow_inv.mp
  apply (summable_nat_add_iff 1).mp
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun j => by positivity)
    (fun j => ?_) ((summable_nat_add_iff N).mpr (hsum.mul_left C))
  let i := j + N
  have hi : N ≤ i := Nat.le_add_left _ _
  change (((i+1:ℕ):ℝ)^β)⁻¹ ≤ C * (a i / coverCount F (radius i))
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, ← one_div,
    div_le_div_iff₀ (by positivity) (compact_coverCount_pos hF hne (radius_pos i)), one_mul]
  exact hN i hi

/-- Equation (20) for the exponential square-root weight. -/
theorem cover_cost (ha : 0 < α) (had : α < d) (ν : ProbabilityMeasure (Space d))
    (hS : IsCompact (ν : Measure (Space d)).support)
    (h : UniformEstimate (ν : Measure (Space d)) (2*d/α) U) :
    Summable (fun j : ℕ => (2:ℝ)^(α*j) * expWeight (d*j)^2 /
      coverCount (ν : Measure (Space d)).support (radius j)) :=
  cover_cost_of_gaussian ν hS (fun _ => by positivity) (gaussian_upper ha had ν h)

theorem cover_cost_beta (ha : 0 < α) (had : α < d) (ν : ProbabilityMeasure (Space d))
    (hS : IsCompact (ν : Measure (Space d)).support)
    (h : UniformEstimate (ν : Measure (Space d)) (2*d/α) U)
    (hcov : ∀ᶠ j : ℕ in atTop, coverCount (ν : Measure (Space d)).support (radius j) ≤
      C * (2:ℝ)^(α*j) * expWeight (d*j)^2 * ((j:ℝ)+1)^β) : 1 < β := by
  refine cover_cost_exponent hS (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
    (cover_cost ha had ν hS h) (C:=C) ?_
  filter_upwards [hcov] with j hj
  rwa [← mul_assoc C]

end Lorentz
