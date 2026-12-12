import WeakBall
import GlobalEnergy
import DimDyadic
import RearrVolume

open MeasureTheory Filter Metric Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
open Lorentz.Geom

variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {p K α : ℝ}

/-- A single dyadic rearrangement test for a closed ball. No sign assumption on K. -/
theorem ball_scale_mass (h : Weighted μ expWeight p K) {r : ℝ} (hr : 0 < r) (k : ℕ)
    (ht : ENNReal.ofReal ((2:ℝ)^k) < volume (closedBall (0 : Space d) (16*r)⁻¹))
    (y : Space d) :
    scaleCoeff expWeight p k * (μ : Measure (Space d)).real (closedBall y r) ≤ 4*K^2 := by
  let g := (closedBall y r).indicator (fun _ => (1:ℂ))
  let m := (μ : Measure (Space d)).real (closedBall y r)
  have hm : 0 ≤ m := measureReal_nonneg
  rcases hm.eq_or_lt with hz|hmpos
  · change scaleCoeff _ _ _ * m ≤ _
    rw [← hz, mul_zero]
    positivity
  let a := rearr volume (extension μ g) ((2:ℝ)^k)
  have had : m/2 ≤ a := ball_quantile hr ht y
  have hs : (expWeight k * ((2:ℝ)^k)^(1/p) * a)^2 ≤ (K * lpNorm g 2 (μ : Measure (Space d)))^2 := by
    refine le_trans ?_ (h g (indicator_one_mem μ measurableSet_closedBall) (k+1))
    exact Finset.single_le_sum (f := fun i =>
      (expWeight i * ((2:ℝ)^i)^(1/p) * rearr volume (extension μ g) (2^i))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hg : lpNorm g 2 (μ : Measure (Space d)) ^ 2 = m :=
    lpNorm_indicator_one_sq μ measurableSet_closedBall
  rw [mul_pow _ a, mul_pow K, hg] at hs
  have hsq := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) had 2)
    (sq_nonneg _)).trans hs
  change scaleCoeff expWeight p k * (m/2)^2 ≤ K^2 * m at hsq
  change scaleCoeff expWeight p k * m ≤ _
  apply (mul_le_mul_iff_left₀ hmpos).mp
  linarith only [hsq]

theorem dyadicMass_of_weighted (hd : 1 ≤ d) (h : Weighted μ expWeight p K) :
    DyadicMass (μ : Measure (Space d)) (2*d/p)
      (fun j => Real.exp (Real.sqrt ((d:ℝ)*j))) := by
  obtain ⟨c,hc,ht⟩ := frequency_volume d
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (1/c) (show (1:ℝ)<2 by norm_num)
  let C := scaleCoeff expWeight p L * (4*K^2) + 1
  have hL0 : 0 ≤ scaleCoeff expWeight p L := sq_nonneg _
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop L] with j hj y
  let n := d*j
  let k := n-L
  have hnk : n = L+k := (Nat.add_sub_of_le (hj.trans
    (le_mul_of_one_le_left (Nat.zero_le j) hd))).symm
  have ht' : ENNReal.ofReal ((2:ℝ)^k) <
      volume (closedBall (0:Space d) (16*radius j)⁻¹) := by
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) (ht _ (radius_pos j))
    have heq : (radius j ^ d)⁻¹ = (2:ℝ)^n := by
      unfold radius n
      rw [one_div, ← pow_mul, inv_pow, inv_inv, mul_comm j d]
    rw [heq, hnk, pow_add, ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity) ((div_lt_iff₀' hc).mp hL).le
  let m := (μ : Measure (Space d)).real (closedBall y (radius j))
  have hm : 0 ≤ m := measureReal_nonneg
  have hmk := ball_scale_mass h (radius_pos j) k ht' y
  have hmC : scaleCoeff expWeight p n * m ≤ C := by
    rw [hnk]
    refine (mul_le_mul_of_nonneg_right
      (scaleCoeff_add_le (fun k => (expWeight_pos k).le) expWeight_add_le p L k) hm).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hmk hL0).trans (le_add_of_nonneg_right zero_le_one)
  have hcoeff : scaleCoeff expWeight p n =
      Real.exp (Real.sqrt ((d:ℝ)*j))^2 * (2:ℝ)^((2*d/p)*(j:ℝ)) := by
    unfold scaleCoeff expWeight n
    rw [mul_pow, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Nat.cast_ofNat, Nat.cast_mul]
    congr 2
    ring
  rw [hcoeff] at hmC
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ : Measure (Space d)) (closedBall y (radius j)))]
  apply ENNReal.ofReal_le_ofReal
  change m ≤ C * (2:ℝ)^(-((2*d/p)*(j:ℝ))) / Real.exp (Real.sqrt ((d:ℝ)*j))^2
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_div,
    le_div_iff₀ (by positivity), mul_comm ((2:ℝ)^_), mul_comm m]
  exact hmC

theorem dyadicMass_endpoint (hd : 1 ≤ d) (ha : 0 < α)
    (h : Weighted μ expWeight (2*d/α) K) :
    DyadicMass (μ : Measure (Space d)) α
      (fun j => Real.exp (Real.sqrt ((d:ℝ)*j))) := by
  have h0 : (0:ℝ)<d := by exact_mod_cast (show 0<d from hd)
  have hc := dyadicMass_of_weighted hd h
  rwa [show (2:ℝ)*d/(2*d/α)=α by field_simp] at hc

end Lorentz.Rearr
