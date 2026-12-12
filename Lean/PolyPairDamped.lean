import PolyPairScale
import PairDamped
/-! Frequency estimates for a single smoothing step. The finite-grid error
is only required up to the squared inverse smoothing scale. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Rearr Net Geom Filter Topology
open Lorentz.Smooth (IsSmoothing phase_addNoise)
variable {d j l m n : ℕ} {α K C h : ℝ}
  {σ ν ρ : ProbabilityMeasure (Space d)}

/-- Extend the local estimate at the expense of l extra powers of the
Fourier transform of the smoothing measure. -/
theorem freq_error_growthP {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (ha : 0 < α) (hn : 0 < n) (hK : 0 < K)
    (hl : 1 / K ≤ ((2:ℝ)^(j+1)) ^ l * stageAP d α j)
    {s : Sample n (Space d)} (hs : FourierGood μ (stageFreq j) (stageCP d α 2 * stageAP d α j) s)
    (x : Space d) :
    ‖freq (empirical s) x - freq μ x‖ ≤
      (stageCP d α 2 + 2*K) * stageAP d α j * (1 + Geom.radius (j+1) * ‖x‖)^l := by
  have hc := zero_lt_one.trans_le (stageC_ge_oneP d ha (by norm_num : (0:ℝ)<2))
  have hp := stageA_posP ha d j
  have hr := Geom.radius_pos (j+1)
  have hw : 1 ≤ (1 + Geom.radius (j+1) * ‖x‖)^l :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  by_cases hx : ‖x‖ ≤ stageFreq j
  · exact (hs.2 x hx).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hp.le).trans
        (le_mul_of_one_le_right (by positivity) hw))
  let _ := empirical_prob hn s
  have hadd : ‖freq (empirical s) x - freq μ x‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (freq_norm_le _ _) (freq_norm_le _ _)).trans_eq (by norm_num))
  have hh := (div_le_iff₀ hK).mp hl
  refine hadd.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (large_scaled (lt_of_not_ge hx)) l) (by positivity)))
  have b : 0 ≤ stageCP d α 2 * stageAP d α j * ((2:ℝ)^(j+1))^l := by positivity
  linarith only [hh,b]

theorem freq_dampedP {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (ha : 0 < α) (hn : 0 < n) (hK : 0 < K)
    (hl : 1 / K ≤ ((2:ℝ)^(j+1)) ^ l * stageAP d α j)
    (hσ : ∀ y : Space d, ‖freq (σ : Measure (Space d)) y‖ * (1 + ‖y‖)^(m+l) ≤ C)
    {s : Sample n (Space d)} (hs : FourierGood μ (stageFreq j) (stageCP d α 2 * stageAP d α j) s)
    (x : Space d) :
    ‖freq (empirical s) x - freq μ x‖ *
        ‖freq (σ : Measure (Space d)) (Geom.radius (j+1) • x)‖ ≤
      ((stageCP d α 2 + 2*K)*C) *
        (stageAP d α j * ((1 + Geom.radius (j+1)*‖x‖)^m)⁻¹) := by
  have hc := zero_lt_one.trans_le (stageC_ge_oneP d ha (by norm_num : (0:ℝ)<2))
  have hp := stageA_posP ha d j
  have hr := Geom.radius_pos (j+1)
  have h := hσ (Geom.radius (j+1) • x)
  rw [norm_smul, Real.norm_of_nonneg hr.le, pow_add] at h
  let D := stageCP d α 2 + 2*K
  let W := 1 + Geom.radius (j+1)*‖x‖
  let F := ‖freq (σ : Measure (Space d)) (Geom.radius (j+1) • x)‖
  have hw : 0 < W := by unfold W; positivity
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ D * stageAP d α j * W^l * F * W^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (freq_error_growthP ha hn hK hl hs x) (norm_nonneg _)) (by positivity)
    _ = D * stageAP d α j * (F * (W^m * W^l)) := by ring
    _ ≤ D * stageAP d α j * C := mul_le_mul_of_nonneg_left h (by unfold D; positivity)
    _ = _ := by unfold D; ring

#print axioms freq_dampedP
end
end Lorentz.Pair
