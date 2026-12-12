import PairStage
import DimDyadic
import SmoothConvolution
/-! Frequency estimates for a single smoothing step. The finite-grid error
is only required up to the squared inverse smoothing scale. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Rearr Net Geom Filter Topology
open Lorentz.Smooth (IsSmoothing phase_addNoise)
variable {d j l m n : ℕ} {α K C h : ℝ}
  {σ ν ρ : ProbabilityMeasure (Space d)}

theorem freq_norm_le (μ : Measure (Space d)) [IsProbabilityMeasure μ] (x : Space d) :
    ‖freq μ x‖ ≤ 1 := by
  have hb : ∀ᵐ ξ ∂μ, ‖phase x ξ‖ ≤ 1 := .of_forall fun ξ => (norm_phase x ξ).le
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by rw [probReal_univ,mul_one])

theorem freq_smooth (hs : IsSmoothing ρ σ ν h) (x : Space d) :
    freq (ν : Measure (Space d)) x =
      freq (ρ : Measure (Space d)) x * freq (σ : Measure (Space d)) (h • x) := by
  unfold freq
  rw [hs.fubini (freq_integrable _ _)]
  simp_rw [phase_addNoise, integral_const_mul, integral_mul_const]

theorem freq_start (hs : IsSmoothing ⟨Measure.dirac 0, inferInstance⟩ σ ν 1)
    (x : Space d) :
    freq (ν : Measure (Space d)) x = freq (σ : Measure (Space d)) x := by
  rw [freq_smooth hs, one_smul]
  change freq (Measure.dirac 0) x * _ = _
  simp [freq, phase]

theorem freq_tendsto {μ : ℕ → ProbabilityMeasure (Space d)}
    (ht : Tendsto μ atTop (𝓝 ν)) (x : Space d) :
    Tendsto (fun k => freq (μ k : Measure (Space d)) x) atTop
      (𝓝 (freq (ν : Measure (Space d)) x)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht (phaseBC x)

theorem large_scaled {x : Space d} (hx : stageFreq j < ‖x‖) :
    (2:ℝ)^(j+1) ≤ 1 + Geom.radius (j+1) * ‖x‖ := by
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  rw [Geom.radius, one_div, inv_pow, le_inv_mul_iff₀ (by positivity)]
  rw [stageFreq, Nat.mul_comm, pow_mul, sq] at hx
  exact hx.le

/-- Extend the local estimate at the expense of l extra powers of the
Fourier transform of the smoothing measure. -/
theorem freq_error_growth {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (ha : 0 < α) (hn : 0 < n) (hK : 0 < K)
    (hl : 1 / K ≤ ((2:ℝ)^(j+1)) ^ l * stageA d α j)
    {s : Sample n (Space d)} (hs : FourierGood μ (stageFreq j) (stageC d α 2 * stageA d α j) s)
    (x : Space d) :
    ‖freq (empirical s) x - freq μ x‖ ≤
      (stageC d α 2 + 2*K) * stageA d α j * (1 + Geom.radius (j+1) * ‖x‖)^l := by
  have hc := zero_lt_one.trans_le (stageC_ge_one d ha (by norm_num : (0:ℝ)<2))
  have hp := stageA_pos ha d j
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
  have b : 0 ≤ stageC d α 2 * stageA d α j * ((2:ℝ)^(j+1))^l := by positivity
  linarith only [hh,b]

theorem freq_damped {μ : Measure (Space d)} [IsProbabilityMeasure μ]
    (ha : 0 < α) (hn : 0 < n) (hK : 0 < K)
    (hl : 1 / K ≤ ((2:ℝ)^(j+1)) ^ l * stageA d α j)
    (hσ : ∀ y : Space d, ‖freq (σ : Measure (Space d)) y‖ * (1 + ‖y‖)^(m+l) ≤ C)
    {s : Sample n (Space d)} (hs : FourierGood μ (stageFreq j) (stageC d α 2 * stageA d α j) s)
    (x : Space d) :
    ‖freq (empirical s) x - freq μ x‖ *
        ‖freq (σ : Measure (Space d)) (Geom.radius (j+1) • x)‖ ≤
      ((stageC d α 2 + 2*K)*C) *
        (stageA d α j * ((1 + Geom.radius (j+1)*‖x‖)^m)⁻¹) := by
  have hc := zero_lt_one.trans_le (stageC_ge_one d ha (by norm_num : (0:ℝ)<2))
  have hp := stageA_pos ha d j
  have hr := Geom.radius_pos (j+1)
  have h := hσ (Geom.radius (j+1) • x)
  rw [norm_smul, Real.norm_of_nonneg hr.le, pow_add] at h
  let D := stageC d α 2 + 2*K
  let W := 1 + Geom.radius (j+1)*‖x‖
  let F := ‖freq (σ : Measure (Space d)) (Geom.radius (j+1) • x)‖
  have hw : 0 < W := by unfold W; positivity
  rw [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ D * stageA d α j * W^l * F * W^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (freq_error_growth ha hn hK hl hs x) (norm_nonneg _)) (by positivity)
    _ = D * stageA d α j * (F * (W^m * W^l)) := by ring
    _ ≤ D * stageA d α j * C := mul_le_mul_of_nonneg_left h (by unfold D; positivity)
    _ = _ := by unfold D; ring

#print axioms freq_smooth
#print axioms freq_damped
end
end Lorentz.Pair
