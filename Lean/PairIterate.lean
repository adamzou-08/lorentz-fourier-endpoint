import PairDamped
/-! Accumulated Fourier error and transfer of stage bounds to any weak limit. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Rearr Net Geom Filter Topology
open Lorentz.Smooth (IsSmoothing)

variable {d m l : ℕ} {α K C : ℝ} {σ μ : ProbabilityMeasure (Space d)}
    {ν : ℕ → ProbabilityMeasure (Space d)} {φ : ℕ → ℕ}

def FourierSteps (ν : ℕ → ProbabilityMeasure (Space d))
    (σ : ProbabilityMeasure (Space d)) (α : ℝ) : Prop :=
  ∀ j : ℕ, ∃ x : Fin (stageN d α j) → Space d,
    FourierGood (ν j : Measure (Space d)) (stageFreq j) (stageC d α 2 * stageA d α j) x ∧
      ∃ ρ : ProbabilityMeasure (Space d), (ρ : Measure (Space d)) = empirical x ∧
        IsSmoothing ρ σ (ν (j+1)) (Geom.radius (j+1))

def Rapid (σ : ProbabilityMeasure (Space d)) : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y : Space d,
    ‖freq (σ : Measure (Space d)) y‖ * (1 + ‖y‖)^m ≤ C

/-- No upper restriction on frequency is needed on each dyadic tail. -/
def FourierDecay (μ : ProbabilityMeasure (Space d)) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ x : Space d, (2:ℝ)^j ≤ ‖x‖ →
    ‖freq (μ : Measure (Space d)) (-x)‖ ≤
      C * ((2:ℝ)^(-(α*(j:ℝ)/2)) * (expWeight (d*j))⁻¹ * (((j:ℝ)+1)^3)⁻¹)

lemma abs_prod {a b c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖a*c‖ ≤ ‖b‖ + ‖a-b‖*‖c‖ := by
  rw [norm_mul]
  have h : ‖a‖ ≤ ‖b‖ + ‖a-b‖ := by
    calc
      _ = ‖b + (a-b)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg c)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hc) le_rfl

theorem freq_incr (ha : 0 < α) (hK : 0 < K)
    (hl : ∀ j, 1 / K ≤ ((2:ℝ)^(j+1)) ^ l * stageA d α j)
    (hσ : ∀ y : Space d, ‖freq (σ : Measure (Space d)) y‖ * (1 + ‖y‖)^(m+l) ≤ C)
    (hs : FourierSteps ν σ α) (x : Space d) (j : ℕ) :
    ‖freq (ν (j+1) : Measure (Space d)) x‖ ≤
      ‖freq (ν j : Measure (Space d)) x‖ + ((stageC d α 2 + 2*K)*C) *
        (stageA d α j * ((1 + Geom.radius (j+1)*‖x‖)^m)⁻¹) := by
  obtain ⟨s,hgood,ρ,hρ,hsm⟩ := hs j
  rw [freq_smooth hsm, hρ]
  exact (abs_prod (freq_norm_le _ _)).trans
    (add_le_add le_rfl (freq_damped ha (stage_sample_pos ha d j) hK (hl j) hσ hgood x))

theorem freq_finite_sum (ha : 0 < α) (hK : 0 < K)
    (hl : ∀ j, 1 / K ≤ ((2:ℝ)^(j+1)) ^ l * stageA d α j)
    (hσ : Rapid σ) (h0 : IsSmoothing ⟨Measure.dirac 0, inferInstance⟩ σ (ν 0) 1)
    (hs : FourierSteps ν σ α) (m : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (x : Space d) (n : ℕ), ‖freq (ν n : Measure (Space d)) x‖ ≤
      L * (((1 + ‖x‖)^m)⁻¹ +
        ∑ j ∈ Finset.range n, stageA d α j * ((1 + Geom.radius (j+1)*‖x‖)^m)⁻¹) := by
  obtain ⟨D,hD,hd⟩ := hσ m
  obtain ⟨C,_,hc⟩ := hσ (m+l)
  let L := max D ((stageC d α 2 + 2*K)*C)
  have hL : D ≤ L := le_max_left _ _
  have he : (stageC d α 2 + 2*K)*C ≤ L := le_max_right _ _
  refine ⟨L,hD.trans_le hL, fun x n => ?_⟩
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, add_zero, freq_start h0,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (hd x).trans hL
  | succ j ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add L (_+_)]
    have hp := stageA_pos ha d j
    have hr := Geom.radius_pos (j+1)
    exact (freq_incr ha hK hl hc hs x j).trans
      (add_le_add ih (mul_le_mul_of_nonneg_right he (by positivity)))

theorem decay_from_sum (ha : 0 < α) (hK : 0 < K)
    (hl : ∀ j, 1 / K ≤ ((2:ℝ)^(j+1)) ^ l * stageA d α j)
    (hC : 0 < C)
    (hb : ∀ (i n : ℕ) (t : ℝ), (2:ℝ)^i ≤ t →
        ((1+t)^m)⁻¹ + ∑ j ∈ Finset.range n,
          stageA d α j * ((1 + Geom.radius (j+1) * t)^m)⁻¹ ≤ C * stageA d α i)
    (hσ : Rapid σ) (h0 : IsSmoothing ⟨Measure.dirac 0, inferInstance⟩ σ (ν 0) 1)
    (hs : FourierSteps ν σ α) (ht : Tendsto (ν ∘ φ) atTop (𝓝 μ)) :
    FourierDecay μ α := by
  obtain ⟨L,hL,hb'⟩ := freq_finite_sum ha hK hl hσ h0 hs m
  refine ⟨L*C, by positivity, ?_⟩
  rintro (_|i) hi x hx
  · omega
  have ht' : (2:ℝ)^i ≤ ‖-x‖ := by
    rw [norm_neg]
    exact (pow_le_pow_right₀ one_le_two (Nat.le_succ i)).trans hx
  apply le_of_tendsto (freq_tendsto ht (-x)).norm
  refine .of_forall fun k => ?_
  have hh := (hb' (-x) (φ k)).trans (mul_le_mul_of_nonneg_left
    (hb i (φ k) _ ht') hL.le)
  rw [← mul_assoc, stageA_eq, stageD, stageJ] at hh
  simpa only [Function.comp_apply, Nat.cast_succ, show (i:ℝ)+1+1 = (i:ℝ)+2 by ring] using hh

#print axioms decay_from_sum
end
end Lorentz.Pair
