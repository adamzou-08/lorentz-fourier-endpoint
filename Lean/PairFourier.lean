import PairGrid
import PairComplex
/-! Uniform Fourier approximation by the iid empirical law on a ball,
with an explicit grid cost and no independent-event assumption. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Finset Lorentz.Net Real Filter
variable {d n : ℕ} {B a R : ℝ}

def freq (μ : Measure (Space d)) (x : Space d) : ℂ := ∫ ξ, phase x ξ ∂μ

theorem freq_integrable (μ : Measure (Space d)) [IsProbabilityMeasure μ] (x : Space d) :
    Integrable (phase x) μ :=
  Integrable.of_bound (continuous_phase x).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ => (norm_phase x ξ).le)

theorem freq_lip (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hb : ∀ᵐ ξ ∂μ, ‖ξ‖ ≤ B) (x y : Space d) :
    ‖freq μ x - freq μ y‖ ≤ 2*π*‖x-y‖*B := by
  unfold freq
  rw [← integral_sub (freq_integrable μ _) (freq_integrable μ _)]
  have h : ∀ᵐ ξ ∂μ, ‖phase x ξ - phase y ξ‖ ≤ 2*π*‖x-y‖*B :=
    hb.mono (fun ξ hξ => (phase_diff x y ξ).trans
      (mul_le_mul_of_nonneg_left hξ (by positivity)))
  exact (norm_integral_le_of_norm_le_const h).trans_eq (by rw [probReal_univ,mul_one])

theorem empirical_ae {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (x : Sample n Ω) {p : Ω → Prop} (h : ∀ i, p (x i)) :
    ∀ᵐ ξ ∂empirical x, p ξ := by
  unfold empirical
  apply Measure.ae_smul_measure
  rw [ae_finsetSum_measure_iff]
  intro i _
  rw [ae_dirac_eq]
  exact h i

theorem sample_support (μ : Measure (Space d)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ x ∂iid n μ, ∀ i, x i ∈ μ.support := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae
    (show ∀ᵐ ξ ∂μ, ξ ∈ μ.support from μ.support_mem_ae)

def FourierGood (μ : Measure (Space d)) (R a : ℝ) (x : Sample n (Space d)) : Prop :=
  (∀ i, x i ∈ μ.support) ∧
    ∀ t : Space d, ‖t‖ ≤ R → ‖freq (empirical x) t - freq μ t‖ ≤ a

def gridCost (d : ℕ) (B R a : ℝ) : ℝ := (16*π*B*(d+1:ℝ)*R/a+1)^d

theorem fourier_failure (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hμ : ∀ ξ ∈ μ.support, ‖ξ‖ ≤ B)
    (hn : 0 < n) (hB : 0 < B) (hR : 0 < R) (ha : 0 < a) :
    (iid n μ).real {x | ¬ FourierGood μ R a x} ≤
      gridCost d B R a * (4*exp (-(n:ℝ)*a^2/32)) := by
  let e := a/(8*π*B*(d+1:ℝ))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨T,hT,hcov⟩ := frequency_grid hR he d
  have hg : (T.card:ℝ) ≤ gridCost d B R a := by
    refine hT.trans_eq ?_
    unfold gridCost e
    congr 2
    field_simp
    ring
  have hc := finite_error μ hn T (fun t => phase t)
    (fun t => (continuous_phase t).measurable) (fun t ξ => (norm_phase t ξ).le) (half_pos ha)
  rw [show -(n:ℝ)*(a/2)^2/8 = -(n:ℝ)*a^2/32 by ring] at hc
  refine le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_right hg (by positivity)))
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [sample_support μ n] with x hx
  intro hbad
  by_contra hgood
  apply hbad
  refine ⟨hx, ?_⟩
  intro t ht
  obtain ⟨y,hy,hd⟩ := hcov t ht
  have hmid : ‖freq (empirical x) y - freq μ y‖ ≤ a/2 :=
    le_of_not_gt fun hh => hgood ⟨y,hy,hh⟩
  have hz : 2*π*‖t-y‖*B ≤ a/4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (by positivity : 0 ≤ 2*π)) hB.le).trans_eq ?_
    unfold e
    field_simp
    ring
  have h1 : ∀ᵐ ξ ∂μ, ‖ξ‖ ≤ B := (show ∀ᵐ ξ ∂μ, ξ ∈ μ.support from
    μ.support_mem_ae).mono hμ
  have h2 := empirical_ae x (p := fun ξ => ‖ξ‖ ≤ B) (fun i => hμ _ (hx i))
  let _ := empirical_prob hn x
  have hleft := (freq_lip (empirical x) h2 t y).trans hz
  have hright := (freq_lip μ h1 t y).trans hz
  rw [norm_sub_rev] at hright
  exact (norm_sub_le_norm_sub_add_norm_sub _ (freq (empirical x) y) _).trans (by
    linarith only [hleft, hmid, hright, norm_sub_le_norm_sub_add_norm_sub
      (freq (empirical x) y) (freq μ y) (freq μ t)])

#print axioms fourier_failure
end
end Lorentz.Pair
