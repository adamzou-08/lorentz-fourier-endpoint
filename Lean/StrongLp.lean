import GlobalEnergy
import DimObstruction
import Mathlib.MeasureTheory.Integral.Layercake

/-!
Recover the usual strong Lᵖ estimate, including membership, from the diagonal
Lorentz mass. We prove equality of the distributions at every nonnegative
level. Essential boundedness ensures that the real infimum defining the
decreasing rearrangement always has a nonempty set of candidates.
-/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Lorentz
namespace Rearr

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {ρ : Measure X} {f : X → E} {A a t p : ℝ}

theorem lt_rearr_iff (hA : 0 ≤ A) (hf : ∀ᵐ x ∂ρ, ‖f x‖ ≤ A) (ha : 0 ≤ a) :
    a < rearr ρ f t ↔ ENNReal.ofReal t < ρ {x | a < ‖f x‖} := by
  refine ⟨measure_gt_of_lt_rearr ha, fun h => ?_⟩
  let b := fun n : ℕ => a + 1/((n:ℝ)+1)
  let S := fun n : ℕ => {x | b n < ‖f x‖}
  have hb (n : ℕ) : a < b n := lt_add_of_pos_right _ (by positivity)
  have hS : Monotone S := by
    intro n m hnm x hx
    have hle : b m ≤ b n := add_le_add le_rfl
      (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hnm) le_rfl))
    exact hle.trans_lt hx
  have he : {x | a < ‖f x‖} = ⋃ n, S n := by
    ext x
    rw [mem_ofPred,mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, show a + 1/((n:ℝ)+1) < ‖f x‖ by linarith⟩
    · rintro ⟨n,hn⟩
      exact (hb n).trans hn
  rw [he, hS.measure_iUnion, lt_iSup_iff] at h
  obtain ⟨n,hn⟩ := h
  refine (hb n).trans_le (le_csInf ?_ ?_)
  · exact ⟨A,hA,(measure_above_aeBound hf).le.trans bot_le⟩
  · intro c hc
    by_contra! hlt
    exact hn.not_ge ((measure_mono (show S n ⊆ {x | c < ‖f x‖}
      from fun _ hx => hlt.trans hx)).trans hc.2)

theorem measure_rearr (hA : 0 ≤ A) (hf : ∀ᵐ x ∂ρ, ‖f x‖ ≤ A) (ha : 0 ≤ a) :
    (volume.restrict (Ioi (0 : ℝ))) {t | a < rearr ρ f t} = ρ {x | a < ‖f x‖} := by
  rw [Measure.restrict_apply' measurableSet_Ioi]
  by_cases htop : ρ {x | a < ‖f x‖} = ∞
  · have he : {t | a < rearr ρ f t} ∩ Ioi (0:ℝ) = Ioi (0:ℝ) :=
      inter_eq_right.mpr fun t _ => (lt_rearr_iff hA hf ha).mpr (htop ▸ ENNReal.ofReal_lt_top)
    rw [he, Real.volume_Ioi, htop]
  · have he : {t | a < rearr ρ f t} ∩ Ioi (0:ℝ) = Ioo 0 (ρ {x | a < ‖f x‖}).toReal := by
      ext t
      simp only [mem_inter_iff,mem_ofPred,mem_Ioi,mem_Ioo,lt_rearr_iff hA hf ha]
      exact ⟨fun h => ⟨h.2, (ENNReal.ofReal_lt_iff_lt_toReal h.2.le htop).mp h.1⟩,
        fun h => ⟨(ENNReal.ofReal_lt_iff_lt_toReal h.1.le htop).mpr h.2, h.1⟩⟩
    rw [he, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal htop]

theorem lorentzMass_diag (hA : 0 ≤ A) (hf : ∀ᵐ x ∂ρ, ‖f x‖ ≤ A)
    (hm : AEStronglyMeasurable f ρ) (hp : 0 < p) :
    lorentzMass ρ f p p = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂ρ := by
  have hmeas : Measurable (fun t => (rearr ρ f t) ^ p) :=
    (rearr_antitone hA hf).measurable.pow_const _
  unfold lorentzMass
  simp only [div_self hp.ne', sub_self, Real.rpow_zero, one_mul]
  rw [lintegral_eq_lintegral_meas_lt _ (.of_forall fun t =>
      Real.rpow_nonneg (rearr_nonneg ρ f t) p) hmeas.aemeasurable,
    lintegral_eq_lintegral_meas_lt ρ (.of_forall fun x =>
      Real.rpow_nonneg (norm_nonneg (f x)) p) (hm.norm.aemeasurable.pow_const _)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  change 0 < a at ha
  simp_rw [← Real.rpow_inv_lt_iff_of_pos ha.le (rearr_nonneg ρ f _) hp,
    ← Real.rpow_inv_lt_iff_of_pos ha.le (norm_nonneg _) hp]
  exact measure_rearr hA hf (by positivity)

theorem eLpNorm_eq_lorentzMass (hA : 0 ≤ A) (hf : ∀ᵐ x ∂ρ, ‖f x‖ ≤ A)
    (hm : AEStronglyMeasurable f ρ) (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) ρ = (lorentzMass ρ f p p) ^ p⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le, one_div,
    lorentzMass_diag hA hf hm hp]
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

end Rearr

open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {p : ℝ}

theorem strong_of_finite (hp : 0 < p) (hf : FiniteEstimate μ p p) :
    ∃ C : ℝ, 0 < C ∧ Geom.StrongEstimate μ p C := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C ^ p⁻¹, by positivity, ?_⟩
  intro g hg
  have hm := (extension_continuous hg).aestronglyMeasurable
    (μ := (volume : Measure (Space d)))
  have ha : 0 ≤ lpNorm g 2 (μ : Measure (Space d)) := lpNorm_nonneg
  have he := eLpNorm_eq_lorentzMass ha (.of_forall (norm_extension_le hg)) hm hp
  have hle := he.trans_le (ENNReal.rpow_le_rpow (h g hg) (inv_nonneg.mpr hp.le))
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hC.le (Real.rpow_nonneg ha p), Real.rpow_rpow_inv ha hp.ne'] at hle
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

end Lorentz
