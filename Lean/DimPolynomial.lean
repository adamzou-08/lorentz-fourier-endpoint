import DimCover

/-!
# Explicit covering numbers and the standard upper box dimension

We record the actual counting bound with the linear weight absorbed.
The critical-exponent definition of upper box dimension agrees with
the limsup of logarithmic covering ratios at all positive radii tending
to zero. The latter statement only requires finite covers at small scales.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal NNReal Topology

noncomputable section
namespace Lorentz.Geom

variable {X : Type*} [MetricSpace X] {F : Set X} {α : ℝ} {d : ℕ} {w : ℕ → ℝ}

/-- A finite family at each small scale bounds the least covering number. -/
theorem DyadicCover.count (h : DyadicCover F α w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      coverCount F (radius j) ≤ C * (2:ℝ)^(α*j) * w j ^ 2 * ((j:ℝ)+1)^8 := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with j hj
  exact ((cover_iff_external (radius_pos j).le _).mp hj).2

/-- The polynomial version in equation (2), with the full overhead displayed. -/
theorem DyadicCover.polynomial (h : DyadicCover F α (fun j => 1 + (d:ℝ)*j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop,
      coverCount F (radius j) ≤ C * (2:ℝ)^(α*j) * ((j:ℝ)+1)^10 := by
  obtain ⟨C,hC,hc⟩ := h.count
  refine ⟨C * ((d:ℝ)+1)^2, by positivity, ?_⟩
  filter_upwards [hc] with j hj
  have hw : 1 + (d:ℝ)*j ≤ ((d:ℝ)+1) * ((j:ℝ)+1) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) d, Nat.cast_nonneg (α:=ℝ) j]
  refine hj.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hw 2) (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_pow, show 10 = 2+8 from rfl, pow_add]
  ring

/-- Every exponent strictly larger than an admissible covering exponent is admissible. -/
theorem CoverBound.toBoxGrowth (h : CoverBound F α) : BoxGrowth F α := by
  obtain ⟨C,hC,hc⟩ := h
  intro b hb
  refine ⟨C,hC,?_⟩
  filter_upwards [hc, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hrc hr hr1
  obtain ⟨s,hs,hcard⟩ := hrc
  exact ⟨s,hs,hcard.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (show 0 < r from hr) (show r < 1 from hr1).le
      (neg_le_neg hb.le)) hC.le)⟩

/-- Standard logarithmic limsup formula, in extended nonnegative reals. -/
theorem upperBoxDim_eq_limsup
    (hfin : ∀ᶠ r : ℝ in 𝓝[>] 0, externalCoveringNumber r.toNNReal F ≠ ⊤) :
    upperBoxDim F = limsup
      (fun r : ℝ => ENNReal.ofReal (Real.log (coverCount F r) / (-Real.log r))) (𝓝[>] 0) := by
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))
  apply le_antisymm
  · by_contra! h
    obtain ⟨b,hb,hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    rw [← ENNReal.ofReal_coe_nnreal] at hb hu
    have hb0 := ENNReal.ofReal_pos.mp (bot_le.trans_lt hb)
    apply hu.not_ge
    refine iInf_le_of_le (b:ℝ) (iInf_le_of_le b.coe_nonneg ?_)
    suffices hc : CoverBound F b from iInf_le_of_le hc le_rfl
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hfin, self_mem_nhdsWithin, hsmall, eventually_lt_of_limsup_lt hb]
      with r hf hr hr1 hh
    change 0 < r at hr
    rw [cover_iff_external hr.le, one_mul]
    refine ⟨hf,?_⟩
    by_cases hp : 0 < coverCount F r
    · have hl := (ENNReal.ofReal_lt_ofReal_iff hb0).mp hh
      rw [div_lt_iff₀ (neg_pos.mpr (Real.log_neg hr hr1))] at hl
      rw [← Real.log_le_log_iff hp (Real.rpow_pos_of_pos hr _), Real.log_rpow hr]
      linarith
    · exact (le_of_not_gt hp).trans (by positivity)
  · refine le_iInf fun a => le_iInf fun ha => le_iInf fun hc => ?_
    by_contra! h
    obtain ⟨b,hb,hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    rw [← ENNReal.ofReal_coe_nnreal] at hb hu
    have hab : a < (b:ℝ) := by
      by_contra! hba
      exact hb.not_ge (ENNReal.ofReal_le_ofReal hba)
    apply hu.not_ge
    refine limsup_le_of_le (h:=?_)
    filter_upwards [hc.toBoxGrowth.coverCount_bound hab, self_mem_nhdsWithin, hsmall]
      with r hrb hr hr1
    change 0 < r at hr
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ (neg_pos.mpr (Real.log_neg hr hr1))]
    rcases (show 0 ≤ coverCount F r from Nat.cast_nonneg _).eq_or_lt with hz | hp
    · rw [← hz, Real.log_zero]
      exact mul_nonneg b.coe_nonneg (neg_pos.mpr (Real.log_neg hr hr1)).le
    · have hl := Real.log_le_log hp hrb.2
      rw [Real.log_rpow hr] at hl
      linarith

/-- Every compact set satisfies the finite-cover condition in the limsup formula. -/
theorem upperBoxDim_eq_limsup_of_compact (hF : IsCompact F) :
    upperBoxDim F = limsup
      (fun r : ℝ => ENNReal.ofReal (Real.log (coverCount F r) / (-Real.log r))) (𝓝[>] 0) := by
  apply upperBoxDim_eq_limsup
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  obtain ⟨t, _, ht, hc⟩ := hF.finite_cover_balls hr
  have hcov : IsCover r.toNNReal F t := by
    rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal r hr.le]
    exact hc.trans (iUnion₂_mono fun _ _ => ball_subset_closedBall)
  exact ne_top_of_le_ne_top (encard_ne_top_iff.mpr ht) hcov.externalCoveringNumber_le_encard

end Lorentz.Geom
