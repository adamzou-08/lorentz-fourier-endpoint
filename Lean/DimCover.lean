import DimDyadic
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# The logarithmic box-dimension limit

In addition to the critical exponent in DimGeometry, we prove convergence
of the conventional ratio log N(F,r) / (-log r). The number N here is
Mathlib's external covering number, allowing centers outside F.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace Lorentz.Geom

variable {X : Type*} [MetricSpace X] {F : Set X} {α b r : ℝ}

/-- Real-valued least covering number on the radii where a finite cover exists. -/
def coverCount (F : Set X) (r : ℝ) : ℝ :=
  ((externalCoveringNumber r.toNNReal F).toNat : ℝ)

theorem least_cover_exists (hr : 0 ≤ r)
    (h : externalCoveringNumber r.toNNReal F ≠ ⊤) :
    ∃ s : Finset X, (F ⊆ ⋃ x ∈ s, closedBall x r) ∧ (s.card : ℝ) = coverCount F r := by
  let C := {s : Set X // IsCover r.toNNReal F s}
  have : Nonempty C := ⟨F, by simp⟩
  obtain ⟨⟨T,hT⟩, hmin⟩ := ENat.exists_eq_iInf (fun t : C => (t : Set X).encard)
  have heq : T.encard = externalCoveringNumber r.toNNReal F := by
    change T.encard = ⨅ t : {s : Set X // IsCover r.toNNReal F s}, (t : Set X).encard at hmin
    rw [hmin, iInf_subtype]
    rfl
  have hfin := Set.encard_ne_top_iff.mp (heq ▸ h : T.encard ≠ ⊤)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · have hc := hT.subset_iUnion_closedBall
    rw [Real.coe_toNNReal r hr] at hc
    change F ⊆ ⋃ x ∈ (↑hfin.toFinset : Set X), closedBall x r
    rwa [hfin.coe_toFinset]
  · rw [coverCount, ← heq]
    have hcard := Set.encard_coe_eq_coe_finsetCard hfin.toFinset
    rw [hfin.coe_toFinset] at hcard
    rw [hcard, ENat.toNat_natCast]

theorem cover_iff_external (hr : 0 ≤ r) (M : ℝ) :
    (∃ s : Finset X, (F ⊆ ⋃ x ∈ s, closedBall x r) ∧ (s.card : ℝ) ≤ M) ↔
      externalCoveringNumber r.toNNReal F ≠ ⊤ ∧ coverCount F r ≤ M := by
  constructor
  · rintro ⟨s, hs, hc⟩
    have hcover : IsCover r.toNNReal F (s : Set X) := by
      rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal r hr]
      exact hs
    have hle := hcover.externalCoveringNumber_le_encard
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    refine ⟨ne_top_of_le_ne_top (by simp) hle, ?_⟩
    have hn := ENat.toNat_le_toNat hle (by simp)
    rw [ENat.toNat_natCast] at hn
    exact (Nat.cast_le.mpr hn).trans hc
  · rintro ⟨hf, hu⟩
    obtain ⟨s, hs, hcard⟩ := least_cover_exists hr hf
    exact ⟨s, hs, hcard.trans_le hu⟩

/-- For every positive slack, the constant in the power estimate is absorbed. -/
theorem BoxGrowth.coverCount_bound (h : BoxGrowth F α) (hb : α < b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      externalCoveringNumber r.toNNReal F ≠ ⊤ ∧ coverCount F r ≤ r ^ (-b) := by
  obtain ⟨t, hat, htb⟩ := exists_between hb
  obtain ⟨C, _, hc⟩ := h t hat
  have hlim : Tendsto (fun r : ℝ => C * r ^ (b - t)) (𝓝[>] 0) (𝓝 0) := by
    have hpos := sub_pos.mpr htb
    have hpow := (Real.continuousAt_rpow_const 0 (b - t) (.inr hpos.le)).tendsto
    have hmul := (tendsto_const_nhds (x := C)).mul hpow
    simpa only [Real.zero_rpow hpos.ne', mul_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) hmul
  filter_upwards [self_mem_nhdsWithin, hc, hlim.eventually (gt_mem_nhds zero_lt_one)]
    with r hr0 hr hsmall
  change 0 < r at hr0
  obtain ⟨hf, hu⟩ := (cover_iff_external hr0.le _).mp hr
  refine ⟨hf, hu.trans ?_⟩
  calc
    C * r ^ (-t) = C * r ^ (b - t) * r ^ (-b) := by
      rw [mul_assoc, ← Real.rpow_add hr0, show b - t + -b = -t by ring]
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg hr0.le _) (le_of_lt hsmall)

variable [MeasurableSpace X] {μ : Measure X}

theorem coverCount_lower (ha : 0 < α) (hμ : μ F = 1)
    (hbox : BoxGrowth F α) (hball : BallGrowth μ α) (hb : 0 < b) (hba : b < α) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ (-b) ≤ coverCount F r := by
  have hu := hbox.coverCount_bound (lt_add_of_pos_right α ha)
  filter_upwards [self_mem_nhdsWithin, hu, hball.unit_bound hb hba] with r hr0 hr hmass
  change 0 < r at hr0
  obtain ⟨s, hs, he⟩ := least_cover_exists hr0.le hr.1
  have hm : ENNReal.ofReal 1 ≤ ENNReal.ofReal ((s.card : ℝ) * r ^ b) := by
    rw [ENNReal.ofReal_one, ← hμ]
    refine (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum (fun x (_ : x ∈ s) => hmass x)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
  rw [he] at hreal
  rw [Real.rpow_neg hr0.le, ← one_div]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hr0 _)).mpr hreal

/-- The actual logarithmic limit, and therefore both box dimensions, equal α. -/
theorem log_coverCount_tendsto (ha : 0 < α) (hμ : μ F = 1)
    (hbox : BoxGrowth F α) (hball : BallGrowth μ α) :
    Tendsto (fun r : ℝ => Real.log (coverCount F r) / (-Real.log r)) (𝓝[>] 0) (𝓝 α) := by
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  rw [tendsto_order]
  constructor
  · intro a hlt
    obtain ⟨b, hb, hba⟩ := exists_between (max_lt hlt ha)
    obtain ⟨hab, hbp⟩ := max_lt_iff.mp hb
    filter_upwards [self_mem_nhdsWithin, hsmall,
      coverCount_lower ha hμ hbox hball hbp hba] with r hr hr1 hlow
    change 0 < r at hr
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hr _) hlow
    rw [Real.log_rpow hr] at hlog
    refine hab.trans_le ((le_div_iff₀ (neg_pos.mpr (Real.log_neg hr hr1))).mpr ?_)
    linarith
  · intro a hlt
    obtain ⟨b, hba, hb⟩ := exists_between hlt
    filter_upwards [self_mem_nhdsWithin, hsmall, hbox.coverCount_bound hba,
      coverCount_lower ha hμ hbox hball (half_pos ha) (half_lt_self ha)] with r hr hr1 hu hl
    change 0 < r at hr
    have hlog := Real.log_le_log ((Real.rpow_pos_of_pos hr _).trans_le hl) hu.2
    rw [Real.log_rpow hr] at hlog
    refine lt_of_le_of_lt ((div_le_iff₀ (neg_pos.mpr (Real.log_neg hr hr1))).mpr ?_) hb
    linarith

/-- Directly from the dyadic estimates, the logarithmic covering ratio converges. -/
theorem log_coverCount_tendsto_dyadic {w : ℕ → ℝ} (ha : 0 < α) (hμ : μ F = 1)
    (hw : MildWeight w) (hbox : DyadicCover F α w) (hball : DyadicMass μ α w) :
    Tendsto (fun r : ℝ => Real.log (coverCount F r) / (-Real.log r)) (𝓝[>] 0) (𝓝 α) :=
  log_coverCount_tendsto ha hμ (hbox.toBoxGrowth ha hw) (hball.toBallGrowth hw)

end Lorentz.Geom
