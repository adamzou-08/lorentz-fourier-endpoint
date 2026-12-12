import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff and upper box dimension from covering and mass estimates

The radii are positive real numbers tending to zero. This file uses ordinary
metric closed balls and Mathlib's Hausdorff dimension. The box dimension is the
critical exponent of finite ball covering costs. No local compactness, Euclidean
structure or regularity of the measure is needed.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Topology Metric
open scoped MeasureTheory ENNReal NNReal Topology

namespace Lorentz.Geom

variable {X : Type*} [MetricSpace X] {F : Set X} {α b : ℝ}

/-- A finite cover by at most C r^{-b} closed balls at every small radius. -/
def CoverBound (F : Set X) (b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ s : Finset X,
    (F ⊆ ⋃ x ∈ s, closedBall x r) ∧ (s.card : ℝ) ≤ C * r ^ (-b)

/-- The critical exponent of the least covering number, with closed balls. -/
def upperBoxDim (F : Set X) : ℝ≥0∞ :=
  ⨅ b : ℝ, ⨅ (_ : 0 ≤ b), ⨅ (_ : CoverBound F b), ENNReal.ofReal b

/-- The covering estimate with an arbitrarily small increase in exponent. -/
def BoxGrowth (F : Set X) (α : ℝ) : Prop := ∀ b : ℝ, α < b → CoverBound F b

theorem upperBoxDim_le (h : BoxGrowth F α) :
    upperBoxDim F ≤ ENNReal.ofReal α := by
  by_contra! hlt
  obtain ⟨d, had, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  apply hd.not_ge
  have had' : α < (d : ℝ) := by
    by_contra! hle
    exact had.not_ge (by simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hle)
  exact iInf_le_of_le (d : ℝ) (iInf_le_of_le d.coe_nonneg
    (iInf_le_of_le (h _ had') (by rw [ENNReal.ofReal_coe_nnreal])))

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- Frostman upper mass bounds with every positive exponent below α. -/
def BallGrowth (μ : Measure X) (α : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b < α → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x : X, μ (closedBall x r) ≤ ENNReal.ofReal (C * r ^ b)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem closedBall_ediam_bound (x : X) (r : ℝ) :
    ediam (closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
  apply ediam_le_of_forall_dist_le
  intro a ha b hb
  rw [two_mul]
  exact (dist_triangle_right a b x).trans (add_le_add (mem_closedBall.mp ha) (mem_closedBall.mp hb))

/-- A power bound on covering cost makes the corresponding Hausdorff measure finite. -/
theorem hausdorffMeasure_ne_top_of_cover (hb : 0 ≤ b) (h : CoverBound F b) :
    μH[b] F ≠ ∞ := by
  classical
  obtain ⟨C, hC, hc⟩ := h
  let P (r : ℝ) (s : Finset X) :=
    (F ⊆ ⋃ x ∈ s, closedBall x r) ∧ (s.card : ℝ) ≤ C * r ^ (-b)
  let T (r : ℝ) : Finset X := if h : ∃ s, P r s then h.choose else ∅
  have hT : ∀ᶠ r : ℝ in 𝓝[>] 0, P r (T r) := by
    filter_upwards [hc] with r hr
    change ∃ s, P r s at hr
    simp only [T, dite_eq_left hr]
    exact hr.choose_spec
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (2 * r)) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    simpa using ENNReal.tendsto_ofReal ht'
  let U (r : ℝ) (i : ↥(T r)) := closedBall (i : X) r
  have hcov : ∀ᶠ r : ℝ in 𝓝[>] 0, F ⊆ ⋃ i, U r i := by
    filter_upwards [hT] with r hr
    simpa only [U, Set.iUnion_subtype] using hr.1
  have hd : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, ediam (U r i) ≤ ENNReal.ofReal (2 * r) :=
    Eventually.of_forall fun r i => closedBall_ediam_bound _ _
  have hu := hausdorffMeasure_le_liminf_sum b F _ ht U hd hcov
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C * (2 : ℝ) ^ b))
  refine hu.trans (liminf_le_of_frequently_le (Eventually.frequently ?_))
  filter_upwards [hT, self_mem_nhdsWithin] with r hr hr0
  change 0 < r at hr0
  calc
    ∑ i, ediam (U r i) ^ b
        ≤ ∑ _i : ↥(T r), ENNReal.ofReal (2 * r) ^ b := by
          exact Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (closedBall_ediam_bound _ _) hb
    _ = ENNReal.ofReal ((T r).card * (2 * r) ^ b) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hb,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C * (2 : ℝ) ^ b) := by
          apply ENNReal.ofReal_le_ofReal
          refine (mul_le_mul_of_nonneg_right hr.2 (Real.rpow_nonneg (by positivity) b)).trans ?_
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0.le,
            mul_mul_mul_comm, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, mul_one]

theorem dimH_le_upperBoxDim (F : Set X) : dimH F ≤ upperBoxDim F := by
  refine le_iInf fun b => le_iInf fun hb => le_iInf fun h => ?_
  let d : ℝ≥0 := ⟨b,hb⟩
  have ht : μH[(d : ℝ)] F ≠ ∞ := hausdorffMeasure_ne_top_of_cover hb h
  change dimH F ≤ ENNReal.ofReal (d : ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact dimH_le_of_hausdorffMeasure_ne_top ht


omit [BorelSpace X] in
/-- Absorb a fixed multiplicative constant by reducing the mass exponent slightly. -/
theorem BallGrowth.unit_bound (h : BallGrowth μ α) (hb : 0 < b) (hba : b < α) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x : X, μ (closedBall x r) ≤ ENNReal.ofReal (r ^ b) := by
  obtain ⟨t, hbt, hta⟩ := exists_between hba
  obtain ⟨C, _, hc⟩ := h t (hb.trans hbt) hta
  have hlim : Tendsto (fun r : ℝ => C * r ^ (t - b)) (𝓝[>] 0) (𝓝 0) := by
    have hpos := sub_pos.mpr hbt
    have hpow := (Real.continuousAt_rpow_const 0 (t - b) (.inr hpos.le)).tendsto
    have hmul := (tendsto_const_nhds (x := C)).mul hpow
    simpa only [Real.zero_rpow hpos.ne', mul_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) hmul
  filter_upwards [hc, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds zero_lt_one)] with r hr hr0 hsmall
  change 0 < r at hr0
  intro x
  refine (hr x).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    C * r ^ t = C * r ^ (t - b) * r ^ b := by
       rw [mul_assoc, ← Real.rpow_add hr0, sub_add_cancel]
    _ ≤ r ^ b := mul_le_of_le_one_left (Real.rpow_nonneg hr0.le _) (le_of_lt hsmall)

/-- Small-ball bounds control all sets of small diameter, including sets of diameter zero. -/
theorem le_hausdorff_of_ball_bound (hb : 0 < b)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x : X, μ (closedBall x r) ≤ ENNReal.ofReal (r ^ b)) :
    μ ≤ μH[b] := by
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  change 0 < u at hu
  have hhalf : 0 < u / 2 := half_pos hu
  refine le_hausdorffMeasure b μ (ENNReal.ofReal (u / 2))
    (ENNReal.ofReal_pos.mpr hhalf) ?_
  intro s hs
  rcases s.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · rw [h0, measure_empty]
    exact bot_le
  have hfin : ediam s ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hs
  have hlt : (ediam s).toReal < u := by
    have ha := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hs
    rw [ENNReal.toReal_ofReal hhalf.le] at ha
    exact ha.trans_lt (half_lt_self hu)
  have hlim := ENNReal.tendsto_ofReal
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi ((ediam s).toReal))
      (Real.continuousAt_rpow_const (ediam s).toReal b (.inr hb.le)).tendsto)
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hb.le,
    ENNReal.ofReal_toReal hfin] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
    with r hr hru
  change (ediam s).toReal < r at hr
  change r < u at hru
  have hr0 := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  have hball : μ (closedBall x r) ≤ ENNReal.ofReal (r ^ b) :=
    hu' (show r ∈ Ioc 0 u from ⟨hr0, hru.le⟩) x
  refine (measure_mono ?_).trans hball
  intro y hy
  apply mem_closedBall.mpr
  apply (ENNReal.ofReal_le_ofReal_iff hr0.le).mp
  rw [← edist_dist]
  refine (edist_le_ediam_of_mem hy hx).trans ?_
  exact (ENNReal.ofReal_toReal hfin).symm.le.trans (ENNReal.ofReal_le_ofReal hr.le)

theorem le_dimH_of_ballGrowth (ha : 0 < α) (hμ : μ F = 1) (hball : BallGrowth μ α) :
    ENNReal.ofReal α ≤ dimH F := by
  by_contra! hlt
  obtain ⟨d, hd, hda⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hdpos : 0 < (d : ℝ) := by
    have hd' := lt_of_le_of_lt (show (0 : ℝ≥0∞) ≤ dimH F from bot_le) hd
    exact_mod_cast hd'
  have hda' : (d : ℝ) < α := by
    have ht := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top ENNReal.ofReal_ne_top).mpr hda
    simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal ha.le] using ht
  have h := le_hausdorff_of_ball_bound hdpos (hball.unit_bound hdpos hda')
  have hle : μ F ≤ μH[(d : ℝ)] F := h F
  rw [hμ, hausdorffMeasure_of_dimH_lt hd] at hle
  exact one_ne_zero (le_antisymm hle bot_le)

/-- Sharp dimensions at an arbitrary positive real exponent. -/
theorem dimensions_eq (ha : 0 < α) (hμ : μ F = 1)
    (hbox : BoxGrowth F α) (hball : BallGrowth μ α) :
    dimH F = ENNReal.ofReal α ∧ upperBoxDim F = ENNReal.ofReal α := by
  have hl := le_dimH_of_ballGrowth ha hμ hball
  have hm := dimH_le_upperBoxDim F
  have hu := upperBoxDim_le hbox
  exact ⟨le_antisymm (hm.trans hu) hl, le_antisymm hu (hl.trans hm)⟩

end Lorentz.Geom
