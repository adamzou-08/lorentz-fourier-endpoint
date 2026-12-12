import DimGeometry

/-!
# Dyadic geometric estimates for the Lorentz endpoint

Both weights from equation (2) grow slowly enough for the logarithmic
overhead to be absorbed. The same argument works under a square-root
growth bound on the logarithm of the weight.
-/

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped MeasureTheory ENNReal Topology

namespace Lorentz.Geom

variable {X : Type*} [MetricSpace X] {F : Set X} {α b : ℝ} {w : ℕ → ℝ}

/-- Dyadic radius at level j. -/
def radius (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

theorem radius_pos (j : ℕ) : 0 < radius j := by
  unfold radius
  positivity

theorem radius_rpow (j : ℕ) (a : ℝ) :
    radius j ^ a = (2 : ℝ) ^ (-(a * (j : ℝ))) := by
  have hp : (0 : ℝ) ≤ 2 := by norm_num
  rw [radius, one_div, inv_pow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast_mul hp]
  congr 1
  ring

private theorem eventually_near_radius (N : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ j : ℕ, N ≤ j ∧ radius (j + 1) < r ∧ r ≤ radius j := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (radius_pos N)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr hN hr1
  change 0 < r at hr
  change r < radius N at hN
  change r < 1 at hr1
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near_of_lt_one hr hr1.le
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨j, ?_, hj, hj'⟩
  by_contra! h
  have hmon : radius N ≤ radius (j + 1) :=
    pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h
  exact hN.not_ge (hmon.trans hj.le)

/-- A uniform lower bound of one and eventual square-root growth of the logarithm. -/
def MildWeight (w : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j : ℕ in atTop, 1 ≤ w j ∧ Real.log (w j) ≤ B * Real.sqrt j

private theorem log_one_add_le (x : ℝ) (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have h1 : 0 < 1 + x := by positivity
  have hs : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx]
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos h1)
  rw [Real.log_sqrt h1.le] at hl
  linarith

theorem mildWeight_exp_sqrt (d : ℕ) :
    MildWeight (fun j => Real.exp (Real.sqrt ((d : ℝ) * j))) := by
  refine ⟨Real.sqrt d, Real.sqrt_nonneg _, Eventually.of_forall fun j => ?_⟩
  exact ⟨Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _),
    by rw [Real.log_exp, Real.sqrt_mul (Nat.cast_nonneg d)]⟩

theorem mildWeight_linear (d : ℕ) :
    MildWeight (fun j => 1 + (d : ℝ) * j) := by
  refine ⟨2 * Real.sqrt d, by positivity, Eventually.of_forall fun j => ?_⟩
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  simpa only [Real.sqrt_mul (Nat.cast_nonneg d), mul_assoc] using
    log_one_add_le ((d : ℝ) * j) (by positivity)

/-- The entire overhead in equation (2) is smaller than any positive exponential. -/
theorem MildWeight.absorb (hw : MildWeight w) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, w j ^ 2 * ((j : ℝ) + 1) ^ 8 ≤ (2 : ℝ) ^ (δ * j) := by
  obtain ⟨B, _, hB⟩ := hw
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlarge : ∀ᶠ j : ℕ in atTop, ((2 * B + 16) / (δ * Real.log 2)) ^ 2 ≤ (j : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hB, hlarge] with j hj hlarge'
  have hwpos := zero_lt_one.trans_le hj.1
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have ha : 2 * B + 16 ≤ Real.sqrt j * (δ * Real.log 2) :=
    (div_le_iff₀ (mul_pos hδ hlog)).mp (Real.le_sqrt_of_sq_le hlarge')
  have hb := log_one_add_le (j : ℝ) (Nat.cast_nonneg _)
  rw [add_comm 1 (j : ℝ)] at hb
  calc
    _ ≤ (2 * B + 16) * Real.sqrt j := by
      norm_num
      linarith [hj.2]
    _ ≤ Real.sqrt j * (δ * Real.log 2) * Real.sqrt j :=
      mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
    _ = _ := by
      rw [mul_right_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

/-- Weighted covering-number upper bound in (2), at all sufficiently large levels. -/
def DyadicCover (F : Set X) (α : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∃ s : Finset X,
    (F ⊆ ⋃ x ∈ s, closedBall x (radius j)) ∧
    (s.card : ℝ) ≤ C * (2 : ℝ) ^ (α * j) * w j ^ 2 * ((j : ℝ) + 1) ^ 8

theorem DyadicCover.toBoxGrowth (h : DyadicCover F α w) (ha : 0 < α)
    (hw : MildWeight w) : BoxGrowth F α := by
  obtain ⟨C, hC, hc⟩ := h
  intro b hb
  have hbpos := ha.trans hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.and (hw.absorb (sub_pos.mpr hb)))
  refine ⟨C * (2 : ℝ) ^ b, by positivity, ?_⟩
  filter_upwards [eventually_near_radius N, self_mem_nhdsWithin] with r hr hr0
  change 0 < r at hr0
  obtain ⟨j, hj, hj1, hj2⟩ := hr
  obtain ⟨⟨s, hs, hcard⟩, hwt⟩ := hN (j+1) (hj.trans (Nat.le_succ _))
  refine ⟨s, hs.trans (Set.iUnion₂_mono fun _ _ => closedBall_subset_closedBall hj1.le), ?_⟩
  refine hcard.trans ?_
  rw [mul_assoc (C * _)]
  refine (mul_le_mul_of_nonneg_left hwt (by positivity)).trans ?_
  have hpow : radius j ^ (-b) ≤ r ^ (-b) := by
    rw [Real.rpow_neg (radius_pos _).le, Real.rpow_neg hr0.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hr0.le hj2 hbpos.le)
  calc
    C * (2 : ℝ) ^ (α * ((j + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ ((b - α) * ((j + 1 : ℕ) : ℝ))
        = C * (2 : ℝ) ^ b * radius j ^ (-b) := by
      rw [radius_rpow, mul_assoc, mul_assoc C, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      push_cast
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

variable [MeasurableSpace X] {μ : Measure X}

/-- The weighted upper mass estimate of (2) for all centers simultaneously. -/
def DyadicMass (μ : Measure X) (α : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ j : ℕ in atTop, ∀ x : X,
    μ (closedBall x (radius j)) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(α * j)) / w j ^ 2)

theorem DyadicMass.toBallGrowth (h : DyadicMass μ α w) (hw : MildWeight w) :
    BallGrowth μ α := by
  obtain ⟨C, hC, hc⟩ := h
  obtain ⟨_, _, hW⟩ := hw
  intro b hb hba
  have ha := hb.trans hba
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.and hW)
  refine ⟨C * (2 : ℝ) ^ α, by positivity, ?_⟩
  filter_upwards [eventually_near_radius N, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr hr0 hr1
  change 0 < r at hr0
  change r < 1 at hr1
  obtain ⟨j, hj, hj1, hj2⟩ := hr
  have hcomp : radius j ≤ 2 * r := by
    rw [radius, pow_succ] at hj1
    rw [radius]
    linarith
  intro x
  refine (measure_mono (closedBall_subset_closedBall hj2)).trans
    (((hN j hj).1 x).trans (ENNReal.ofReal_le_ofReal ?_))
  refine (div_le_self (by positivity) (one_le_pow₀ (hN j hj).2.1)).trans ?_
  rw [← radius_rpow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  refine (Real.rpow_le_rpow (radius_pos j).le hcomp ha.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hba.le)
    (by positivity)

/-- Exact Hausdorff and upper box dimensions directly from the weighted dyadic bounds. -/
theorem dimensions_eq_dyadic [BorelSpace X] (ha : 0 < α) (hμ : μ F = 1)
    (hw : MildWeight w) (hbox : DyadicCover F α w) (hball : DyadicMass μ α w) :
    dimH F = ENNReal.ofReal α ∧ upperBoxDim F = ENNReal.ofReal α :=
  dimensions_eq ha hμ (hbox.toBoxGrowth ha hw) (hball.toBallGrowth hw)

end Lorentz.Geom
