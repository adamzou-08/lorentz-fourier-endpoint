import SmoothCubes
import NormSeries
import Mathlib.MeasureTheory.Function.Floor

/-! Concrete weighted interpolation norms. No abstract norm assumptions
remain in Xsq_window or Xsq_global. -/
noncomputable section
open MeasureTheory Filter Lorentz.Norm
open scoped ENNReal
namespace Lorentz.Smooth

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {d : Type} [Fintype d] [DecidableEq d]
  {r : ℝ≥0∞} {u v w : ℕ → ℝ}

theorem squareControl_Xsq
    (hr : 2 ≤ r) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k)) :
    SquareControl (fun f : X → ℂ => MemLp f 2 μ) (Xsq μ r u v w) := by
  intro I s b g f hb hf hg h
  exact Xsq_weighted hr hu hv hw hs hb hf hg (.of_forall h)

omit [DecidableEq d] in
theorem cut_mem {z : X → d → ℝ} (hz : Measurable z) {f : X → ℂ} (hf : MemLp f 2 μ)
    (a : ℝ) (y : d → ℝ) : MemLp (cut z a y f) 2 μ := by
  have h : MeasurableSet {x | ‖z x - y‖ ≤ a^2/2} :=
    measurableSet_le (hz.sub measurable_const).norm measurable_const
  exact hf.indicator h.nullMeasurableSet

omit [DecidableEq d] in
theorem tile_mem {z : X → d → ℝ} (hz : Measurable z)
    {f : (d → ℤ) → X → ℂ} (hf : ∀ i, MemLp (f i) 2 μ)
    (a : ℝ) (i m : d → ℤ) :
    MemLp (onTile (fun k x => label a (z x) k) f i m) 2 μ := by
  have hl : Measurable (fun x => label a (z x) i) := by
    apply Measurable.of_eval
    intro j
    unfold label
    exact ((((measurable_pi_apply j).comp hz).sub measurable_const).div_const
      (a^2) |>.add measurable_const).floor
  have h : MeasurableSet {x | m = label a (z x) i} :=
    measurableSet_eq_fun measurable_const hl
  have he : onTile (fun k x => label a (z x) k) f i m =
      {x | m = label a (z x) i}.indicator (f i) := by
    funext x
    by_cases h' : m = label a (z x) i <;> simp [onTile, Set.indicator, h']
  rw [he]
  exact (hf i).indicator h.nullMeasurableSet

/-- Inequality (14) on a finite window with physical coordinates z(x)=hx.
K and E are squared local operator norm and total input energy, respectively.
Taking a=√L, the inflation is 1 + C' L^(-A). -/
theorem Xsq_window [IsFiniteMeasure μ]
    {z : X → d → ℝ} {f ψ : (d → ℤ) → X → ℂ} {F : X → ℂ}
    {q : (d → ℤ) → ℝ} {b A : ℕ} {C K E a V : ℝ}
    (hr : 2 ≤ r) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k))
    (hb : Fintype.card d + 2 ≤ b) (hbA : 2 * A ≤ b) (ha : 1 ≤ a) (hK : 0 ≤ K)
    (hz : Measurable z) (hV : ∀ x, ‖z x‖ ≤ V)
    (hgood : MemLp F 2 μ) (hmem : ∀ i, MemLp (f i) 2 μ)
    (hlocal : ∀ i y, Xsq μ r u v w (cut z a y (f i)) ≤ K * q i)
    (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q E) (hf : ∀ i x, ‖f i x‖ ^ 2 ≤ q i)
    (hp : ∀ x, HasSum (fun i => ‖ψ i x‖ ^ 2) 1)
    (hψ : ∀ i x, ‖ψ i x‖ * (1 + radius (z x) i)^b ≤ C)
    (hF : ∀ x, F x = ∑' i, ψ i x * f i x) :
    Xsq μ r u v w F ≤ (1 + lossConst d C b / (a^2)^A) * K * E := by
  have hE : 0 ≤ E := hq.nonneg hq0
  refine (cubes (squareControl_Xsq hr hu hv hw hs) hb
    (lt_of_lt_of_le zero_lt_one ha) hK hV (memLp_const (1:ℂ)) hgood
    (tile_mem hz hmem a) (fun i => cut_mem hz (hmem i) a) hlocal hq0 hq hf hp hψ hF).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (multiplier_le ha hbA) hK) hE

/-- Uniform bound on the supremum over windows. The input modes and energy
are common, but no uniform bound on the window volumes or diameters is needed.
This formulation also covers arbitrary finite restrictions of a fixed measure. -/
theorem Xsq_global {J : Type*} [Nonempty J]
    (ν : J → Measure X) [∀ j, IsFiniteMeasure (ν j)]
    {z : J → X → d → ℝ} {f ψ : J → (d → ℤ) → X → ℂ} {F : J → X → ℂ}
    {q : (d → ℤ) → ℝ} {b A : ℕ} {C K E a : ℝ}
    (hr : 2 ≤ r) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k))
    (hb : Fintype.card d + 2 ≤ b) (hbA : 2 * A ≤ b) (ha : 1 ≤ a) (hK : 0 ≤ K)
    (hz : ∀ j, Measurable (z j)) (hV : ∀ j, ∃ V, ∀ x, ‖z j x‖ ≤ V)
    (hgood : ∀ j, MemLp (F j) 2 (ν j)) (hmem : ∀ j i, MemLp (f j i) 2 (ν j))
    (hlocal : ∀ j i y, Xsq (ν j) r u v w (cut (z j) a y (f j i)) ≤ K * q i)
    (hq0 : ∀ i, 0 ≤ q i) (hq : HasSum q E) (hf : ∀ j i x, ‖f j i x‖ ^ 2 ≤ q i)
    (hp : ∀ j x, HasSum (fun i => ‖ψ j i x‖ ^ 2) 1)
    (hψ : ∀ j i x, ‖ψ j i x‖ * (1 + radius (z j x) i)^b ≤ C)
    (hF : ∀ j x, F j x = ∑' i, ψ j i x * f j i x) :
    (⨆ j, Xsq (ν j) r u v w (F j)) ≤ (1 + lossConst d C b / (a^2)^A) * K * E := by
  apply ciSup_le
  intro j
  obtain ⟨V,hj⟩ := hV j
  exact Xsq_window hr hu hv hw hs hb hbA ha hK (hz j) hj (hgood j) (hmem j)
    (hlocal j) hq0 hq (hf j) (hp j) (hψ j) (hF j)

end Lorentz.Smooth
