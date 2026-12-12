import SmoothMain
import Mathlib.Analysis.PSeries
import Mathlib.Order.Interval.Finset.Box
import Mathlib.Tactic.FieldSimp

/-! Uniform bounds for polynomial tails on translated integer lattices.
A coarse shell count suffices since the power b is freely chosen. -/
noncomputable section
open Finset
namespace Lorentz.Smooth

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Radius in the maximum norm. -/
def radius (z : d → ℝ) (i : d → ℤ) := ‖z - fun j => (i j : ℝ)‖

omit [DecidableEq d] in
theorem radius_nonneg (z : d → ℝ) (i : d → ℤ) : 0 ≤ radius z i :=
  norm_nonneg _

omit [DecidableEq d] in
theorem radius_coord (z : d → ℝ) (i : d → ℤ) (j : d) :
    |z j - (i j : ℝ)| ≤ radius z i := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (z - fun a => (i a : ℝ)) j

/-- Integer points in a finite box centered on the floor of z. -/
def nearBox (z : d → ℝ) (n : ℕ) : Finset (d → ℤ) :=
  Fintype.piFinset fun j =>
    Finset.Icc (⌊z j⌋ - ((n : ℤ) + 2)) (⌊z j⌋ + ((n : ℤ) + 2))

theorem mem_nearBox {z : d → ℝ} {i : d → ℤ} {n : ℕ}
    (h : ∀ j, |z j - (i j : ℝ)| ≤ (n : ℝ) + 1) :
    i ∈ nearBox z n := by
  refine Fintype.mem_piFinset.mpr ?_
  intro j
  apply Finset.mem_Icc.mpr
  have ha := abs_le.mp (h j)
  have hlo := Int.floor_le (z j)
  have hhi := Int.lt_floor_add_one (z j)
  constructor
  · apply Int.cast_le (R := ℝ) |>.mp
    push_cast
    linarith
  · apply Int.cast_le (R := ℝ) |>.mp
    push_cast
    linarith

theorem nearBox_card (z : d → ℝ) (n : ℕ) :
    (nearBox z n).card = (2*n + 5) ^ Fintype.card d := by
  rw [nearBox, Fintype.card_piFinset]
  have hcard (j : d) :
      (Finset.Icc (⌊z j⌋ - ((n : ℤ) + 2)) (⌊z j⌋ + ((n : ℤ) + 2))).card =
      2*n + 5 := by
    rw [Int.card_Icc]
    omega
  simp only [hcard, Finset.prod_const, Finset.card_univ]

def shell (z : d → ℝ) (i : d → ℤ) := ⌊radius z i⌋₊

theorem shell_card (s : Finset (d → ℤ)) (z : d → ℝ) (n : ℕ) :
    (s.filter (fun i => shell z i = n)).card ≤ (2*n+5) ^ Fintype.card d := by
  rw [← nearBox_card z n]
  refine Finset.card_le_card ?_
  intro i hi
  have hm := (Finset.mem_filter.mp hi).2
  apply mem_nearBox
  intro j
  rw [← hm]
  exact (radius_coord z i j).trans (Nat.lt_floor_add_one (radius z i)).le

/-- The contribution from shell n, bounded by a summable scalar series. -/
theorem shell_bound (s : Finset (d → ℤ)) (z : d → ℝ) (n b : ℕ)
    (hb : Fintype.card d + 2 ≤ b) :
    ∑ i ∈ s with shell z i = n, ((1 + radius z i)^b)⁻¹ ≤
      (5 : ℝ) ^ Fintype.card d * (1 / ((n : ℝ) + 1)^2) := by
  let t := s.filter (fun i => shell z i = n)
  have hc : (t.card : ℝ) ≤ (5*((n : ℝ)+1)) ^ Fintype.card d := by
    have hc' : t.card ≤ (5*(n+1)) ^ Fintype.card d :=
      (shell_card s z n).trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hc'
  calc
    ∑ i ∈ t, ((1 + radius z i)^b)⁻¹ ≤
        ∑ _i ∈ t, (((n : ℝ)+1) ^ (Fintype.card d + 2))⁻¹ := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hn := (Finset.mem_filter.mp hi).2
      have hu : (n : ℝ) ≤ radius z i := by
        rw [← hn]
        exact Nat.floor_le (radius_nonneg z i)
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      exact (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) hb).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) b)
    _ = (t.card : ℝ) * (((n : ℝ)+1) ^ (Fintype.card d + 2))⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5*((n : ℝ)+1)) ^ Fintype.card d *
        (((n : ℝ)+1) ^ (Fintype.card d + 2))⁻¹ :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (5 : ℝ) ^ Fintype.card d * (1 / ((n : ℝ) + 1)^2) := by
      rw [mul_pow, pow_add]
      field_simp

/-- A dimension-dependent constant independent of the translation and power. -/
def latticeConst (d : Type) [Fintype d] : ℝ :=
  (5 : ℝ) ^ Fintype.card d * ∑' n : ℕ, 1 / ((n : ℝ) + 1)^2

omit [DecidableEq d] in
theorem latticeConst_nonneg : 0 ≤ latticeConst d := by
  unfold latticeConst
  exact mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity)

theorem lattice_bound (s : Finset (d → ℤ)) (z : d → ℝ) {b : ℕ}
    (hb : Fintype.card d + 2 ≤ b) :
    ∑ i ∈ s, ((1 + radius z i)^b)⁻¹ ≤ latticeConst d := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow (p := 2) |>.mpr (by decide))
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := s.image (shell z)) (g := shell z) (fun i hi => Finset.mem_image_of_mem _ hi)]
  refine (Finset.sum_le_sum fun n _ => shell_bound s z n b hb).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun n _ => by positivity))
    (by positivity)

end Lorentz.Smooth
