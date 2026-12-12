import SmoothLattice

/-!
Exact smoothing weights and centered cubes.  Write u = √L and z = h x.
The reciprocal weight max(1, (‖z-k‖/u)^b) implements precisely the cutoff
in (16), including at the origin.
-/
noncomputable section
open Finset
namespace Lorentz.Smooth

variable {d : Type} [Fintype d] {u C : ℝ} {b : ℕ}

/-- w is one on the central region and decays with power b outside it. -/
def weight (u : ℝ) (b : ℕ) (r : ℝ) := (max 1 ((r/u)^b))⁻¹

theorem weight_pos (u : ℝ) (b : ℕ) (r : ℝ) : 0 < weight u b r :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

theorem weight_le_one (u : ℝ) (b : ℕ) (r : ℝ) : weight u b r ≤ 1 :=
  inv_le_one_of_one_le₀ (le_max_left _ _)

/-- A single Schwartz seminorm suffices because b may be chosen freely. -/
theorem excess_bound {a r : ℝ} (hu : 0 < u) (hr : 0 ≤ r)
    (ha : |a| * (1+r)^b ≤ C) :
    a ^ 2 / weight u b r - a ^ 2 ≤ (C^2 / u^b) * ((1+r)^b)⁻¹ := by
  have ha' : a ^ 2 * (1+r)^b * (1+r)^b ≤ C^2 := by
    have h := pow_le_pow_left₀ (by positivity) ha 2
    rw [mul_pow, sq_abs, sq ((1+r)^b), ← mul_assoc] at h
    exact h
  have hb' : a ^ 2 * r^b * (1+r)^b ≤ C^2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (by linarith : r ≤ 1+r) b)
        (sq_nonneg _)) (by positivity)).trans ha'
  have hmax : max 1 ((r/u)^b) - 1 ≤ (r/u)^b := by
    rw [sub_le_iff_le_add]
    have h : 0 ≤ (r/u)^b := by positivity
    exact max_le (by linarith) (by linarith)
  calc
    _ = a^2 * (max 1 ((r/u)^b) - 1) := by rw [weight, div_inv_eq_mul]; ring
    _ ≤ a^2 * (r/u)^b := mul_le_mul_of_nonneg_left hmax (sq_nonneg _)
    _ ≤ (C^2 / u^b) * ((1+r)^b)⁻¹ := by
      rw [div_pow, ← mul_div_assoc, ← div_eq_mul_inv]
      rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
      exact hb'

/-- The excess in (16), uniform over every translated lattice. -/
theorem schwartz_excess [DecidableEq d] (hu : 0 < u)
    (hb : Fintype.card d + 2 ≤ b) (z : d → ℝ) (ψ : (d → ℤ) → ℂ)
    (hψ : ∀ i, ‖ψ i‖ * (1 + radius z i)^b ≤ C) (s : Finset (d → ℤ)) :
    ∑ i ∈ s, (‖ψ i‖ ^ 2 / weight u b (radius z i) - ‖ψ i‖ ^ 2) ≤
      (C^2 / u^b) * latticeConst d := by
  have hi (i : d → ℤ) : ‖ψ i‖ ^ 2 / weight u b (radius z i) - ‖ψ i‖ ^ 2 ≤
      (C^2 / u^b) * ((1 + radius z i)^b)⁻¹ :=
    excess_bound hu (radius_nonneg z i) (by rw [abs_norm]; exact hψ i)
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (lattice_bound s z hb) (by positivity)

/-- Label of the half-open tile of side length u² containing z-i. -/
def label (u : ℝ) (z : d → ℝ) (i : d → ℤ) : d → ℤ :=
  fun j => ⌊(z j - (i j : ℝ)) / u^2 + 1/2⌋

omit [Fintype d] in
theorem label_coord (hu : 0 < u) (z : d → ℝ) (i : d → ℤ) (j : d) :
    |(z j - (i j : ℝ)) - u^2 * (label u z i j : ℝ)| ≤ u^2/2 := by
  let t := z j - (i j : ℝ)
  have hl : (label u z i j : ℝ) ≤ t / u^2 + 1/2 := Int.floor_le _
  have hh : t / u^2 + 1/2 < (label u z i j : ℝ) + 1 := Int.lt_floor_add_one _
  have hd : 0 < u^2 := by positivity
  have hl' := (le_div_iff₀ hd).mp (show (label u z i j : ℝ) - 1/2 ≤ t / u^2 by linarith)
  have hh' := (div_lt_iff₀ hd).mp (show t / u^2 < (label u z i j : ℝ) + 1/2 by linarith)
  change |t - u^2 * (label u z i j : ℝ)| ≤ u^2/2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem label_bound (hu : 0 < u) (z : d → ℝ) (i : d → ℤ) :
    radius 0 (label u z i) ≤ radius z i / u^2 + 1/2 := by
  have hr := radius_nonneg z i
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ radius z i / u^2 + 1/2)).mpr
  intro j
  simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, norm_neg, Real.norm_eq_abs]
  have ha := abs_le.mp (label_coord hu z i j)
  have hb := abs_le.mp (radius_coord z i j)
  have hd : 0 < u^2 := by positivity
  apply abs_le.mpr
  constructor
  · have he : -(label u z i j : ℝ) - 1/2 ≤ radius z i / u^2 :=
      (le_div_iff₀ hd).mpr (by linarith)
    linarith
  · have he : (label u z i j : ℝ) - 1/2 ≤ radius z i / u^2 :=
      (le_div_iff₀ hd).mpr (by linarith)
    linarith

theorem radius_one {m : d → ℤ} (hm : m ≠ 0) : 1 ≤ radius 0 m := by
  obtain ⟨j,hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! hx
    exact hm (funext hx)
  have h : (1 : ℝ) ≤ |(m j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  simpa using h.trans (by simpa using radius_coord 0 m j : |(m j : ℝ)| ≤ radius 0 m)

theorem label_finite [DecidableEq d] {X : Type*} (hu : 0 < u)
    {z : X → d → ℝ} {V : ℝ} (hz : ∀ x, ‖z x‖ ≤ V) (i : d → ℤ) :
    ∃ t : Finset (d → ℤ), ∀ x, label u (z x) i ∈ t := by
  let A := (V + ‖fun j => (i j : ℝ)‖) / u^2
  refine ⟨nearBox 0 ⌈A⌉₊, fun x => mem_nearBox (fun j => ?_)⟩
  refine (radius_coord 0 (label u (z x) i) j).trans ((label_bound hu (z x) i).trans ?_)
  have hx : radius (z x) i ≤ V + ‖fun j => (i j : ℝ)‖ :=
    (norm_sub_le _ _).trans (add_le_add (hz x) le_rfl)
  have hy : radius (z x) i / u^2 ≤ A := div_le_div_of_nonneg_right hx (sq_nonneg _)
  linarith [Nat.le_ceil A]

/-- A summable majorant on all noncentral tiles. -/
def tileWeight [DecidableEq d] (u : ℝ) (b : ℕ) (m : d → ℤ) : ℝ :=
  if m = 0 then 1 else (4/u)^b * ((1+radius 0 m)^b)⁻¹

theorem tileWeight_nonneg [DecidableEq d] (hu : 0 < u) (b : ℕ) (m : d → ℤ) :
    0 ≤ tileWeight u b m := by
  have := radius_nonneg 0 m
  unfold tileWeight
  split <;> positivity

theorem tileWeight_dom [DecidableEq d] (hu : 0 < u) (b : ℕ) (z : d → ℝ) (i : d → ℤ) :
    weight u b (radius z i) ≤ tileWeight u b (label u z i) := by
  unfold tileWeight
  split
  · exact weight_le_one _ _ _
  rename_i hm
  have hl := label_bound hu z i
  have hm' := radius_one hm
  have h : (1 + radius 0 (label u z i)) * u^2 ≤ 4 * radius z i := by
    have h' := (le_div_iff₀ (by positivity : 0 < u^2)).mp
      (show (1 + radius 0 (label u z i))/4 ≤ radius z i / u^2 by linarith)
    linarith
  have hx : 0 < (1 + radius 0 (label u z i)) * u / 4 := by positivity
  have hy : (1 + radius 0 (label u z i)) * u / 4 ≤ radius z i / u :=
    (le_div_iff₀ hu).mpr (by linarith)
  have hz := (pow_le_pow_left₀ hx.le hy b).trans (le_max_right (1 : ℝ) _)
  unfold weight
  rw [← one_div]
  refine (one_div_le_one_div_of_le (pow_pos hx b) hz).trans_eq ?_
  rw [div_pow, mul_pow, div_pow]
  field_simp

theorem tile_tail [DecidableEq d] (hu : 0 < u)
    (hb : Fintype.card d + 2 ≤ b) (t : Finset (d → ℤ)) (ht : 0 ∉ t) :
    ∑ m ∈ t, tileWeight u b m ≤ (4/u)^b * latticeConst d := by
  calc
    _ = ∑ m ∈ t, (4/u)^b * ((1+radius 0 m)^b)⁻¹ :=
      Finset.sum_congr rfl fun m hm =>
        ite_eq_right (show m ≠ 0 from fun h => ht (h ▸ hm))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (lattice_bound t 0 hb) (by positivity)

end Lorentz.Smooth
