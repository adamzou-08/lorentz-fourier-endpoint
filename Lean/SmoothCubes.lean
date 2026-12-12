import SmoothWeight

/-! From translated cubes to an arbitrary bounded output window.
All data are evaluated at z(x)=hx. The hypercube side in physical
coordinates is u²/h. -/
noncomputable section
open Finset
namespace Lorentz.Smooth
variable {X : Type*} {d : Type} [Fintype d]

/-- Monotonicity, retaining constant one. -/
theorem SquareControl.mono {Good : (X → ℂ) → Prop} {S : (X → ℂ) → ℝ}
    (hc : SquareControl Good S) {f g : X → ℂ}
    (hf : Good f) (hg : Good g) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : S f ≤ S g := by
  have hh := hc ({()} : Finset Unit) (fun _ => 1) (fun _ => g) f
    (fun _ _ => zero_le_one) hf (fun _ _ => hg)
    (fun x => by simpa using pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
  simpa using hh

/-- Cut a test down to a closed translated cube. -/
def cut (z : X → d → ℝ) (u : ℝ) (y : d → ℝ) (g : X → ℂ) (x : X) : ℂ :=
  if ‖z x - y‖ ≤ u^2/2 then g x else 0

def center (u : ℝ) (i m : d → ℤ) : d → ℝ :=
  fun j => (i j : ℝ) + u^2 * (m j : ℝ)

theorem label_inside {u : ℝ} (hu : 0 < u) (z : d → ℝ) (i : d → ℤ) :
    ‖z - center u i (label u z i)‖ ≤ u^2/2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ u^2/2)).mpr
  intro j
  simpa only [Pi.sub_apply, center, Real.norm_eq_abs, ← sub_sub] using label_coord hu z i j

theorem label_tile_le [DecidableEq d] {u : ℝ} (hu : 0 < u) (z : X → d → ℝ)
    (f : (d → ℤ) → X → ℂ) (i m : d → ℤ) (x : X) :
    ‖onTile (fun k x => label u (z x) k) f i m x‖ ≤
      ‖cut z u (center u i m) (f i) x‖ := by
  unfold onTile
  split
  · rename_i h
    subst m
    simp [cut, label_inside hu]
  · rw [norm_zero]
    exact norm_nonneg _

/-- Exact multiplier obtained by the two applications of weighted square summation. -/
def multiplier (d : Type) [Fintype d] (C u : ℝ) (b : ℕ) :=
  (1 + (C^2/u^b) * latticeConst d) * (1 + (4/u)^b * latticeConst d)

theorem cubes [DecidableEq d]
    {Good : (X → ℂ) → Prop} {S : (X → ℂ) → ℝ}
    (hc : SquareControl Good S)
    {z : X → d → ℝ} {f ψ : (d → ℤ) → X → ℂ} {F : X → ℂ}
    {q : (d → ℤ) → ℝ} {b : ℕ} {C K E u V : ℝ}
    (hb : Fintype.card d + 2 ≤ b) (hu : 0 < u) (hK : 0 ≤ K)
    (hz : ∀ x, ‖z x‖ ≤ V)
    (h1 : Good (fun _ => 1)) (hgood : Good F)
    (hG : ∀ i m, Good (onTile (fun k x => label u (z x) k) f i m))
    (hcut : ∀ i y, Good (cut z u y (f i)))
    (hlocal : ∀ i y, S (cut z u y (f i)) ≤ K * q i)
    (hq0 : ∀ i, 0 ≤ q i)
    (hq : HasSum q E) (hf : ∀ i x, ‖f i x‖ ^ 2 ≤ q i)
    (hp : ∀ x, HasSum (fun i => ‖ψ i x‖ ^ 2) 1)
    (hψ : ∀ i x, ‖ψ i x‖ * (1 + radius (z x) i)^b ≤ C)
    (hF : ∀ x, F x = ∑' i, ψ i x * f i x) :
    S F ≤ multiplier d C u b * K * E := by
  have h0 : tileWeight u b (0 : d → ℤ) = 1 := by simp [tileWeight]
  have ht (i m : d → ℤ) :
      S (onTile (fun k x => label u (z x) k) f i m) ≤ K * q i :=
    (hc.mono (hG i m) (hcut i (center u i m))
      (label_tile_le hu z f i m)).trans (hlocal i _)
  exact smooth_window hc (w := fun i x => weight u b (radius (z x) i))
    (B := tileWeight u b) (η := (C^2 / u^b) * latticeConst d)
    (δ := (4/u)^b * latticeConst d) 0
    (mul_nonneg (by positivity) latticeConst_nonneg) hK
    (tileWeight_nonneg hu b) h0 (tile_tail hu hb) (label_finite hu hz)
    (fun _ _ => weight_pos _ _ _) (fun _ _ => weight_le_one _ _ _)
    (fun i x => tileWeight_dom hu b (z x) i)
    h1 hgood hG ht hq0 hq hf hp
    (fun x => schwartz_excess hu hb (z x) (fun i => ψ i x) (fun i => hψ i x)) hF

/-- For b ≥ 2A the multiplier is at most 1 + C' L^(-A), L = u².
The bound C' is fixed independently of the observation window and of L. -/
def lossConst (d : Type) [Fintype d] (C : ℝ) (b : ℕ) : ℝ :=
  let a := C^2 * latticeConst d
  let e := (4:ℝ)^b * latticeConst d
  a + e + a * e

theorem multiplier_le {C u : ℝ} {b A : ℕ} (hu : 1 ≤ u) (hb : 2 * A ≤ b) :
    multiplier d C u b ≤ 1 + lossConst d C b / (u^2)^A := by
  let a := C^2 * latticeConst d
  let e := (4:ℝ)^b * latticeConst d
  have ha : 0 ≤ a := mul_nonneg (sq_nonneg _) latticeConst_nonneg
  have he : 0 ≤ e := mul_nonneg (by positivity) latticeConst_nonneg
  have hp : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hb1 : 1 ≤ u^b := one_le_pow₀ hu
  have hb2 : (u^2)^A ≤ u^b := by rw [← pow_mul]; exact pow_le_pow_right₀ hu hb
  calc
    multiplier d C u b = 1 + (a+e)/u^b + (a*e)/(u^b*u^b) := by
      unfold multiplier a e
      rw [div_pow]
      ring
    _ ≤ 1 + (a+e)/u^b + (a*e)/u^b :=
      add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg ha he) (by positivity)
        (le_mul_of_one_le_right (by positivity) hb1))
    _ = 1 + (a+e+a*e)/u^b := by rw [add_assoc, ← add_div]
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left
      (show 0 ≤ a+e+a*e by positivity) (by positivity) hb2)

end Lorentz.Smooth
