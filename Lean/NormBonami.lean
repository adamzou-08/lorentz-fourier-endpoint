import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
A real-variable proof of the sharp two-point inequality for every real
exponent r ≥ 2. Its vector form follows by convexity and the parallelogram law.
-/
noncomputable section
open Set
namespace Lorentz.Norm

private lemma bound_at_left {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x)
    (F : ℝ → ℝ)
    (hF : ∀ t : ℝ, ∃ d, HasDerivAt F d t ∧ (0 < t → t < x → d ≤ 0)) :
    F y ≤ F 0 := by
  have h : AntitoneOn F (Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hF t).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t _ => (hF t).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨d,hd,hneg⟩ := hF t
    rw [hd.deriv]
    exact hneg ht.1 ht.2
  exact h ⟨le_rfl, hy.trans hxy⟩ ⟨hy,hxy⟩ hy

private lemma rpow_shift {a : ℝ} (ha : 0 < a) (p : ℝ) :
    a ^ p = a ^ (p - 1) * a := by
  rw [Real.rpow_sub_one ha.ne', div_mul_cancel₀ _ ha.ne']

private lemma slope_sign {x y r : ℝ} (hr : 2 ≤ r) (hy : 0 ≤ y) (hxy : y ≤ x) :
    (x + y) ^ (r - 1) * (x - (r - 1) * y) ≤
      (x - y) ^ (r - 1) * (x + (r - 1) * y) := by
  let H := fun t : ℝ => (x + t) ^ (r - 1) * (x - (r - 1) * t) -
    (x - t) ^ (r - 1) * (x + (r - 1) * t)
  have h : H y ≤ H 0 := by
    apply bound_at_left hy hxy
    intro t
    have hd := hasDerivAt_id' t
    have hp := (hd.const_add x).rpow_const (p := r - 1) (Or.inr (by linarith))
    have hm := (hd.const_sub x).rpow_const (p := r - 1) (Or.inr (by linarith))
    have hq := hd.const_mul (r - 1)
    refine ⟨_, (hp.mul (hq.const_sub x)).sub (hm.mul (hq.const_add x)), ?_⟩
    intro ht htx
    have hx1 : 0 < x + t := by linarith
    have hx2 : 0 < x - t := by linarith
    have hle := Real.rpow_le_rpow hx2.le (by linarith : x - t ≤ x + t)
      (by linarith : 0 ≤ r - 1 - 1)
    simp only [rpow_shift hx1 (r-1), rpow_shift hx2 (r-1)]
    have hp0 : 0 ≤ r * (r-1) * t := by
      have : 0 < r-1 := by linarith
      positivity
    linarith only [mul_le_mul_of_nonneg_left hle hp0]
  simpa [H, sub_nonpos] using h

lemma square_half {x : ℝ} (hx : 0 ≤ x) (r : ℝ) :
    (x ^ 2) ^ (r / 2) = x ^ r := by
  rw [← Real.rpow_natCast_mul hx, show ((2 : ℕ) : ℝ) * (r / 2) = r by norm_num; ring]

private lemma bonami_sorted {x y r : ℝ} (hr : 2 ≤ r) (hy : 0 ≤ y) (hxy : y ≤ x) :
    ((x + y) ^ 2) ^ (r / 2) + ((x - y) ^ 2) ^ (r / 2) ≤
      2 * (x ^ 2 + (r - 1) * y ^ 2) ^ (r / 2) := by
  have hx := hy.trans hxy
  rw [square_half (add_nonneg hx hy), square_half (sub_nonneg.mpr hxy)]
  rcases hx.eq_or_lt with hz|hx
  · have hyz : y = 0 := by linarith
    rw [← hz, hyz]
    simp [Real.zero_rpow (by linarith : r ≠ 0), Real.zero_rpow (by linarith : r/2 ≠ 0)]
  have hr1 : 0 < r - 1 := by linarith
  let S := fun t : ℝ => x ^ 2 + (r - 1) * t ^ 2
  have hS : ∀ t, 0 < S t := by intro t; unfold S; positivity
  let H := fun t : ℝ => ((x+t) ^ r + (x-t) ^ r) / (S t) ^ (r/2)
  have h : H y ≤ H 0 := by
    apply bound_at_left hy hxy
    intro t
    have hd := hasDerivAt_id' t
    have hp := (hd.const_add x).rpow_const (p := r) (Or.inr (by linarith))
    have hm := (hd.const_sub x).rpow_const (p := r) (Or.inr (by linarith))
    have hq := ((((hd.pow 2).const_mul (r-1)).const_add (x ^ 2))).rpow_const
      (p := r/2) (Or.inr (by linarith))
    have hqt : (S t) ^ (r/2) ≠ 0 := (Real.rpow_pos_of_pos (hS t) _).ne'
    refine ⟨_, (hp.add hm).div hq hqt, ?_⟩
    intro ht htx
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (slope_sign hr ht.le htx.le)
      (show 0 ≤ r * x * (S t) ^ (r/2 - 1) by
        have := hS t
        positivity)
    unfold S at hmul
    have hq' : 0 < x ^ 2 + (r-1) * t ^ 2 := hS t
    simp only [S, Pi.add_apply, Pi.pow_apply, rpow_shift (add_pos hx ht) r, rpow_shift (sub_pos.mpr htx) r,
      rpow_shift hq' (r/2), Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith only [hmul]
  have h0 : H 0 = 2 := by
    simp only [H,S,add_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,square_half hx.le r]
    rw [div_eq_iff (Real.rpow_pos_of_pos hx _).ne']
    ring
  rw [h0] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (hS y) _)).mp h

private lemma bonami_scalar {x y r : ℝ} (hr : 2 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x + y) ^ 2) ^ (r / 2) + ((x - y) ^ 2) ^ (r / 2) ≤
      2 * (x ^ 2 + (r - 1) * y ^ 2) ^ (r / 2) := by
  rcases le_total y x with hxy|hxy
  · exact bonami_sorted hr hy hxy
  rw [add_comm x y, show (x - y) ^ 2 = (y - x) ^ 2 by ring]
  have hr' : 0 < r - 1 := by linarith
  refine (bonami_sorted hr hx hxy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) (by norm_num))
  linarith only [mul_nonneg (by linarith : 0 ≤ r - 2)
    (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2))]

private lemma convex_pair {a b s t p : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : a ≤ t) (hb : b ≤ t) (he : a + b = s + t) :
    a ^ p + b ^ p ≤ s ^ p + t ^ p := by
  rcases (show s ≤ t by linarith).eq_or_lt with e|e
  · have : a = s := by linarith
    have : b = t := by linarith
    rw [‹a = s›, ‹b = t›]
  let u := (t - a) / (t - s)
  let v := (a - s) / (t - s)
  have hd := sub_pos.mpr e
  have hu : 0 ≤ u := div_nonneg (by linarith) hd.le
  have hv : 0 ≤ v := div_nonneg (by linarith) hd.le
  have huv : u + v = 1 := by unfold u v; field_simp; ring
  have h1 := (convexOn_rpow hp).2 (mem_Ici.mpr hs) (mem_Ici.mpr ht) hu hv huv
  have h2 := (convexOn_rpow hp).2 (mem_Ici.mpr hs) (mem_Ici.mpr ht) hv hu
    ((add_comm _ _).trans huv)
  have he1 : u * s + v * t = a := by unfold u v; field_simp; ring
  have he2 : v * s + u * t = b := by
    rw [show b = s + t - a by linarith]
    unfold u v
    field_simp
    ring
  simp only [smul_eq_mul, he1, he2] at h1 h2
  linarith only [h1,h2,congrArg (fun x => x * (s ^ p + t ^ p)) huv]

theorem bonami {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 2 ≤ r) (x y : E) :
    ‖x + y‖ ^ r + ‖x - y‖ ^ r ≤ 2 * (‖x‖ ^ 2 + (r - 1) * ‖y‖ ^ 2) ^ (r/2) := by
  rw [← square_half (norm_nonneg (x+y)) r, ← square_half (norm_nonneg (x-y)) r]
  refine le_trans (convex_pair (by linarith : 1 ≤ r/2)
    (sq_nonneg (‖x‖ - ‖y‖)) (sq_nonneg (‖x‖ + ‖y‖))
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2) ?_) ?_
  · linarith only [parallelogram_law_with_norm ℝ x y]
  · rw [add_comm]
    exact bonami_scalar hr (norm_nonneg x) (norm_nonneg y)

end Lorentz.Norm
