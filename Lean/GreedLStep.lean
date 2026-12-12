import ComplexEntropy
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.FinCases

/-! The quadratic descent step for a complex normed space satisfying (5).
The functional norming a point is fixed independently of the target. -/

noncomputable section
namespace Lorentz.Net

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {C : ℝ}

/-- Smoothness hypothesis (5), with C = r - 1 in the Lorentz space argument. -/
def Smooth (E : Type*) [NormedAddCommGroup E] (C : ℝ) : Prop :=
  ∀ g h : E, ‖g + h‖ ^ 2 + ‖g - h‖ ^ 2 ≤
    2 * ‖g‖ ^ 2 + 2 * C * ‖h‖ ^ 2

/-- A Hahn–Banach choice at every point, including the origin. -/
def dualUnit (g : E) : E →L[ℂ] ℂ :=
  Classical.choose (exists_dual_vector'' ℂ g)

theorem dualUnit_bound (g : E) : ‖dualUnit g‖ ≤ 1 :=
  (Classical.choose_spec (exists_dual_vector'' ℂ g)).1

theorem dualUnit_eval (g : E) : dualUnit g g = (‖g‖ : ℂ) :=
  (Classical.choose_spec (exists_dual_vector'' ℂ g)).2

def J (g : E) : E →L[ℂ] ℂ := (‖g‖ : ℂ) • dualUnit g

@[simp] theorem J_zero : J (0 : E) = 0 := by
  ext x
  simp [J, smul_apply]

theorem J_apply_re (g : E) : (J g g).re = ‖g‖ ^ 2 := by
  simp only [J, smul_apply, smul_eq_mul, dualUnit_eval,
    Complex.re_ofReal_mul, Complex.ofReal_re, sq]

theorem J_bound (g h : E) : (J g h).re ≤ ‖g‖ * ‖h‖ := by
  have hn : ‖J g‖ ≤ ‖g‖ := by
    rw [J, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (dualUnit_bound g) (norm_nonneg g)
  exact (Complex.re_le_norm _).trans
    (((J g).le_opNorm h).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg h)))

theorem supporting (g h : E) : ‖g‖ ^ 2 - 2 * (J g h).re ≤ ‖g - h‖ ^ 2 := by
  have he := J_bound g (g - h)
  rw [map_sub, Complex.sub_re, J_apply_re] at he
  nlinarith only [he, sq_nonneg (‖g‖ - ‖g - h‖)]

def potential (ℓ : E →L[ℂ] ℂ) (g : E) : ℝ := ‖g‖ ^ 2 / 2 - (ℓ g).re

@[simp] theorem potential_zero (ℓ : E →L[ℂ] ℂ) : potential ℓ 0 = 0 := by
  simp [potential]

theorem potential_min {ℓ : E →L[ℂ] ℂ} (hℓ : ‖ℓ‖ ≤ 1) (g : E) :
    -(1 / 2) ≤ potential ℓ g := by
  have he := (Complex.re_le_norm (ℓ g)).trans ((ℓ.le_opNorm g).trans
    (mul_le_mul_of_nonneg_right hℓ (norm_nonneg g)))
  unfold potential
  nlinarith only [he, sq_nonneg (‖g‖ - 1)]

theorem potential_add (hs : Smooth E C) (ℓ : E →L[ℂ] ℂ) (g h : E) :
    potential ℓ (g + h) ≤ potential ℓ g + ((J g - ℓ) h).re + C * ‖h‖ ^ 2 := by
  simp only [potential, map_add, Complex.add_re, sub_apply, Complex.sub_re]
  linarith only [hs g h, supporting g h]

/-- Complex linearity determines the signs of the two imaginary updates. -/
def axis (j : Fin 4) : ℂ :=
  if j.val = 0 then 1 else if j.val = 1 then -1 else
  if j.val = 2 then -Complex.I else Complex.I

@[simp] theorem axis_norm (j : Fin 4) : ‖axis j‖ = 1 := by
  fin_cases j <;> simp [axis]

theorem axis_slope (j : Fin 4) (z a : ℂ) :
    (axis j * (a - z)).re = DJR.Greedy.slope (z - a) j := by
  fin_cases j <;> simp [axis, DJR.Greedy.slope, Complex.mul_re]

def update (v : E) (j : Fin 4) (y : ℝ) : E :=
  (y : ℂ) • (axis j • v)

theorem potential_step (hs : Smooth E C) (hC : 0 ≤ C) (ℓ : E →L[ℂ] ℂ) (g v : E)
    (hv : ‖v‖ ≤ 1) (j : Fin 4) (y : ℝ) (hy : 0 ≤ y) :
    potential ℓ (g + update v j y) ≤ potential ℓ g +
      y * DJR.Greedy.slope (ℓ v - J g v) j + C * y ^ 2 := by
  have hu : ‖update v j y‖ ≤ y := by
    rw [update, norm_smul, norm_smul, axis_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hy]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hy
  refine (potential_add hs ℓ g _).trans ?_
  have hslope : ((J g - ℓ) (update v j y)).re =
      y * DJR.Greedy.slope (ℓ v - J g v) j := by
    rw [update, map_smul, map_smul, sub_apply, smul_eq_mul, smul_eq_mul,
      Complex.re_ofReal_mul, axis_slope]
  rw [hslope]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hC)

end Lorentz.Net
