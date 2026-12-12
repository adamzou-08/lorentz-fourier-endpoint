import GreedLDual
import Mathlib.Tactic.FieldSimp

/-! Equal-weight empirical measures and transfer of simultaneous scalar
second-moment bounds to the operator norm, including repeated observations. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory
open scoped ENNReal

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {n : ℕ} {H A D : ℝ}

/-- The equal-weight empirical law. Its definition allows repeated points. -/
def empirical (x : Fin n → Ω) : Measure Ω :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i)

theorem empirical_prob (hn : 0 < n) (x : Fin n → Ω) :
    IsProbabilityMeasure (empirical x) := by
  constructor
  have hne : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  simp [empirical, ENNReal.inv_mul_cancel hne (by finiteness)]

theorem empirical_integral [MeasurableSingletonClass Ω] (x : Fin n → Ω) (f : Ω → ℝ) :
    (∫ t, f t ∂empirical x) = (∑ i, f (x i)) / n := by
  rw [empirical, integral_smul_measure, integral_finsetSum_measure
    (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    div_eq_inv_mul]

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev UnitDual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  {ℓ : E →L[ℂ] ℂ // ‖ℓ‖ ≤ 1}

def test (v : Ω → E) (H : ℝ) (ℓ : UnitDual E) (x : Ω) : ℂ :=
  ℓ.val ((H:ℂ)⁻¹ • v x)

omit [MeasurableSpace Ω] in
theorem test_bound {v : Ω → E} (hH : 0 < H) (hv : ∀ x, ‖v x‖ ≤ H)
    (ℓ : UnitDual E) (x : Ω) : ‖test v H ℓ x‖ ≤ 1 := by
  have h : ‖(H:ℂ)⁻¹ • v x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le,
      inv_mul_le_iff₀ hH, mul_one]
    exact hv x
  exact (ℓ.val.le_opNorm _).trans
    ((mul_le_mul ℓ.property h (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

omit [MeasurableSpace Ω] in
theorem test_continuous [TopologicalSpace Ω] {v : Ω → E} (hv : Continuous v)
    (H : ℝ) (ℓ : UnitDual E) : Continuous (test v H ℓ) :=
  ℓ.val.continuous.comp (hv.const_smul ((H:ℂ)⁻¹))

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- If all scalar tests obey a simultaneous empirical bound, then the same
sample obeys the operator bound in (9), with all normalizing factors. -/
theorem empirical_transfer [MeasurableSingletonClass Ω] {v : Ω → E} (hv : MemLp v 2 μ)
    (hn : 0 < n) (x : Fin n → Ω) (hx : MemLp v 2 (empirical x))
    (hH : 0 < H) (hA : 0 ≤ A)
    (h : ∀ ℓ : UnitDual E, (∑ i, ‖test v H ℓ (x i)‖ ^ 2) ≤
        A * n * (∫ t, ‖test v H ℓ t‖ ^ 2 ∂μ) + D) :
    ‖synthesis hx‖ ^ 2 ≤ A * ‖synthesis hv‖ ^ 2 + H ^ 2 * D / n := by
  let w := ((H:ℂ)⁻¹) • v
  have hμ : MemLp w 2 μ := hv.const_smul _
  have hν : MemLp w 2 (empirical x) := hx.const_smul _
  have hn' : 0 < (n:ℝ) := by positivity
  have h' : ‖synthesis hν‖ ^ 2 ≤ A * ‖synthesis hμ‖ ^ 2 + D / n := by
    apply opNorm_sq_le_of_moments
    intro ℓ hℓ
    rw [empirical_integral]
    have h0 : (∑ i, ‖ℓ (w (x i))‖ ^ 2) ≤
        A * n * (∫ t, ‖ℓ (w t)‖ ^ 2 ∂μ) + D := h ⟨ℓ,hℓ⟩
    have h1 := (moment_le_opNorm_sq hμ hℓ)
    rw [div_le_iff₀ hn']
    refine h0.trans ?_
    rw [add_mul, div_mul_cancel₀ D hn'.ne', mul_right_comm A (‖synthesis hμ‖ ^ 2)]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) le_rfl
  have hp : ‖synthesis hμ‖ ^ 2 = ‖synthesis hv‖ ^ 2 / H ^ 2 :=
    (sSup_moments hμ).symm.trans (normalized_duality hv H)
  have he : ‖synthesis hν‖ ^ 2 = ‖synthesis hx‖ ^ 2 / H ^ 2 :=
    (sSup_moments hν).symm.trans (normalized_duality hx H)
  rw [hp, he, div_le_iff₀ (by positivity : 0 < H ^ 2)] at h'
  refine h'.trans_eq ?_
  field_simp

#print axioms empirical_transfer
end Lorentz.Net
