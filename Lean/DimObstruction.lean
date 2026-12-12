import WeakBall
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# The dimensional obstruction for smaller extension exponents

The weak estimate already forces the dimension of any full-mass set to
be at least 2d/u. The strong statement includes membership in Lᵘ, so that
conversion of the extended norm to a real number is always justified.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Geom
open Rearr

variable {u t K α : ℝ}

theorem rearr_le_lpNorm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ρ : Measure X} {f : X → E} (hu : 0 < u) (ht : 0 < t)
    (hf : MemLp f (ENNReal.ofReal u) ρ) :
    t ^ (1 / u) * rearr ρ f t ≤ lpNorm f (ENNReal.ofReal u) ρ := by
  have ht' := Real.rpow_pos_of_pos ht (1/u)
  rw [mul_comm, ← le_div_iff₀ ht']
  by_contra! h
  obtain ⟨a, ha, hat⟩ := exists_between h
  have ha0 : 0 < a := (div_nonneg lpNorm_nonneg ht'.le).trans_lt ha
  have hm : ENNReal.ofReal t ≤ ρ {x | ENNReal.ofReal a ≤ ‖f x‖ₑ} := by
    refine (measure_gt_of_lt_rearr ha0.le hat).le.trans (measure_mono ?_)
    intro x hx
    change a < ‖f x‖ at hx
    change ENNReal.ofReal a ≤ ‖f x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx.le
  have hp := ENNReal.ofReal_pos.mpr hu
  have hmark := mul_meas_ge_le_pow_eLpNorm' ρ hp.ne' ENNReal.ofReal_ne_top
    (f := f) (ENNReal.ofReal a)
  rw [ENNReal.toReal_ofReal hu.le] at hmark
  have hm' := (mul_le_mul_right hm ((ENNReal.ofReal a)^u)).trans hmark
  have hb := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hu.le hf.eLpNorm_ne_top) hm'
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal ha0.le,
      ENNReal.toReal_ofReal ht.le, ← ENNReal.toReal_rpow, toReal_eLpNorm] at hb
  have ha' := (div_lt_iff₀ ht').mp ha
  have hpow := Real.rpow_lt_rpow lpNorm_nonneg ha' hu
  rw [Real.mul_rpow ha0.le ht'.le, ← Real.rpow_mul ht.le, one_div_mul_cancel hu.ne',
    Real.rpow_one] at hpow
  exact hpow.not_ge hb

variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {F : Set (Space d)}

/-- A strong L²-to-Lᵘ estimate for the extension on the whole ambient space. -/
def StrongEstimate (μ : ProbabilityMeasure (Space d)) (u K : ℝ) : Prop :=
  ∀ g : Space d → ℂ, MemLp g 2 (μ : Measure (Space d)) →
    MemLp (extension μ g) (ENNReal.ofReal u) volume ∧
    lpNorm (extension μ g) (ENNReal.ofReal u) volume ≤ K * lpNorm g 2 (μ : Measure (Space d))

theorem weak_of_strong (hu : 0 < u) (h : StrongEstimate μ u K) :
    WeakEstimate μ u K := by
  intro g hg t ht
  exact (rearr_le_lpNorm hu ht (h g hg).1).trans (h g hg).2

theorem no_smaller_weak (ha : 0 < α) (hμ : (μ : Measure (Space d)) F = 1)
    (hdim : dimH F = ENNReal.ofReal α) (hu : 0 < u) (hu' : u < 2 * (d : ℝ) / α) :
    ¬ WeakEstimate μ u K := by
  intro hw
  have hlt : α < 2 * (d : ℝ) / u := by
    rw [lt_div_iff₀ hu, mul_comm]
    exact (lt_div_iff₀ ha).mp hu'
  have hl := le_dimH_of_ballGrowth (ha.trans hlt) hμ (growth_of_weak hw)
  rw [hdim] at hl
  exact hlt.not_ge ((ENNReal.ofReal_le_ofReal_iff ha.le).mp hl)

theorem no_smaller_strong (ha : 0 < α) (hμ : (μ : Measure (Space d)) F = 1)
    (hdim : dimH F = ENNReal.ofReal α) (hu : 0 < u) (hu' : u < 2 * (d : ℝ) / α) :
    ¬ StrongEstimate μ u K :=
  fun h => no_smaller_weak ha hμ hdim hu hu' (weak_of_strong hu h)

end Lorentz.Geom
