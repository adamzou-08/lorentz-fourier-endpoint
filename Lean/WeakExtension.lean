import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import WeakRearr
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

def phase (x ξ : Space d) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_phase (x ξ : Space d) : ‖phase x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_phase (x : Space d) : Continuous (phase x) := by
  unfold phase
  fun_prop

def phaseBC (x : Space d) : Space d →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨phase x, continuous_phase x⟩ 2 (by
    intro a b
    simpa using (dist_le_norm_add_norm (phase x a) (phase x b)).trans
      (by rw [norm_phase, norm_phase]; norm_num : ‖phase x a‖ + ‖phase x b‖ ≤ 2))

def extension (ν : Measure (Space d)) (u : Space d → ℂ) (x : Space d) : ℂ :=
  ∫ ξ, phase x ξ * u ξ ∂ν

theorem norm_extension_le (hg : MemLp g 2 (μ : Measure (Space d))) (x : Space d) :
    ‖extension μ g x‖ ≤ lpNorm g 2 (μ : Measure (Space d)) := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, norm_phase, one_mul]
  rw [← lpNorm_one_eq_integral_norm hg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2))

theorem extension_int (hg : MemLp g 2 (μ : Measure (Space d))) (x : Space d) :
    Integrable (fun ξ => phase x ξ * g ξ) (μ : Measure (Space d)) :=
  (hg.integrable (by norm_num)).bdd_mul (continuous_phase x).aestronglyMeasurable
    (c:=1) (Eventually.of_forall fun ξ => (norm_phase x ξ).le)

theorem extension_sub {f : Space d → ℂ} (hf : MemLp f 2 (μ : Measure (Space d)))
    (hg : MemLp g 2 (μ : Measure (Space d))) (x : Space d) :
    extension μ f x - extension μ g x = extension μ (f - g) x := by
  unfold extension
  rw [← integral_sub (extension_int hf x) (extension_int hg x)]
  simp only [Pi.sub_apply, mul_sub]

theorem bc_mem (ν : ProbabilityMeasure (Space d)) (f : Space d →ᵇ ℂ) :
    MemLp f 2 (ν : Measure (Space d)) :=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (.of_forall fun x => f.norm_coe_le_norm x)

theorem extension_tendsto {ν : ℕ → ProbabilityMeasure (Space d)}
    (h : Tendsto ν atTop (𝓝 μ)) (f : Space d →ᵇ ℂ) (x : Space d) :
    Tendsto (fun i => extension (ν i) f x) atTop (𝓝 (extension μ f x)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp h (phaseBC x * f)

theorem bc_lpNorm_tendsto {ν : ℕ → ProbabilityMeasure (Space d)}
    (h : Tendsto ν atTop (𝓝 μ)) (f : Space d →ᵇ ℂ) :
    Tendsto (fun i => lpNorm f 2 (ν i : Measure (Space d))) atTop
      (𝓝 (lpNorm f 2 (μ : Measure (Space d)))) := by
  have he (σ : ProbabilityMeasure (Space d)) : lpNorm f 2 (σ : Measure (Space d)) =
      (∫ ξ, ‖f ξ‖ ^ (2:ℕ) ∂(σ : Measure (Space d))) ^ (2:ℝ)⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (bc_mem σ f).aestronglyMeasurable]
    norm_num
  simp_rw [he]
  let q : Space d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => ‖f x‖ ^ (2:ℕ), by fun_prop⟩ (‖f‖^2 + ‖f‖^2) (by
      intro a b
      refine (dist_le_norm_add_norm _ _).trans (add_le_add ?_ ?_)
      · simpa using pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm a) 2
      · simpa using pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm b) 2)
  have hi := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp h
    q
  exact (Real.continuousAt_rpow_const _ (2:ℝ)⁻¹ (.inr (by positivity))).tendsto.comp hi

