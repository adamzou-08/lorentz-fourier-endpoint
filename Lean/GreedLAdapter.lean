import GreedLIID
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Transport between pointwise energy estimates and synthesis operators.
The equality of the energies is needed only on square-integrable inputs. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory Lorentz.Pair

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E] {v : Ω → E} {U : ℝ}

omit [IsScalarTower ℝ ℂ E] in
/-- Transport of the vector-valued integral by a continuous linear map. -/
theorem synthesis_transport [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F] {w : Ω → F} (hw : MemLp w 2 μ)
    (L : F →L[ℂ] E) {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    (∫ x, g x • L (w x) ∂μ) = L (∫ x, g x • w x ∂μ) := by
  rw [← L.integral_comp_comm (synthesis_integrable hw hg)]
  simp only [map_smul]

omit [CompleteSpace E] in
theorem function_bound (hv : MemLp v 2 μ) (hb : ‖synthesis hv‖ ^ 2 ≤ U)
    (g : Ω → ℂ) (hg : MemLp g 2 μ) :
    ‖∫ x, g x • v x ∂μ‖ ^ 2 ≤ U * (lpNorm g 2 μ)^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((synthesis hv).le_opNorm (hg.toLp g)) 2
  rw [synthesis_on_functions hv hg, mul_pow, Lp.norm_toLp, toReal_eLpNorm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

omit [CompleteSpace E] in
theorem bound_of_functions (hv : MemLp v 2 μ) (hU : 0 ≤ U)
    (h : ∀ g : Ω → ℂ, MemLp g 2 μ →
      ‖∫ x, g x • v x ∂μ‖ ^ 2 ≤ U * (lpNorm g 2 μ)^2) :
    ‖synthesis hv‖ ^ 2 ≤ U := by
  have hop : ‖synthesis hv‖ ≤ Real.sqrt U := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro g
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hU, synthesis_apply]
    have hg : lpNorm (⇑g) 2 μ = ‖g‖ := by rw [← toReal_eLpNorm, Lp.norm_def]
    exact (h g (Lp.memLp g)).trans_eq (by rw [hg])
  exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt hU)

variable [TopologicalSpace Ω] [SecondCountableTopology Ω] [BorelSpace Ω]
  [MeasurableSingletonClass Ω] {C H ε : ℝ} {n : ℕ}

def sampleCost (C ε H : ℝ) (n : ℕ) : ℝ :=
  sampleConst C * H^2 * (1+Real.log n)^2 / (ε^3 * n)

/-- The estimate on the original functions, prior to identifying the image
of each Bochner integral with a concrete Fourier extension. -/
theorem sample_functions (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hs : Smooth E C) (hc : 0 ≤ C) (hn : 0 < n) (hv : Continuous v)
    (hH : 0 < H) (hb : ∀ x, ‖v x‖ ≤ H) (hp : 0 < ε) (he : ε ≤ 1) (hU : 0 ≤ U)
    (h : ∀ g : Ω → ℂ, MemLp g 2 μ →
      ‖∫ x, g x • v x ∂μ‖ ^ 2 ≤ U * (lpNorm g 2 μ)^2) :
    (iid n μ).real {x : Fin n → Ω | ¬ ∀ g : Ω → ℂ, MemLp g 2 (empirical x) →
      ‖∫ t, g t • v t ∂empirical x‖ ^ 2 ≤
        ((1+ε) * U + sampleCost C ε H n) * (lpNorm g 2 (empirical x))^2} ≤ 1/12 := by
  refine (measureReal_mono ?_).trans (operator_failure μ hs hc hn hv hH hb hp he)
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  apply lt_of_not_ge
  intro hnorm
  apply hx
  apply function_bound (sample_mem hn x hv hb)
  exact hnorm.trans (add_le_add (mul_le_mul_of_nonneg_left
    (bound_of_functions (dictionary_mem μ hv hb) hU h) (by positivity)) le_rfl)

#print axioms sample_functions
end Lorentz.Net
