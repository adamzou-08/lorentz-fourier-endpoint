import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! The dual second-moment formula for an actual Bochner integral operator.
The dictionary can be arbitrary in L² and the measure need not be discrete. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory Filter
open scoped ComplexConjugate

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
variable {v : Ω → E}

theorem coeff_sq (g : Lp ℂ 2 μ) :
    (∫ x, ‖g x‖ ^ 2 ∂μ) = ‖g‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at h
  rw [← integral_complex_ofReal]
  simpa only [Complex.ofReal_pow] using h

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem synthesis_integrable (hv : MemLp v 2 μ) {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    Integrable (fun x => g x • v x) μ :=
  memLp_one_iff_integrable.mp (hg.smul hv)

theorem integral_norm_product {F : Type*} [NormedAddCommGroup F] {w : Ω → F}
    (hw : MemLp w 2 μ) (g : Lp ℂ 2 μ) :
    (∫ x, ‖g x‖ * ‖w x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) * ‖g‖ := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := fun x => ‖g x‖) (g := fun x => ‖w x‖) (μ := μ)
    (by simpa using (Lp.memLp g).norm) (by simpa using hw.norm)
  simp only [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two, ← Real.sqrt_eq_rpow,
    coeff_sq, Real.sqrt_sq (norm_nonneg _)] at h
  exact h.trans_eq (mul_comm _ _)

def synthesisLinear (hv : MemLp v 2 μ) : Lp ℂ 2 μ →ₗ[ℂ] E where
  toFun g := ∫ x, g x • v x ∂μ
  map_add' g h := by
    rw [← integral_add (synthesis_integrable hv (Lp.memLp g))
      (synthesis_integrable hv (Lp.memLp h))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add g h] with x hx
    simp only [hx, Pi.add_apply, add_smul]
  map_smul' c g := by
    rw [RingHom.id_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c g] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- The synthesis map g ↦ ∫ g(ξ) v(ξ) dμ(ξ), as a continuous linear map. -/
def synthesis (hv : MemLp v 2 μ) : Lp ℂ 2 μ →L[ℂ] E :=
  (synthesisLinear hv).mkContinuous (Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ)) (by
    intro g
    refine (norm_integral_le_integral_norm (fun x => g x • v x)).trans ?_
    simp only [norm_smul]
    exact integral_norm_product hv g)

omit [CompleteSpace E] in
theorem synthesis_apply (hv : MemLp v 2 μ) (g : Lp ℂ 2 μ) :
    synthesis hv g = ∫ x, g x • v x ∂μ := rfl

omit [CompleteSpace E] in
theorem synthesis_on_functions (hv : MemLp v 2 μ) {g : Ω → ℂ} (hg : MemLp g 2 μ) :
    synthesis hv (hg.toLp g) = ∫ x, g x • v x ∂μ := by
  rw [synthesis_apply]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

theorem synthesis_eval (hv : MemLp v 2 μ) (ℓ : E →L[ℂ] ℂ) (g : Lp ℂ 2 μ) :
    ℓ (synthesis hv g) = ∫ x, g x * ℓ (v x) ∂μ := by
  rw [synthesis_apply, ← ℓ.integral_comp_comm (synthesis_integrable hv (Lp.memLp g))]
  simp only [map_smul, smul_eq_mul]

/-- Every scalar dual second moment is bounded by the squared operator norm. -/
theorem moment_le_opNorm_sq (hv : MemLp v 2 μ) {ℓ : E →L[ℂ] ℂ} (hℓ : ‖ℓ‖ ≤ 1) :
    (∫ x, ‖ℓ (v x)‖ ^ 2 ∂μ) ≤ ‖synthesis hv‖ ^ 2 := by
  let g := fun x => star (ℓ (v x))
  have hg : MemLp g 2 μ := (hv.continuousLinearMap_comp ℓ).star
  let M := ∫ x, ‖ℓ (v x)‖ ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  have ha : ‖hg.toLp g‖ ^ 2 = M := by
    rw [← coeff_sq]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
    simp [g]
  have hb : ℓ (synthesis hv (hg.toLp g)) = (M:ℂ) := by
    rw [synthesis_on_functions hv hg,
      ← ℓ.integral_comp_comm (synthesis_integrable hv hg)]
    unfold M
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_smul, smul_eq_mul, g, Complex.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := (ℓ.le_opNorm (synthesis hv (hg.toLp g))).trans
    ((mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)).trans
      (by simpa only [one_mul] using (synthesis hv).le_opNorm (hg.toLp g)))
  rw [hb, Complex.norm_real, Real.norm_of_nonneg hM] at h
  have hsq := pow_le_pow_left₀ hM h 2
  rw [mul_pow, ha] at hsq
  rcases hM.eq_or_lt with hm|hm
  · change M ≤ _
    rw [← hm]
    positivity
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hm


/-- A simultaneous second-moment estimate controls the squared operator norm. -/
theorem opNorm_sq_le_of_moments (hv : MemLp v 2 μ) {M : ℝ}
    (hm : ∀ ℓ : E →L[ℂ] ℂ, ‖ℓ‖ ≤ 1 → (∫ x, ‖ℓ (v x)‖ ^ 2 ∂μ) ≤ M) :
    ‖synthesis hv‖ ^ 2 ≤ M := by
  have hM : 0 ≤ M := by simpa using hm 0 (by simp)
  have hn : ‖synthesis hv‖ ≤ Real.sqrt M := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro g
    obtain ⟨ℓ,hℓ,hvℓ⟩ := exists_dual_vector'' ℂ (synthesis hv g)
    calc
      ‖synthesis hv g‖ = ‖ℓ (synthesis hv g)‖ := by
        rw [hvℓ, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ ∫ x, ‖g x‖ * ‖ℓ (v x)‖ ∂μ := by
        rw [synthesis_eval]
        simpa only [norm_mul] using
          norm_integral_le_integral_norm (μ := μ) (fun x => g x * ℓ (v x))
      _ ≤ Real.sqrt (∫ x, ‖ℓ (v x)‖ ^ 2 ∂μ) * ‖g‖ :=
        integral_norm_product (hv.continuousLinearMap_comp ℓ) g
      _ ≤ Real.sqrt M * ‖g‖ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hm ℓ hℓ)) (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hM)

/-- The set of second moments over the complex dual unit ball. -/
def moments (μ : Measure Ω) (v : Ω → E) : Set ℝ :=
  {m | ∃ ℓ : E →L[ℂ] ℂ, ‖ℓ‖ ≤ 1 ∧ m = ∫ x, ‖ℓ (v x)‖ ^ 2 ∂μ}

theorem moments_isLUB (hv : MemLp v 2 μ) :
    IsLUB (moments μ v) (‖synthesis hv‖ ^ 2) := by
  constructor
  · rintro m ⟨ℓ,hℓ,rfl⟩
    exact moment_le_opNorm_sq hv hℓ
  · intro M hM
    exact opNorm_sq_le_of_moments hv (fun ℓ hℓ => hM ⟨ℓ,hℓ,rfl⟩)

/-- Formula (11) for an arbitrary L² dictionary before normalization. -/
theorem sSup_moments (hv : MemLp v 2 μ) :
    sSup (moments μ v) = ‖synthesis hv‖ ^ 2 :=
  (moments_isLUB hv).csSup_eq ⟨_,0,by simp,rfl⟩


omit [CompleteSpace E] in
theorem synthesis_scale (hv : MemLp v 2 μ) (c : ℂ) :
    synthesis (hv.const_smul c) = c • synthesis hv := by
  apply ContinuousLinearMap.ext
  intro g
  rw [smul_apply, synthesis_apply, synthesis_apply, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  exact smul_comm (g x) c (v x)

/-- Formula (11) with the normalization H kept outside the operator norm. -/
theorem normalized_duality (hv : MemLp v 2 μ) (H : ℝ) :
    sSup (moments μ (((H : ℂ)⁻¹) • v)) = ‖synthesis hv‖ ^ 2 / H ^ 2 := by
  rw [sSup_moments (hv.const_smul (H:ℂ)⁻¹), synthesis_scale, norm_smul,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs,
    div_eq_mul_inv, mul_comm]

#print axioms sSup_moments
#print axioms normalized_duality
end Lorentz.Net
