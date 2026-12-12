import SmoothConvolution
import SmoothX
import Translate
import Cube

/-!
Local-to-global convolution estimate for the actual Euclidean extension
operator of the project.  We use the translated-cube estimate and work
on an arbitrary bounded measurable output set.
-/
noncomputable section
open MeasureTheory Filter Lorentz.Norm Lorentz.Rearr
open scoped ENNReal
namespace Lorentz.Smooth

variable {d : ℕ} {ρ ν σ : ProbabilityMeasure (Space d)} {p U h L : ℝ}
  {b A : ℕ} {C : ℝ} {S : Set (Space d)}

abbrev Mode (d : ℕ) := Fin d → ℤ

theorem two_le_r (hp : 2 < p) : (2:ℝ≥0∞) ≤ ENNReal.ofReal (2*p) := by
  simpa using ENNReal.ofReal_le_ofReal (show (2:ℝ) ≤ 2*p by linarith)

/-- The energy respects a.e. equality even though the decompositions in
its definition were specified by pointwise equality. -/
theorem energy_ae_le {μ : Measure (Space d)} (hp : 2 < p)
    {f g : Space d → ℂ} (hf : MemLp f 2 μ) (h : f =ᵐ[μ] g) :
    Xenergy μ p f ≤ Xenergy μ p g := by
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff (ENNReal.ofReal (2*p)) k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff expWeight p k := sq_nonneg _
  have he := Xsq_weighted (two_le_r hp) hu hv hw (exp_sqrt_weight_summable hp)
    (s := ({()} : Finset Unit)) (b := fun _ => 1) (g := fun _ => g)
    (fun _ _ => zero_le_one) hf (fun _ _ => MemLp.ae_eq h hf)
    (by filter_upwards [h] with x hx; simp [hx])
  simpa [Xenergy] using he

/-- Clamp the evaluation point outside the observation set, where the
restricted output norm does not see it. -/
def whereSeen (S : Set (Space d)) := S.indicator id

theorem seen_eq (hS : MeasurableSet S) :
    ∀ᵐ x ∂(volume.restrict S), whereSeen S x = x := by
  filter_upwards [ae_restrict_mem hS] with x hx
  simp [whereSeen, hx]

def scaled (h : ℝ) (S : Set (Space d)) (x : Space d) : Fin d → ℝ :=
  (h • whereSeen S x).ofLp

theorem scaled_measurable (h : ℝ) (hS : MeasurableSet S) :
    Measurable (scaled h S) := by
  have hm : Measurable (whereSeen S) := measurable_id.indicator hS
  exact (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.comp
    ((measurable_const (a := h)).smul hm)

theorem scaled_bounded (h : ℝ) (hb : Bornology.IsBounded S) :
    ∃ V, ∀ x, ‖scaled h S x‖ ≤ V := by
  obtain ⟨V,hV⟩ := hb.exists_norm_le
  refine ⟨‖h‖ * max V 0, fun x => ?_⟩
  have hm : ‖whereSeen S x‖ ≤ max V 0 := by
    by_cases hx : x ∈ S
    · simpa [whereSeen,hx] using (hV x hx).trans (le_max_left V 0)
    · simp [whereSeen,hx]
  have hg : ‖h • whereSeen S x‖ ≤ ‖h‖ * max V 0 := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg _)
  exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖h‖ * max V 0)).mpr
    (fun j => (PiLp.norm_apply_le (h • whereSeen S x) j).trans hg)

def moveCenter (h : ℝ) (y : Fin d → ℝ) : Space d := WithLp.toLp 2 (h⁻¹ • y)

theorem membership (hh : 0 < h) (hL : 1 ≤ L) (x : Space d) (y : Fin d → ℝ) :
    ‖(h • x).ofLp - y‖ ≤ (Real.sqrt L)^2/2 ↔
      x - moveCenter h y ∈ cube (L/(2*h)) := by
  have he : (h • x).ofLp - y = h • (x - moveCenter h y).ofLp := by
    rw [WithLp.ofLp_sub, smul_sub, moveCenter, WithLp.ofLp_toLp, smul_inv_smul₀ hh.ne',
      WithLp.ofLp_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hh, Real.sq_sqrt (by linarith)]
  change h * ‖(x - moveCenter h y).ofLp‖ ≤ L/2 ↔ ‖(x - moveCenter h y).ofLp‖ ≤ L/(2*h)
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> intro h1 <;> linarith

theorem local_mode (hh : 0 < h) (hL : 1 ≤ L) (hp : 2 < p)
    (hl : LocalEstimate (ρ : Measure (Space d)) (cube (L/(2*h))) p U) (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (y : Fin d → ℝ)
    {g : Space d → ℂ} (hg : MemLp g 2 (ρ : Measure (Space d))) :
    Xenergy (volume.restrict S) p
      (cut (scaled h S) (Real.sqrt L) y (extension ρ g ∘ whereSeen S))
    ≤ U * (lpNorm g 2 (ρ : Measure (Space d)))^2 := by
  have hm : MemLp (extension ρ g ∘ whereSeen S) 2 (volume.restrict S) :=
    MemLp.ae_eq ((seen_eq hS).mono fun x hx => by simp [hx]) (extension_local_mem hg hb)
  refine (energy_ae_le hp (cut_mem (scaled_measurable h hS) hm (Real.sqrt L) y) ?_).trans
    (hl.cut hp measurableSet_cube bounded_cube (moveCenter h y) S g hg)
  filter_upwards [seen_eq hS] with x hx
  have he : ‖scaled h S x - y‖ ≤ (Real.sqrt L)^2/2 ↔ x - moveCenter h y ∈ cube (L/(2*h)) := by
    rw [scaled,hx]
    exact membership hh hL x y
  by_cases hx' : x - moveCenter h y ∈ cube (L/(2*h))
  · simp [cut, he.mpr hx', hx', hx]
  · simp [cut, mt he.mp hx', hx']

/-- The three Fourier input identities: the Parseval energy on each fibre,
the pairing with the modulated smoothing factor, and the Parseval mass of
the modulated smoothing factor. No estimates for the smoothed extension
are included among these hypotheses. -/
theorem uniform_from_modes
    (hh : 0 < h) (hL : 1 ≤ L) (hp : 2 < p) (hU : 0 ≤ U)
    (hb : d + 2 ≤ b) (hbA : 2 * A ≤ b)
    (hl : LocalEstimate (ρ : Measure (Space d)) (cube (L/(2*h))) p U)
    (hc : IsSmoothing ρ ν σ h)
    (ψ : Mode d → Space d → ℂ)
    (hψ : ∀ x, HasSum (fun i => ‖ψ i x‖^2) 1)
    (hdec : ∀ i x, ‖ψ i x‖ * (1 + radius x.ofLp i)^b ≤ C)
    (hcoef : ∀ g : Space d → ℂ, MemLp g 2 (σ : Measure (Space d)) →
      ∃ c : Mode d → Space d → ℂ, (∀ i, MemLp (c i) 2 (ρ : Measure (Space d))) ∧
       (∀ᵐ ξ ∂(ρ : Measure (Space d)), HasSum (fun i => ‖c i ξ‖^2)
        (∫ z, ‖g (ξ + h • z)‖^2 ∂(ν : Measure (Space d)))) ∧
       (∀ x, ∀ᵐ ξ ∂(ρ : Measure (Space d)), HasSum (fun i => ψ i (h • x) * c i ξ)
        (∫ z, phase (h • x) z * g (ξ + h • z) ∂(ν : Measure (Space d))))) :
    UniformEstimate (σ : Measure (Space d)) p ((1 + lossConst (Fin d) C b / L^A) * U) := by
  intro S hS hbd g hg
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  obtain ⟨c,hm,hen,hpair⟩ := hcoef g hg
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff (ENNReal.ofReal (2*p)) k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff expWeight p k := sq_nonneg _
  have hsc (f : Space d → ℂ) : f =ᵐ[volume.restrict S] f ∘ whereSeen S :=
    (seen_eq hS).mono fun x hx => by simp [hx]
  obtain ⟨V,hV⟩ := scaled_bounded h hbd
  have hg' := extension_local_mem hg hbd
  refine (energy_ae_le hp hg' (hsc _)).trans ?_
  have hgo := Xsq_window (f := fun i => extension ρ (c i) ∘ whereSeen S)
    (ψ := fun i x => ψ i (h • whereSeen S x))
    (two_le_r hp) hu hv hw (exp_sqrt_weight_summable hp)
    (by simpa using hb) hbA (Real.one_le_sqrt.mpr hL) hU
    (scaled_measurable h hS) hV (MemLp.ae_eq (hsc _) hg')
    (fun i => MemLp.ae_eq (hsc _) (extension_local_mem (hm i) hbd))
    (fun i y => local_mode hh hL hp hl hS hbd y (hm i))
    (fun i => sq_nonneg _) (energy_integral hc hg hm hen)
    (fun i x => pow_le_pow_left₀ (norm_nonneg _) (norm_extension_le (hm i) (whereSeen S x)) 2)
    (fun x => hψ (h • whereSeen S x)) (fun i x => hdec i _)
    (fun x => expansion_integral hc hg hm hen (whereSeen S x) (hψ _) (hpair _))
  rw [Real.sq_sqrt (by linarith : 0 ≤ L)] at hgo
  exact hgo

end Lorentz.Smooth
