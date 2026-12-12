import SmoothUniform
import PolyTranslate

/-! Local-to-global convolution for the linear scale weight.
The cut, multiplier and Fourier expansion are independent of the weight. -/
noncomputable section
open MeasureTheory Filter Lorentz.Norm Lorentz.Rearr
open scoped ENNReal
namespace Lorentz.Smooth

variable {d : ℕ} {ρ ν σ : ProbabilityMeasure (Space d)} {p U h L : ℝ}
  {b A : ℕ} {C : ℝ} {S : Set (Space d)}

/-- The energy respects a.e. equality even though the decompositions in
its definition were specified by pointwise equality. -/
theorem energy_ae_leP {μ : Measure (Space d)} (hp : 2 < p)
    {f g : Space d → ℂ} (hf : MemLp f 2 μ) (h : f =ᵐ[μ] g) :
    XenergyP μ p f ≤ XenergyP μ p g := by
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff (ENNReal.ofReal (2*p)) k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff linWeight p k := sq_nonneg _
  have he := Xsq_weighted (two_le_r hp) hu hv hw (lin_weight_summable hp)
    (s := ({()} : Finset Unit)) (b := fun _ => 1) (g := fun _ => g)
    (fun _ _ => zero_le_one) hf (fun _ _ => MemLp.ae_eq h hf)
    (by filter_upwards [h] with x hx; simp [hx])
  simpa [XenergyP] using he

theorem local_modeP (hh : 0 < h) (hL : 1 ≤ L) (hp : 2 < p)
    (hl : LocalEstimateP (ρ : Measure (Space d)) (cube (L/(2*h))) p U) (hS : MeasurableSet S)
    (hb : Bornology.IsBounded S) (y : Fin d → ℝ)
    {g : Space d → ℂ} (hg : MemLp g 2 (ρ : Measure (Space d))) :
    XenergyP (volume.restrict S) p
      (cut (scaled h S) (Real.sqrt L) y (extension ρ g ∘ whereSeen S))
    ≤ U * (lpNorm g 2 (ρ : Measure (Space d)))^2 := by
  have hm : MemLp (extension ρ g ∘ whereSeen S) 2 (volume.restrict S) :=
    MemLp.ae_eq ((seen_eq hS).mono fun x hx => by simp [hx]) (extension_local_mem hg hb)
  refine (energy_ae_leP hp (cut_mem (scaled_measurable h hS) hm (Real.sqrt L) y) ?_).trans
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
theorem uniform_from_modesP
    (hh : 0 < h) (hL : 1 ≤ L) (hp : 2 < p) (hU : 0 ≤ U)
    (hb : d + 2 ≤ b) (hbA : 2 * A ≤ b)
    (hl : LocalEstimateP (ρ : Measure (Space d)) (cube (L/(2*h))) p U)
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
    UniformEstimateP (σ : Measure (Space d)) p ((1 + lossConst (Fin d) C b / L^A) * U) := by
  intro S hS hbd g hg
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  obtain ⟨c,hm,hen,hpair⟩ := hcoef g hg
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff (ENNReal.ofReal (2*p)) k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff linWeight p k := sq_nonneg _
  have hsc (f : Space d → ℂ) : f =ᵐ[volume.restrict S] f ∘ whereSeen S :=
    (seen_eq hS).mono fun x hx => by simp [hx]
  obtain ⟨V,hV⟩ := scaled_bounded h hbd
  have hg' := extension_local_mem hg hbd
  refine (energy_ae_leP hp hg' (hsc _)).trans ?_
  have hgo := Xsq_window (f := fun i => extension ρ (c i) ∘ whereSeen S)
    (ψ := fun i x => ψ i (h • whereSeen S x))
    (two_le_r hp) hu hv hw (lin_weight_summable hp)
    (by simpa using hb) hbA (Real.one_le_sqrt.mpr hL) hU
    (scaled_measurable h hS) hV (MemLp.ae_eq (hsc _) hg')
    (fun i => MemLp.ae_eq (hsc _) (extension_local_mem (hm i) hbd))
    (fun i y => local_modeP hh hL hp hl hS hbd y (hm i))
    (fun i => sq_nonneg _) (energy_integral hc hg hm hen)
    (fun i x => pow_le_pow_left₀ (norm_nonneg _) (norm_extension_le (hm i) (whereSeen S x)) 2)
    (fun x => hψ (h • whereSeen S x)) (fun i x => hdec i _)
    (fun x => expansion_integral hc hg hm hen (whereSeen S x) (hψ _) (hpair _))
  rw [Real.sq_sqrt (by linarith : 0 ≤ L)] at hgo
  exact hgo

end Lorentz.Smooth
