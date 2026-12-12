import LocalEnergy
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Lorentz.Norm
variable {Q S : Set (Space d)} {ν : Measure (Space d)} {p U : ℝ}

def slide (Q : Set (Space d)) (a : Space d) (f : Space d → ℂ) : Space d → ℂ :=
  Q.indicator f ∘ (fun x => x - a)

theorem slide_contract (hQ : MeasurableSet Q) (a : Space d)
    (S : Set (Space d)) {q : ℝ≥0∞} {f : Space d → ℂ} (hf : MemLp f q (volume.restrict Q)) :
    MemLp (slide Q a f) q (volume.restrict S) ∧
    lpNorm (slide Q a f) q (volume.restrict S) ≤ lpNorm f q (volume.restrict Q) := by
  have h := (memLp_indicator_iff_restrict hQ.nullMeasurableSet).mpr hf
  have hp := measurePreserving_sub_right volume a
  refine ⟨(h.comp_measurePreserving hp).mono_measure Measure.restrict_le_self, ?_⟩
  apply ENNReal.toReal_mono hf.eLpNorm_ne_top
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq ?_
  rw [slide, eLpNorm_comp_measurePreserving h.aestronglyMeasurable hp,
    eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet]

theorem Dsq_slide (hQ : MeasurableSet Q) (a : Space d) (S : Set (Space d))
    {f : Space d → ℂ} (hf : MemLp f 2 (volume.restrict Q)) {q : ℝ≥0∞}
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Dsq (volume.restrict S) q u v (slide Q a f) ≤ Dsq (volume.restrict Q) q u v f := by
  apply le_csInf (costs_nonempty hf)
  rintro _ ⟨x,y,hx,hy,rfl,rfl⟩
  obtain ⟨h₁,h₂⟩ := slide_contract hQ a S hx
  obtain ⟨h₃,h₄⟩ := slide_contract hQ a S hy
  have he : slide Q a (x+y) = slide Q a x + slide Q a y := by
    ext z
    by_cases hz : z - a ∈ Q <;> simp [slide,hz]
  exact (Dsq_le_cost hu hv h₁ h₃ he).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg h₂ 2) hu)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg h₄ 2) hv))

theorem Xenergy_slide (hp : 2 < p) (hQ : MeasurableSet Q) (a : Space d) (S : Set (Space d))
    {f : Space d → ℂ} (hf : MemLp f 2 (volume.restrict Q)) :
    Xenergy (volume.restrict S) p (slide Q a f) ≤ Xenergy (volume.restrict Q) p f := by
  let q := ENNReal.ofReal (2*p)
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff q k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff expWeight p k := sq_nonneg _
  have hc : Summable (fun k => scaleCoeff expWeight p k * leftCoeff k) :=
    exp_sqrt_weight_summable hp
  exact (Xsq_summable hu hv hw hc (slide_contract hQ a S hf).1).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (Dsq_slide hQ a S hf (hu i) (hv i)) (hw i))
    (Xsq_summable hu hv hw hc hf)

theorem phase_add (x y z : Space d) : phase (x+y) z = phase x z * phase y z := by
  simp only [phase, inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem LocalEstimate.cut (h : LocalEstimate ν Q p U) (hp : 2 < p) (hQ : MeasurableSet Q)
    (hb : Bornology.IsBounded Q) [IsProbabilityMeasure ν] (a : Space d) (S : Set (Space d))
    (g : Space d → ℂ) (hg : MemLp g 2 ν) :
    Xenergy (volume.restrict S) p
      (({x | x - a ∈ Q} : Set _).indicator (extension ν g)) ≤ U * (lpNorm g 2 ν)^2 := by
  let f := fun ξ => phase a ξ * g ξ
  have hfn (ξ : Space d) : ‖f ξ‖ = ‖g ξ‖ := by simp [f]
  have hf : MemLp f 2 ν := hg.mono
    ((continuous_phase a).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun ξ => (hfn ξ).le)
  have h0 : lpNorm f 2 ν = lpNorm g 2 ν := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm,
      eLpNorm_congr_norm_ae hf.aestronglyMeasurable hg.aestronglyMeasurable (.of_forall hfn)]
  have h1 (x : Space d) : extension ν f (x-a) = extension ν g x := by
    unfold extension f
    simp_rw [← mul_assoc, ← phase_add, sub_add_cancel]
  have h2 : ({x | x - a ∈ Q} : Set _).indicator (extension ν g) =
      slide Q a (extension ν f) := by
    ext x
    by_cases hx : x - a ∈ Q <;> simp [slide,hx,h1]
  rw [h2, ← h0]
  exact (Xenergy_slide hp hQ a S
    (extension_local_mem (μ:=⟨ν,inferInstance⟩) hf hb)).trans (h f hf)
end Lorentz
