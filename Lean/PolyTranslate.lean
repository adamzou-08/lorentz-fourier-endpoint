import PolyEnergy
import Translate
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Lorentz.Norm
variable {Q S : Set (Space d)} {ν : Measure (Space d)} {p U : ℝ}

theorem Xenergy_slideP (hp : 2 < p) (hQ : MeasurableSet Q) (a : Space d) (S : Set (Space d))
    {f : Space d → ℂ} (hf : MemLp f 2 (volume.restrict Q)) :
    XenergyP (volume.restrict S) p (slide Q a f) ≤ XenergyP (volume.restrict Q) p f := by
  let q := ENNReal.ofReal (2*p)
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff q k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff linWeight p k := sq_nonneg _
  have hc : Summable (fun k => scaleCoeff linWeight p k * leftCoeff k) :=
    lin_weight_summable hp
  exact (Xsq_summable hu hv hw hc (slide_contract hQ a S hf).1).tsum_le_tsum
    (fun i => mul_le_mul_of_nonneg_left (Dsq_slide hQ a S hf (hu i) (hv i)) (hw i))
    (Xsq_summable hu hv hw hc hf)

theorem LocalEstimateP.cut (h : LocalEstimateP ν Q p U) (hp : 2 < p) (hQ : MeasurableSet Q)
    (hb : Bornology.IsBounded Q) [IsProbabilityMeasure ν] (a : Space d) (S : Set (Space d))
    (g : Space d → ℂ) (hg : MemLp g 2 ν) :
    XenergyP (volume.restrict S) p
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
  exact (Xenergy_slideP hp hQ a S
    (extension_local_mem (μ:=⟨ν,inferInstance⟩) hf hb)).trans (h f hf)
end Lorentz
