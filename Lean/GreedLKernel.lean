import GreedLAdapter
import LocalEnergy
import DimFourier

/-! The Fourier phase dictionary on a bounded physical domain, transported
from L² to any continuous linear realization of the prescribed energy. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory Lorentz.Pair Lorentz.Geom Lorentz.Rearr

variable {d n m : ℕ} {p ε U : ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

/-- Squared atomic bound on a domain of volume at most 2^(m+1). -/
def phaseCost (p : ℝ) (m : ℕ) : ℝ :=
  atomConstant expWeight p * scaleCoeff expWeight p m

theorem phaseCost_pos (hp : 2 < p) (m : ℕ) : 0 < phaseCost p m := by
  apply mul_pos (atomConstant_pos _ hp)
  exact pow_pos (mul_pos (expWeight_pos _) (by positivity)) _

def localCost (p ε : ℝ) (m n : ℕ) : ℝ :=
  sampleConst (2*p - 1) * phaseCost p m * (1+Real.log n)^2 / (ε^3 * n)

theorem localCost_nonneg (hp : 2 < p) (he : 0 < ε) (m n : ℕ) :
    0 ≤ localCost p ε m n := by
  have hs := sampleConst_pos (show 0 ≤ 2*p - 1 by linarith)
  have ha := phaseCost_pos hp m
  unfold localCost
  positivity

variable {ρ : Measure (Space d)} [IsFiniteMeasure ρ]

/-- The realization is only required on genuine L² equivalence classes. -/
def EnergyMap (ρ : Measure (Space d)) (p : ℝ) (L : Lp ℂ 2 ρ →L[ℂ] E) : Prop :=
  ∀ (f : Space d → ℂ) (hf : MemLp f 2 ρ), ‖L (hf.toLp f)‖ ^ 2 = Xenergy ρ p f

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem dictionary_phase_bound (hp : 2 < p) (hm : ρ.real Set.univ ≤ 2^(m+1))
    (L : Lp ℂ 2 ρ →L[ℂ] E) (hL : EnergyMap ρ p L) (ξ : Space d) :
    ‖L (phaseVector ρ ξ)‖ ≤ Real.sqrt (phaseCost p m) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (phaseCost_pos hp m).le, phaseVector, hL _ (phase_mem ρ ξ)]
  exact Xsq_atom_exp (phase_mem ρ ξ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_phase x ξ).le) hp hm

omit [IsScalarTower ℝ ℂ E] in
theorem extension_energy (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (L : Lp ℂ 2 ρ →L[ℂ] E) (hL : EnergyMap ρ p L) {g : Space d → ℂ}
    (hg : MemLp g 2 ν) :
    ‖∫ ξ, g ξ • L (phaseVector ρ ξ) ∂ν‖ ^ 2 = Xenergy ρ p (extension ν g) := by
  rw [synthesis_transport (phaseVector_mem ρ ν) L hg]
  have hae := extension_ae_integral ρ ν hg
  have he : MemLp (extension ν g) 2 ρ := (memLp_congr_ae hae).mp (Lp.memLp _)
  have eq : (∫ ξ, g ξ • phaseVector ρ ξ ∂ν) = he.toLp (extension ν g) :=
    Lp.ext (hae.trans he.coeFn_toLp.symm)
  rw [eq]
  exact hL _ he

/-- The probabilistic argument requires only the energy identity and (5) on
the transported L² space. Both are discharged in the Fourier specialization. -/
theorem local_failure_of_map (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {Q : Set (Space d)} [IsFiniteMeasure (volume.restrict Q)]
    (hp : 2 < p) (hn : 0 < n) (he : 0 < ε) (he1 : ε ≤ 1) (hU : 0 ≤ U)
    (hm : (volume.restrict Q).real Set.univ ≤ 2^(m+1)) (hl : LocalEstimate μ Q p U)
    (L : Lp ℂ 2 (volume.restrict Q) →L[ℂ] E) (hL : EnergyMap (volume.restrict Q) p L)
    (hs : Smooth E (2*p - 1)) :
    (iid n μ).real {x | ¬ LocalEstimate (empirical x) Q p
      ((1+ε)*U + localCost p ε m n)} ≤ 1/12 := by
  let v := fun ξ => L (phaseVector (volume.restrict Q) ξ)
  have hv : Continuous v := L.continuous.comp (continuous_phaseVector _)
  have hH := Real.sqrt_pos.mpr (phaseCost_pos hp m)
  have hb : ∀ ξ, ‖v ξ‖ ≤ Real.sqrt (phaseCost p m) := dictionary_phase_bound hp hm L hL
  have h : ∀ g : Space d → ℂ, MemLp g 2 μ →
      ‖∫ ξ, g ξ • v ξ ∂μ‖ ^ 2 ≤ U * (lpNorm g 2 μ)^2 := by
    intro g hg
    exact (extension_energy μ L hL hg).trans_le (hl g hg)
  have hprob := sample_functions μ hs (by linarith) hn hv hH hb he he1 hU h
  have hcost : sampleCost (2*p - 1) ε (Real.sqrt (phaseCost p m)) n = localCost p ε m n := by
    rw [sampleCost, Real.sq_sqrt (phaseCost_pos hp m).le, localCost]
  rw [hcost] at hprob
  refine (measureReal_mono ?_).trans hprob
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  intro hgood
  apply hx
  let _ := empirical_prob hn x
  intro g hg
  exact (extension_energy (empirical x) L hL hg).symm.trans_le (hgood g hg)

#print axioms extension_energy
#print axioms local_failure_of_map
end Lorentz.Net
