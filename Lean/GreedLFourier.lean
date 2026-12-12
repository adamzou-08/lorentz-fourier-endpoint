import GreedLKernel
import NormBanach

/-! Estimate (9) for the Fourier extension on a bounded physical domain.
The interpolation norm, dual tests, independent product measure, and
empirical law are all instantiated here. -/

noncomputable section
namespace Lorentz.Net
open MeasureTheory Lorentz.Pair Lorentz.Norm Lorentz.Rearr
open scoped ENNReal

variable {d n m : ℕ} {p ε U : ℝ} {Q : Set (Space d)}

/-- The scale coefficients in (3) with the exponential square-root weight. -/
def expSpec (hp : 2 < p) : Spec where
  r := ENNReal.ofReal (2*p)
  u := leftCoeff
  v := rightCoeff (ENNReal.ofReal (2*p))
  w := scaleCoeff expWeight p
  hr := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (2:ℝ) ≤ 2*p)
  hrt := ENNReal.ofReal_ne_top
  hu k := by unfold leftCoeff; positivity
  hv k := by unfold rightCoeff; positivity
  hw k := sq_nonneg _
  hs := exp_sqrt_weight_summable hp
  hu0 := by simp [leftCoeff]
  hv0 := by simp [rightCoeff]
  hw0 := by simp [scaleCoeff, expWeight]

theorem exp_energyMap (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (hp : 2 < p) :
    EnergyMap ρ p (fromL2 ρ (expSpec hp)) :=
  fun _ hf => equivX_toLp_sq (expSpec hp) hf

theorem exp_smooth (ρ : Measure (Space d)) [IsFiniteMeasure ρ] (hp : 2 < p) :
    Smooth (X ρ (expSpec hp)) (2*p - 1) := by
  have h := smoothX ρ (expSpec hp)
  have he : (expSpec hp).r.toReal = 2*p :=
    ENNReal.toReal_ofReal (by linarith)
  rw [he] at h
  exact h

/-- The Fourier estimate with an explicitly bounded exceptional probability. -/
theorem local_failure (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hp : 2 < p) (hn : 0 < n) (he : 0 < ε) (he1 : ε ≤ 1) (hU : 0 ≤ U)
    (hQ : Bornology.IsBounded Q) (hm : (volume.restrict Q).real Set.univ ≤ 2^(m+1))
    (hl : LocalEstimate μ Q p U) :
    (iid n μ).real {x | ¬ LocalEstimate (empirical x) Q p
      ((1+ε)*U + localCost p ε m n)} ≤ 1/12 := by
  let _ : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.mpr hQ.measure_lt_top.ne
  exact local_failure_of_map μ hp hn he he1 hU hm hl (fromL2 _ (expSpec hp))
    (exp_energyMap _ hp) (exp_smooth _ hp)

/-- Estimate (9) in the form required to intersect with other sampling events. -/
theorem exists_local_sample (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hp : 2 < p) (hn : 0 < n) (he : 0 < ε) (he1 : ε ≤ 1) (hU : 0 ≤ U)
    (hQ : Bornology.IsBounded Q) (hm : (volume.restrict Q).real Set.univ ≤ 2^(m+1))
    (hl : LocalEstimate μ Q p U) (P : (Fin n → Space d) → Prop)
    (hP : (iid n μ).real {x | ¬ P x} < 11/12) :
    ∃ x : Fin n → Space d, P x ∧ LocalEstimate (empirical x) Q p
      ((1+ε)*U + localCost p ε m n) := by
  let A := {x : Fin n → Space d | ¬P x}
  let B := {x : Fin n → Space d |
    ¬ LocalEstimate (empirical x) Q p ((1+ε)*U + localCost p ε m n)}
  have hb : (iid n μ).real B ≤ 1/12 := local_failure μ hp hn he he1 hU hQ hm hl
  have ha : (iid n μ).real A < 11/12 := hP
  by_contra h
  have hcover : Set.univ ⊆ A ∪ B := by
    intro x _
    by_cases hx : P x
    · exact Or.inr (fun hgood => h ⟨x,hx,hgood⟩)
    · exact Or.inl hx
  have h1 := (measureReal_mono (μ := iid n μ) hcover).trans (measureReal_union_le A B)
  rw [probReal_univ] at h1
  linarith only [ha,hb,h1]

#print axioms local_failure
#print axioms exists_local_sample
end Lorentz.Net
