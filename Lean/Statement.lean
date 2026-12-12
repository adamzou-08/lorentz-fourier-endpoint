import EndpointGeometry
import StrongLp

/-!
The statement below uses only Mathlib objects. In particular the frequency
integral, the metric on the support, the actual external covering number and
the distributional definition of the quantile are visible without unfolding
any development-specific definition. The finite-s bound is on the s-th power.
-/
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal InnerProductSpace MeasureTheory
noncomputable section
namespace Lorentz

theorem lorentz_extension {d : ℕ} {α : ℝ} (ha : 0 < α) (had : α < (d:ℝ)) :
    ∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      let m := (μ : Measure (EuclideanSpace ℝ (Fin d)))
      let F := m.support
      let p := 2 * (d:ℝ) / α
      let E := fun (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) =>
        ∫ ξ, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * g ξ ∂m
      let q := fun (g : EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) =>
        sInf {a : ℝ | 0 ≤ a ∧ volume {x | a < ‖E g x‖} ≤ ENNReal.ofReal t}
      IsCompact F ∧ m F = 1 ∧ dimH F = ENNReal.ofReal α ∧
      Tendsto (fun r : ℝ =>
        Real.log ((externalCoveringNumber r.toNNReal F).toNat : ℝ) /
        (-Real.log r)) (𝓝[>] 0) (𝓝 α) ∧
      (∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧
        ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 m →
        (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (((t^(1/p)*q g t)^s)/t)) ≤
          ENNReal.ofReal (C * (lpNorm g 2 m)^s)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 m → ∀ t : ℝ,
        0 < t → t^(1/p) * q g t ≤ C * lpNorm g 2 m) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ g : EuclideanSpace ℝ (Fin d) → ℂ, MemLp g 2 m →
        MemLp (E g) (ENNReal.ofReal p) volume ∧
        lpNorm (E g) (ENNReal.ofReal p) volume ≤ C * lpNorm g 2 m) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin d),
        ‖E (fun _ => 1) (-x)‖ ≤ C * (1 + ‖x‖)^(-(α/2))) ∧
      ¬ SigmaFinite ((μH[α]).restrict F) := by
  obtain ⟨σ,hc,hh,_,hb,⟨hs,hw⟩,_,_,_,⟨D,hD,hf⟩,_,hn⟩ := endpoint_geometry ha had
  have hσ : (σ : Measure (Space d)) (σ : Measure (Space d)).support = 1 :=
    (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp Measure.measure_compl_support
  have hp : 0 < index d α := zero_lt_two.trans (index_gt ha had)
  refine ⟨σ,hc,hσ,hh,hb,?_,hw,strong_of_finite hp (hs _ hp),⟨D,hD,?_⟩,hn⟩
  · intro s hsp
    obtain ⟨C,hC,hg⟩ := hs s hsp
    refine ⟨C,hC,fun g h => ?_⟩
    have hi := hg g h
    rw [Rearr.lorentzMass_eq] at hi
    exact hi
  · intro x
    change ‖extension (σ : Measure (Space d)) (fun _ => 1) (-x)‖ ≤ _
    simpa only [extension, mul_one, Pair.freq] using hf x

#print axioms lorentz_extension
end Lorentz
