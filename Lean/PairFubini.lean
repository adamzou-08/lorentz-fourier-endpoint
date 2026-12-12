import PairLaw
open MeasureTheory Finset
namespace Lorentz.Pair
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem slices (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} {B : Set (Ω × Ω)}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ∀ x ∈ A, 3/4 ≤ P.real (Prod.mk x ⁻¹' B))
    (hB : (P.prod P).real B ≤ 1/16) : P.real A ≤ 1/12 := by
  let f : Ω × Ω → ℝ := B.indicator 1
  have hi : Integrable f (P.prod P) := (integrable_const 1).indicator hb
  have hpoint (x : Ω) :
      A.indicator (fun _ => (3/4:ℝ)) x ≤ ∫ y, f (x,y) ∂P := by
    have hmeas : MeasurableSet (Prod.mk x ⁻¹' B) :=
      (measurable_const.prodMk measurable_id) hb
    have he : (fun y => f (x,y)) = (Prod.mk x ⁻¹' B).indicator (1 : Ω → ℝ) := by
      funext y
      by_cases hy : (x,y) ∈ B <;> simp [f,hy]
    rw [he, integral_indicator_one hmeas]
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact h x hx
    · rw [Set.indicator_of_notMem hx]
      exact ENNReal.toReal_nonneg
  have hle := integral_mono ((integrable_const (3/4:ℝ)).indicator ha)
    hi.integral_prod_left hpoint
  rw [← integral_prod f hi, integral_indicator_const _ ha, smul_eq_mul] at hle
  unfold f at hle
  rw [integral_indicator_one hb] at hle
  linarith

end
end Lorentz.Pair
