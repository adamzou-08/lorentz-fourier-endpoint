import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import PairTail

/-! Transfer a cardinality bound over flips into a bound for the product
probability. This uses the full measure-preserving property, not an
independence postulate on the bad events. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Finset
variable {Ω : Type*} {n : ℕ}

abbrev Sample (n : ℕ) (Ω : Type*) := Fin n → Ω
abbrev Double (n : ℕ) (Ω : Type*) := Sample n Ω × Sample n Ω

def exchange (b : Bool) (q : Ω × Ω) : Ω × Ω := if b then q.swap else q

def swap (ω : Flip n) (q : Double n Ω) : Double n Ω :=
  (fun i => (exchange (ω i) (q.1 i,q.2 i)).1, fun i => (exchange (ω i) (q.1 i,q.2 i)).2)

def slotGet (q : Double n Ω) (s : Slot n) : Ω := if s.2 then q.2 s.1 else q.1 s.1

def score (f : Ω → ℝ) (x : Sample n Ω) : ℝ := ∑ i, f (x i)

theorem score_pick (f : Ω → ℝ) (q : Double n Ω) (ω : Flip n) :
    score f (swap ω q).1 = pick ω (fun s => f (slotGet q s)) := by
  unfold score pick
  apply sum_congr rfl
  intro i _
  cases h : ω i <;> simp [swap, exchange, slotGet, h]

theorem score_pool (f : Ω → ℝ) (q : Double n Ω) (ω : Flip n) :
    score f (swap ω q).1 + score f (swap ω q).2 = pool (fun s => f (slotGet q s)) := by
  unfold score pool
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : ω i <;> simp [swap, exchange, slotGet, h, add_comm]

variable [MeasurableSpace Ω]

abbrev iid (n : ℕ) (μ : Measure Ω) := Measure.pi (fun _ : Fin n => μ)

theorem swap_preserves (μ : Measure Ω) [IsProbabilityMeasure μ] (ω : Flip n) :
    MeasurePreserving (swap (Ω := Ω) ω) ((iid n μ).prod (iid n μ)) ((iid n μ).prod (iid n μ)) := by
  have hp (i : Fin n) : MeasurePreserving (exchange (Ω := Ω) (ω i)) (μ.prod μ) (μ.prod μ) := by
    cases ω i
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_swap
  have hpi := measurePreserving_pi (fun _ : Fin n => μ.prod μ) (fun _ : Fin n => μ.prod μ)
    (f := fun i => exchange (ω i)) hp
  have he := measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin n) (fun _ => μ) (fun _ => μ)
  exact he.comp (hpi.comp (MeasurePreserving.symm _ he))

theorem orbit_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : Set (Double n Ω)} (hb : MeasurableSet B)
    (h : ∀ q, Usually n (1/16) (fun ω => swap ω q ∉ B)) :
    ((iid n μ).prod (iid n μ)).real B ≤ 1/16 := by
  classical
  let P := (iid n μ).prod (iid n μ)
  let S (ω : Flip n) := (swap ω) ⁻¹' B
  let H (ω : Flip n) : Double n Ω → ℝ := (S ω).indicator 1
  have hm (ω : Flip n) : MeasurableSet (S ω) :=
    (swap_preserves μ ω).measurable hb
  have hi (ω : Flip n) : Integrable (H ω) P := (integrable_const 1).indicator (hm ω)
  have he (ω : Flip n) : (∫ q, H ω q ∂P) = P.real B := by
    unfold H
    rw [integral_indicator_one (hm ω)]
    exact congrArg ENNReal.toReal ((swap_preserves μ ω).measure_preimage hb.nullMeasurableSet)
  have hbnd (q : Double n Ω) : (∑ ω, H ω q) ≤ 1/16 * (2:ℝ)^n := by
    obtain ⟨A,hA,ha⟩ := h q
    have hs : ∑ ω, H ω q ≤ ∑ ω ∈ A, (1:ℝ) := by
      rw [← sum_subset (subset_univ A) (f := fun ω => H ω q) (by
        intro ω _ hw
        exact Set.indicator_of_notMem (show q ∉ S ω from ha ω hw) _)]
      apply sum_le_sum
      intro ω _
      by_cases hq : q ∈ S ω <;> simp [H,hq]
    simpa using hs.trans (by simpa using hA : ∑ _ω ∈ A, (1:ℝ) ≤ 1/16 * (2:ℝ)^n)
  have hcomp := integral_mono (integrable_finsetSum univ (fun ω _ => hi ω))
    (integrable_const (1/16 * (2:ℝ)^n)) hbnd
  rw [integral_finsetSum univ (fun ω _ => hi ω)] at hcomp
  simp only [he, sum_const, card_univ, Flip, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, integral_const,
    probReal_univ, one_smul] at hcomp
  rw [mul_comm (1/16:ℝ)] at hcomp
  exact le_of_mul_le_mul_left hcomp (by positivity)

end
end Lorentz.Pair
