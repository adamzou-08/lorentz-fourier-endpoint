import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset Real

/-! The exact product of the fair two-way choices, including the count
tail for an arbitrary fixed subset of the pooled list. -/
namespace Lorentz.Pair
noncomputable section

variable {n : ℕ}

abbrev Slot (n : ℕ) := Fin n × Bool
abbrev Flip (n : ℕ) := Fin n → Bool
abbrev Vector (n : ℕ) := Slot n → ℂ

def pick (ω : Flip n) (f : Slot n → ℝ) : ℝ := ∑ i, f (i,ω i)
def pool (f : Slot n → ℝ) : ℝ := ∑ i : Fin n, ∑ b : Bool, f (i,b)

def Usually (n : ℕ) (δ : ℝ) (P : Flip n → Prop) : Prop :=
  ∃ B : Finset (Flip n), (B.card : ℝ) ≤ δ * (2:ℝ)^n ∧ ∀ ω, ω ∉ B → P ω

theorem Usually.weaken {P Q : Flip n → Prop} {δ ε : ℝ}
    (h : Usually n δ P) (hle : δ ≤ ε) (himp : ∀ ω, P ω → Q ω) :
    Usually n ε Q := by
  obtain ⟨B,hb,hp⟩ := h
  exact ⟨B, hb.trans (mul_le_mul_of_nonneg_right hle (by positivity)),
    fun ω hω => himp ω (hp ω hω)⟩

theorem Usually.union {ι : Type*} (T : Finset ι) {P : ι → Flip n → Prop}
    {δ : ℝ} (h : ∀ i ∈ T, Usually n δ (P i)) :
    Usually n (T.card * δ) (fun ω => ∀ i ∈ T, P i ω) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨∅,by simp,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨B,hB,hb⟩ := h i (mem_insert_self i T)
    obtain ⟨A,hA,ha⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨B ∪ A, ?_, ?_⟩
    · rw [card_insert_of_notMem hi]
      push_cast
      have hc : ((B ∪ A).card:ℝ) ≤ B.card + (A.card:ℝ) := by
        exact_mod_cast card_union_le B A
      linarith only [hc, hA, hB]
    · intro ω hω j hj
      rcases mem_insert.mp hj with rfl | ht
      · exact hb ω (fun hw => hω (mem_union.mpr (Or.inl hw)))
      · exact ha ω (fun hw => hω (mem_union.mpr (Or.inr hw))) j ht

theorem log_lower {τ : ℝ} (hp : 0 < τ) :
    τ ≤ (1+τ)*log (1+τ) := by
  have h := log_le_sub_one_of_pos (show 0 < (1+τ)⁻¹ by positivity)
  rw [log_inv] at h
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+τ by positivity)
  rw [mul_sub, mul_inv_cancel₀ (by positivity : 1+τ ≠ 0)] at hh
  linarith

theorem log_half {τ : ℝ} (hp : 0 < τ) (ht : τ ≤ 1) :
    τ/2 ≤ log (1+τ) := by
  have hl := log_pos (show 1 < 1+τ by linarith)
  nlinarith [log_lower hp]

def mark (u : ℝ) (z : ℂ) : ℝ := if u < ‖z‖ then 1 else 0

/-- Product moment generating function, summed over all 2^n equally likely flips. -/
theorem mgf (f : Slot n → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    {τ : ℝ} (hp : 0 < τ) :
    (∑ ω : Flip n, exp (log (1+τ) * pick ω f)) ≤
    (2:ℝ)^n * exp ((τ/2) * pool f) := by
  have ht : 0 < 1+τ := by positivity
  have he (x : Slot n) : exp (log (1+τ)*f x) = 1+τ*f x := by
    rcases hf x with hh | hh <;> simp [hh, exp_log ht]
  have hs (i : Fin n) :
      (∑ b : Bool, exp (log (1+τ) * f (i,b))) ≤ 2 * exp ((τ/2) * ∑ b : Bool, f (i,b)) := by
    simp only [Fintype.sum_bool, he]
    linarith [add_one_le_exp ((τ/2)*(f (i,true) + f (i,false)))]
  simp only [pick, mul_sum, exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i b => exp (log (1+τ) * f (i,b)))]
  have hh := prod_le_prod₀ (s := (univ : Finset (Fin n)))
    (f := fun i => ∑ b : Bool, exp (log (1+τ) * f (i,b)))
    (g := fun i => 2 * exp ((τ/2) * ∑ b : Bool, f (i,b)))
    (fun _ _ => sum_nonneg (fun _ _ => (exp_pos _).le)) (fun i _ => hs i)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_sum, ← mul_sum] at hh
  exact hh

/-- Inequality (13) for any fixed zero-one population. -/
theorem chernoff (f : Slot n → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    {τ B : ℝ} (hp : 0 < τ) (ht : τ ≤ 1) (hB : 0 ≤ B) :
    Usually n (exp (-(τ/2*B))) (fun ω => pick ω f ≤ (1+τ)/2 * pool f + B) := by
  classical
  let T := (1+τ)/2 * pool f + B
  let bad := univ.filter fun ω : Flip n => T < pick ω f
  refine ⟨bad, ?_, fun ω hω => le_of_not_gt fun h => hω (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  have h0 (i : Slot n) : 0 ≤ f i := by rcases hf i with h | h <;> simp [h]
  have hpool : 0 ≤ pool f :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => h0 _))
  let a := log (1+τ)
  have ha : 0 ≤ a := log_nonneg (by linarith)
  have hx : (bad.card:ℝ) * exp (a*T) ≤ (2:ℝ)^n * exp ((τ/2)*pool f) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (b := ∑ ω ∈ bad, exp (a * pick ω f)) ?_ ?_
    · exact sum_le_sum (fun i hi => exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.le ha))
    · exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)).trans
        (mgf f hf hp)
  have harg : τ/2 * pool f ≤ -(τ/2*B) + a*T := by
    dsimp [a,T]
    linarith only [mul_le_mul_of_nonneg_right (log_lower hp) hpool,
      mul_le_mul_of_nonneg_right (log_half hp ht) hB]
  apply le_of_mul_le_mul_right _ (exp_pos (a*T))
  refine hx.trans ?_
  rw [mul_comm (exp _), mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr harg) (by positivity)

#print axioms chernoff
end
end Lorentz.Pair
