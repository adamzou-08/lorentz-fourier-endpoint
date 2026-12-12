import PairLevels
import PairBudget

/-! A single threshold, with cost absorbed both over centres and
over an arbitrary prescribed number of levels. -/
namespace Lorentz.Pair
noncomputable section
open Real Finset
variable {n K : ℕ} {C τ u : ℝ}

def HitBudget (C : ℝ) (n : ℕ) (τ u : ℝ) : ℝ :=
  2/τ * ((2*C+64)*(1+log (n:ℝ)) / (τ*u)^2)

def splitConst (C : ℝ) : ℝ := (1+24*(2*C+64))*64^3

theorem splitConst_pos (hC : 0 ≤ C) : 0 < splitConst C := by
  unfold splitConst
  positivity

def Net (Z : Set (Vector n)) (C : ℝ) : Prop :=
  ∀ radius ∈ Set.Ioc (0:ℝ) 1, ∃ T : Finset (Vector n),
    (T.card:ℝ) ≤ exp (C * (1+log (2*n)) / radius^2) ∧
    ∀ z ∈ Z, ∃ w ∈ T, ∀ i, ‖z i - w i‖ ≤ radius

theorem absorb (hn : 0 < n) (hC : 0 ≤ C) (hp : 0 < τ) (ht : τ ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) (hk : 0 < K)
    (hk' : (K:ℝ) ≤ 4*(1+log n)/τ) :
    C * (1+log (2*n)) / (τ*u)^2 - τ/2 * HitBudget C n τ u ≤
      -log (16*(K:ℝ)) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have hx : C*(1+log (2*n)) ≤ 2*C*(1+log n) := by
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hn0.ne']
    have hl2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [mul_le_mul_of_nonneg_left hl2 hC, mul_nonneg hC hl]
  have hs : (τ*u)^2 ≤ τ := by
    have ha := mul_le_of_le_one_right hp.le hu1
    exact (pow_le_pow_left₀ (mul_pos hp hu).le ha 2).trans (by nlinarith)
  have hy : log (16*(K:ℝ)) * (τ*u)^2 ≤ 64*(1+log n) := by
    have ha := log_le_sub_one_of_pos (show 0 < 16*(K:ℝ) by positivity)
    have hm : log (16*(K:ℝ)) ≤ 16*K := by linarith
    calc
      _ ≤ 16*K*τ := mul_le_mul hm hs (sq_nonneg _) (by positivity)
      _ ≤ _ := by linarith only [(le_div_iff₀ hp).mp hk']
  have hident : τ/2 * HitBudget C n τ u =
      (2*C+64)*(1+log n)/(τ*u)^2 := by
    unfold HitBudget
    rw [← mul_assoc, show τ/2 * (2/τ) = 1 by field_simp, one_mul]
  rw [hident, ← sub_div, div_le_iff₀ (by positivity : 0 < (τ*u)^2)]
  linarith only [hx,hy]

theorem single_level (hn : 0 < n) (hC : 0 ≤ C) (hp : 0 < τ) (ht : τ ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) (hk : 0 < K)
    (hk' : (K:ℝ) ≤ 4*(1+log n)/τ) (Z : Set (Vector n)) (hnet : Net Z C) :
    Usually n (1/(16*K)) (fun ω => ∀ z ∈ Z,
      pick ω (fun i => mark u (z i)) ≤ (1+τ)/2 *
        pool (fun i => mark ((1-2*τ)*u) (z i)) + HitBudget C n τ u) := by
  obtain ⟨T,hcard,hcov⟩ := hnet (τ*u)
    ⟨mul_pos hp hu, (mul_le_of_le_one_right hp.le hu1).trans ht⟩
  let B := HitBudget C n τ u
  let f : Vector n → Slot n → ℝ := fun w i => mark ((1-τ)*u) (w i)
  have hf (w : Vector n) (i : Slot n) : f w i = 0 ∨ f w i = 1 := by
    unfold f mark
    split <;> simp
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have hB : 0 ≤ B := by unfold B HitBudget; positivity
  have hsingle (w : Vector n) (_ : w ∈ T) :
      Usually n (exp (-(τ/2*B))) (fun ω => pick ω (f w) ≤ (1+τ)/2 * pool (f w) + B) :=
    chernoff (f w) (hf w) hp ht hB
  have hsize : (T.card:ℝ)*exp (-(τ/2*B)) ≤ 1/(16*K) := by
    refine (mul_le_mul_of_nonneg_right hcard (exp_pos _).le).trans ?_
    rw [← exp_add, ← sub_eq_add_neg]
    apply (exp_le_exp.mpr (absorb hn hC hp ht hu hu1 hk hk')).trans
    rw [exp_neg, exp_log (by positivity), one_div]
  apply (Usually.union T hsingle).weaken hsize
  intro ω hω z hz
  obtain ⟨w,hw,hd⟩ := hcov z hz
  have hcoord (i : Slot n) : |‖z i‖ - ‖w i‖| ≤ τ*u :=
    (abs_norm_sub_norm_le _ _).trans (hd i)
  have ha (i : Slot n) : mark u (z i) ≤ f w i := by
    unfold f mark
    split_ifs <;> norm_num; linarith [(abs_le.mp (hcoord i)).2]
  have hb (i : Slot n) : f w i ≤ mark ((1-2*τ)*u) (z i) := by
    unfold f mark
    split_ifs <;> norm_num; linarith [(abs_le.mp (hcoord i)).1]
  refine le_trans (b := pick ω (f w)) (sum_le_sum (fun i _ => ha (i,ω i)))
    ((hω w hw).trans (add_le_add ?_ le_rfl))
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum (fun i _ => sum_le_sum (fun b _ => hb (i,b)))) (by positivity)

end
end Lorentz.Pair
