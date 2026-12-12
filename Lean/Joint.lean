import Construction
import PairStage
import RearrBall
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
noncomputable section
namespace Lorentz
open Geom Metric Rearr
variable {d A : ℕ} {α C p : ℝ} {ν : ProbabilityMeasure (Space d)}

def Recorded (α : ℝ) (j : ℕ) (σ v w : ProbabilityMeasure (Space d)) : Prop :=
  ∃ x : Fin (stageN d α j) → Space d,
    Pair.FourierGood (v : Measure (Space d)) (Pair.stageFreq j) (Pair.stageC d α 2 * Pair.stageA d α j) x ∧
    ∃ ρ : ProbabilityMeasure (Space d), (ρ : Measure (Space d)) = Net.empirical x ∧
      Smooth.IsSmoothing ρ σ w (radius (j+1))

theorem first_joint (hp : 2 < p) (hc : 0 ≤ C)
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : Smoother ν p A C) :
    ∃ v : State d p, (v.law : Measure (Space d)).support ⊆ closedBall 0 1 ∧
      Smooth.IsSmoothing ⟨Measure.dirac 0,inferInstance⟩ ν v.law 1 := by
  let ρ : ProbabilityMeasure (Space d) := ⟨Measure.dirac 0, inferInstance⟩
  have hρ : (ρ : Measure (Space d)).support.Finite := by
    apply (Set.finite_singleton (0 : Space d)).subset
    apply Measure.support_subset_of_isClosed isClosed_singleton
    change {0} ∈ ae (Measure.dirac (0 : Space d))
    rw [ae_dirac_eq]
    exact mem_singleton _
  obtain ⟨U,hU,h⟩ := Net.exists_dirac_local d hp (16/1/2)
  obtain ⟨σ,hσ,he⟩ := hs ρ 1 16 U hρ zero_lt_one le_rfl hU h
  exact ⟨⟨σ,_,by positivity,he⟩,smoothed_dirac_support hν (ρ:=ρ) rfl hσ,hσ⟩

theorem step_joint (ha : 0 < α) (had : α < d) (hc : 0 ≤ C)
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : Smoother ν (index d α) A C) (j : ℕ) (v : State d (index d α))
    (hv : (v.law : Measure (Space d)).support ⊆ closedBall 0 (2 - radius j)) :
    ∃ w : State d (index d α), Near α j v.law w.law ∧ w.cost = nextCost d α A C j v.cost ∧
      (w.law : Measure (Space d)).support ⊆ closedBall 0 (2 - radius (j+1)) ∧
      Recorded α j ν v.law w.law := by
  have hp := index_gt ha had
  have hb : ∀ ξ ∈ (v.law : Measure (Space d)).support, ‖ξ‖ ≤ 2 := by
    intro ξ hξ
    have hf := mem_closedBall.mp (hv hξ)
    rw [dist_zero_right] at hf
    exact hf.trans (sub_le_self _ (radius_pos _).le)
  obtain ⟨x,hx,hQ⟩ := Pair.joint_sample v.law ha had j v.pos v.control hb zero_lt_two
  let ρ : ProbabilityMeasure (Space d) := ⟨Net.empirical x, Net.empirical_prob (Net.stage_sample_pos ha d j) x⟩
  let s := Finset.univ.image x
  have hρ : (ρ : Measure (Space d)).support.Finite := by
    apply s.finite_toSet.subset
    exact Measure.support_subset_of_isClosed s.isClosed (empirical_ae_centers x)
  have hL : 16 ≤ stageL α j := le_add_of_nonneg_right
    (Real.rpow_nonneg (stageJ_pos _).le _)
  have he := stageEps_pos α j
  have hU := v.pos
  have hV := Net.localCost_nonneg hp he (stageM d α j) (stageN d α j)
  have hr : stageL α j / radius (j+1) = stageR α j := by
    simp only [stageR,radius,one_div,inv_pow,div_inv_eq_mul]
  rw [← hr] at hQ
  obtain ⟨σ,hσ,hg⟩ := hs ρ (radius (j+1)) (stageL α j) _ hρ (radius_pos _) hL
    (add_nonneg (mul_nonneg (by positivity) hU) hV) hQ
  have hP : 0 ≤ nextCost d α A C j v.cost := by
    unfold nextCost
    have := stageL_pos α j
    positivity
  have hnest := smoothed_empirical_support x hν (radius_pos (j+1)) (ρ:=ρ) rfl hσ
  refine ⟨⟨σ,_,hP,hg⟩,?_,rfl,?_,⟨x,hx,ρ,rfl,hσ⟩⟩
  · refine ⟨s,?_,?_,hnest⟩
    · exact Finset.card_image_le.trans (by simp)
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact hx.1 i
  · intro z hz
    obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp (hnest hz)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    refine mem_closedBall.mpr ((dist_triangle z (x i) 0).trans ?_)
    have h1 := mem_closedBall.mp (hv (hx.1 i))
    have h2 := mem_closedBall.mp hzy
    have h3 : radius (j+1) = radius j / 2 := by unfold radius; rw [pow_succ]; ring
    linarith [radius_pos j]

theorem joint_process (ha : 0 < α) (had : α < d) (hc : 0 ≤ C)
    (hA : 2 / stageDelta α ≤ (A : ℝ))
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : Smoother ν (index d α) A C) :
    ∃ τ : ℕ → ProbabilityMeasure (Space d),
      (τ 0 : Measure (Space d)).support ⊆ closedBall 0 1 ∧
      (∀ j, Near α j (τ j) (τ (j+1))) ∧
      Smooth.IsSmoothing ⟨Measure.dirac 0,inferInstance⟩ ν (τ 0) 1 ∧
      (∀ j, Recorded α j ν (τ j) (τ (j+1))) ∧
      ∃ M : ℝ, 0 < M ∧ (∀ j, UniformEstimate (τ j : Measure (Space d)) (index d α) M) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ j, Tested (τ j) expWeight (index d α) K := by
  have hp := index_gt ha had
  obtain ⟨v,hv,h0⟩ := first_joint hp hc hν hs
  let S (j : ℕ) := {w : State d (index d α) //
    (w.law : Measure (Space d)).support ⊆ closedBall 0 (2 - radius j)}
  have hstep (j : ℕ) (w : S j) : ∃ z : S (j+1),
      Near α j w.val.law z.val.law ∧ z.val.cost = nextCost d α A C j w.val.cost ∧
      Recorded α j ν w.val.law z.val.law := by
    obtain ⟨z,hn,he,hz,hr⟩ := step_joint ha had hc hν hs j w.val w.property
    exact ⟨⟨z,hz⟩,hn,he,hr⟩
  choose step hstep' using hstep
  let start : S 0 := ⟨v,by norm_num [radius]; exact hv⟩
  let seq : (j : ℕ) → S j := Nat.rec (motive:=S) start step
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun e => by simp [e] at had; linarith
  obtain ⟨M,hM,hm⟩ := uniform_exact_stage (u:=fun j => (seq j).val.cost)
    hd ha hp hc hA (fun i => (seq i).val.pos) (fun i => (hstep' i (seq i)).2.1.le)
  refine ⟨fun j => (seq j).val.law,hv,fun j => (hstep' j (seq j)).1,h0,
    fun j => (hstep' j (seq j)).2.2,M,hM,?_,M+1,by linarith,fun j => ?_⟩
  · intro j Q hQ hb g hg
    exact ((seq j).val.control Q hQ hb g hg).trans
      (mul_le_mul_of_nonneg_right (hm j) (sq_nonneg _))
  exact tested_of_uniform hp (seq j).val.control (by nlinarith [hm j])
end Lorentz
