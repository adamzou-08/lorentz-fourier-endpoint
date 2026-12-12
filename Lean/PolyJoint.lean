import PolyGlobal
import Joint
import PolyPairStage
import PolyIteration
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
noncomputable section
namespace Lorentz
open Geom Metric Rearr
variable {d A : ℕ} {α C p : ℝ} {ν : ProbabilityMeasure (Space d)}

def NearP (α : ℝ) (j : ℕ) (ν σ : ProbabilityMeasure (Space d)) : Prop :=
  ∃ s : Finset (Space d), s.card ≤ stageNP d α j ∧
    ((s : Set (Space d)) ⊆ (ν : Measure (Space d)).support) ∧
    (σ : Measure (Space d)).support ⊆ ⋃ x ∈ s, closedBall x (radius (j+1)/2)

def SmootherP (ν : ProbabilityMeasure (Space d)) (p : ℝ) (A : ℕ) (C : ℝ) : Prop :=
  ∀ (ρ : ProbabilityMeasure (Space d)) (h L U : ℝ),
    (ρ : Measure (Space d)).support.Finite → 0 < h → 16 ≤ L → 0 ≤ U →
    LocalEstimateP (ρ : Measure (Space d)) (cube (L/h/2)) p U →
    ∃ σ : ProbabilityMeasure (Space d), Smooth.IsSmoothing ρ ν σ h ∧
      UniformEstimateP (σ : Measure (Space d)) p ((1+C*(L^A)⁻¹)*U)

structure StateP (d : ℕ) (p : ℝ) where
  law : ProbabilityMeasure (Space d)
  cost : ℝ
  pos : 0 ≤ cost
  control : UniformEstimateP (law : Measure (Space d)) p cost

def nextCostP (d : ℕ) (α : ℝ) (A : ℕ) (C : ℝ) (j : ℕ) (U : ℝ) : ℝ :=
  (1 + C * (stageL α j ^ A)⁻¹) * ((1 + stageEps α j) * U +
    Net.localCostP (index d α) (stageEps α j) (stageM d α j) (stageNP d α j))

def RecordedP (α : ℝ) (j : ℕ) (σ v w : ProbabilityMeasure (Space d)) : Prop :=
  ∃ x : Fin (stageNP d α j) → Space d,
    Pair.FourierGood (v : Measure (Space d)) (Pair.stageFreq j) (Pair.stageCP d α 2 * Pair.stageAP d α j) x ∧
    ∃ ρ : ProbabilityMeasure (Space d), (ρ : Measure (Space d)) = Net.empirical x ∧
      Smooth.IsSmoothing ρ σ w (radius (j+1))

theorem first_jointP (hp : 2 < p) (hc : 0 ≤ C)
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : SmootherP ν p A C) :
    ∃ v : StateP d p, (v.law : Measure (Space d)).support ⊆ closedBall 0 1 ∧
      Smooth.IsSmoothing ⟨Measure.dirac 0,inferInstance⟩ ν v.law 1 := by
  let ρ : ProbabilityMeasure (Space d) := ⟨Measure.dirac 0, inferInstance⟩
  have hρ : (ρ : Measure (Space d)).support.Finite := by
    apply (Set.finite_singleton (0 : Space d)).subset
    apply Measure.support_subset_of_isClosed isClosed_singleton
    change {0} ∈ ae (Measure.dirac (0 : Space d))
    rw [ae_dirac_eq]
    exact mem_singleton _
  obtain ⟨U,hU,h⟩ := Net.exists_dirac_localP d hp (16/1/2)
  obtain ⟨σ,hσ,he⟩ := hs ρ 1 16 U hρ zero_lt_one le_rfl hU h
  exact ⟨⟨σ,_,by positivity,he⟩,smoothed_dirac_support hν (ρ:=ρ) rfl hσ,hσ⟩

theorem step_jointP (ha : 0 < α) (had : α < d) (hc : 0 ≤ C)
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : SmootherP ν (index d α) A C) (j : ℕ) (v : StateP d (index d α))
    (hv : (v.law : Measure (Space d)).support ⊆ closedBall 0 (2 - radius j)) :
    ∃ w : StateP d (index d α), NearP α j v.law w.law ∧ w.cost = nextCostP d α A C j v.cost ∧
      (w.law : Measure (Space d)).support ⊆ closedBall 0 (2 - radius (j+1)) ∧
      RecordedP α j ν v.law w.law := by
  have hp := index_gt ha had
  have hb : ∀ ξ ∈ (v.law : Measure (Space d)).support, ‖ξ‖ ≤ 2 := by
    intro ξ hξ
    have hf := mem_closedBall.mp (hv hξ)
    rw [dist_zero_right] at hf
    exact hf.trans (sub_le_self _ (radius_pos _).le)
  obtain ⟨x,hx,hQ⟩ := Pair.joint_sampleP v.law ha had j v.pos v.control hb zero_lt_two
  let ρ : ProbabilityMeasure (Space d) := ⟨Net.empirical x, Net.empirical_prob (Net.stage_sample_posP ha d j) x⟩
  let s := Finset.univ.image x
  have hρ : (ρ : Measure (Space d)).support.Finite := by
    apply s.finite_toSet.subset
    exact Measure.support_subset_of_isClosed s.isClosed (empirical_ae_centers x)
  have hL : 16 ≤ stageL α j := le_add_of_nonneg_right
    (Real.rpow_nonneg (stageJ_pos _).le _)
  have he := stageEps_pos α j
  have hU := v.pos
  have hV := Net.localCost_nonnegP hp he (stageM d α j) (stageNP d α j)
  have hr : stageL α j / radius (j+1) = stageR α j := by
    simp only [stageR,radius,one_div,inv_pow,div_inv_eq_mul]
  rw [← hr] at hQ
  obtain ⟨σ,hσ,hg⟩ := hs ρ (radius (j+1)) (stageL α j) _ hρ (radius_pos _) hL
    (add_nonneg (mul_nonneg (by positivity) hU) hV) hQ
  have hP : 0 ≤ nextCostP d α A C j v.cost := by
    unfold nextCostP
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

theorem joint_processP (ha : 0 < α) (had : α < d) (hc : 0 ≤ C)
    (hA : 2 / stageDelta α ≤ (A : ℝ))
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : SmootherP ν (index d α) A C) :
    ∃ τ : ℕ → ProbabilityMeasure (Space d),
      (τ 0 : Measure (Space d)).support ⊆ closedBall 0 1 ∧
      (∀ j, NearP α j (τ j) (τ (j+1))) ∧
      Smooth.IsSmoothing ⟨Measure.dirac 0,inferInstance⟩ ν (τ 0) 1 ∧
      (∀ j, RecordedP α j ν (τ j) (τ (j+1))) ∧
      ∃ M : ℝ, 0 < M ∧ (∀ j, UniformEstimateP (τ j : Measure (Space d)) (index d α) M) ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ j, Tested (τ j) linWeight (index d α) K := by
  have hp := index_gt ha had
  obtain ⟨v,hv,h0⟩ := first_jointP hp hc hν hs
  let S (j : ℕ) := {w : StateP d (index d α) //
    (w.law : Measure (Space d)).support ⊆ closedBall 0 (2 - radius j)}
  have hstep (j : ℕ) (w : S j) : ∃ z : S (j+1),
      NearP α j w.val.law z.val.law ∧ z.val.cost = nextCostP d α A C j w.val.cost ∧
      RecordedP α j ν w.val.law z.val.law := by
    obtain ⟨z,hn,he,hz,hr⟩ := step_jointP ha had hc hν hs j w.val w.property
    exact ⟨⟨z,hz⟩,hn,he,hr⟩
  choose step hstep' using hstep
  let start : S 0 := ⟨v,by norm_num [radius]; exact hv⟩
  let seq : (j : ℕ) → S j := Nat.rec (motive:=S) start step
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun e => by simp [e] at had; linarith
  obtain ⟨M,hM,hm⟩ := uniform_exact_stageP (u:=fun j => (seq j).val.cost)
    hd ha hp hc hA (fun i => (seq i).val.pos) (fun i => (hstep' i (seq i)).2.1.le)
  refine ⟨fun j => (seq j).val.law,hv,fun j => (hstep' j (seq j)).1,h0,
    fun j => (hstep' j (seq j)).2.2,M,hM,?_,M+1,by linarith,fun j => ?_⟩
  · intro j Q hQ hb g hg
    exact ((seq j).val.control Q hQ hb g hg).trans
      (mul_le_mul_of_nonneg_right (hm j) (sq_nonneg _))
  exact tested_of_uniformP hp (seq j).val.control (by nlinarith [hm j])
end Lorentz
