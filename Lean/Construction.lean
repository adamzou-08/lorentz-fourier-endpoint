import CompactLimit
import DimConvolve
import GreedLStage
import RearrIteration
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Geom Metric
open scoped Classical
variable {α C p : ℝ} {A : ℕ} {ν : ProbabilityMeasure (Space d)}

/-- Smoothing on finite sources, with one fixed noise distribution. -/
def Smoother (ν : ProbabilityMeasure (Space d)) (p : ℝ) (A : ℕ) (C : ℝ) : Prop :=
  ∀ (ρ : ProbabilityMeasure (Space d)) (h L U : ℝ),
    (ρ : Measure (Space d)).support.Finite → 0 < h → 16 ≤ L → 0 ≤ U →
    LocalEstimate (ρ : Measure (Space d)) (cube (L/h/2)) p U →
    ∃ σ : ProbabilityMeasure (Space d), Smooth.IsSmoothing ρ ν σ h ∧
      UniformEstimate (σ : Measure (Space d)) p ((1+C*(L^A)⁻¹)*U)

structure State (d : ℕ) (p : ℝ) where
  law : ProbabilityMeasure (Space d)
  cost : ℝ
  pos : 0 ≤ cost
  control : UniformEstimate (law : Measure (Space d)) p cost

theorem first_stage (hp : 2 < p) (hc : 0 ≤ C)
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : Smoother ν p A C) :
    ∃ v : State d p, (v.law : Measure (Space d)).support ⊆ closedBall 0 1 := by
  let ρ : ProbabilityMeasure (Space d) := ⟨Measure.dirac 0, inferInstance⟩
  have hρ : (ρ : Measure (Space d)).support.Finite := by
    apply (Set.finite_singleton (0 : Space d)).subset
    apply Measure.support_subset_of_isClosed isClosed_singleton
    change {0} ∈ ae (Measure.dirac (0 : Space d))
    rw [ae_dirac_eq]
    exact mem_singleton _
  obtain ⟨U,hU,h⟩ := Net.exists_dirac_local d hp (16/1/2)
  obtain ⟨σ,hσ,he⟩ := hs ρ 1 16 U hρ zero_lt_one le_rfl hU h
  exact ⟨⟨σ,_,by positivity,he⟩,smoothed_dirac_support hν (ρ:=ρ) rfl hσ⟩

def nextCost (d : ℕ) (α : ℝ) (A : ℕ) (C : ℝ) (j : ℕ) (U : ℝ) : ℝ :=
  (1 + C * (stageL α j ^ A)⁻¹) * ((1 + stageEps α j) * U +
    Net.localCost (index d α) (stageEps α j) (stageM d α j) (stageN d α j))

theorem step_stage (ha : 0 < α) (had : α < d) (hc : 0 ≤ C)
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : Smoother ν (index d α) A C) (j : ℕ) (v : State d (index d α)) :
    ∃ w : State d (index d α), Near α j v.law w.law ∧ w.cost = nextCost d α A C j v.cost := by
  have hp := index_gt ha had
  obtain ⟨x,hx,hQ⟩ := Net.exists_stage_sample v.law ha had j v.pos v.control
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
  refine ⟨⟨σ,_,hP,hg⟩,?_,rfl⟩
  refine ⟨s,?_,?_,smoothed_empirical_support x hν (radius_pos _) (ρ:=ρ) rfl hσ⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hx i

theorem endpoint_of_smoother (ha : 0 < α) (had : α < d) (hc : 0 ≤ C)
    (hA : 2 / stageDelta α ≤ (A : ℝ))
    (hν : (ν : Measure (Space d)).support ⊆ closedBall 0 (1/2))
    (hs : Smoother ν (index d α) A C) :
    Endpoint d α := by
  obtain ⟨v,hv⟩ := first_stage (index_gt ha had) hc hν hs
  choose next hnext using step_stage ha had hc hν hs
  let seq : ℕ → State d (index d α) := Nat.rec v next
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun e => by simp [e] at had; linarith
  exact endpoint_of_stages ha had (fun i => (seq i).law) (fun i => (seq i).cost)
    hv (fun i => (hnext i (seq i)).1)
    (fun i => (seq i).control)
    (uniform_exact_stage hd ha (index_gt ha had) hc hA (fun i => (seq i).pos)
      (fun i => (hnext i (seq i)).2.le))
end Lorentz
