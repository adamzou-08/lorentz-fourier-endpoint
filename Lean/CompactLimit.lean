import GlobalEnergy
import DimNest
import DimCover
import RearrStage
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open scoped MeasureTheory
open Geom Metric
variable {α : ℝ}
def index (d : ℕ) (α : ℝ) : ℝ := 2 * (d:ℝ) / α

theorem index_gt (ha : 0 < α) (had : α < d) : 2 < index d α := by
  rw [index, lt_div_iff₀ ha]
  linarith

def Endpoint (d : ℕ) (α : ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure (Space d),
    let F := (μ : Measure (Space d)).support
    IsCompact F ∧ dimH F = ENNReal.ofReal α ∧
      upperBoxDim F = ENNReal.ofReal α ∧
      Tendsto (fun r : ℝ => Real.log (coverCount F r) / (-Real.log r)) (𝓝[>] 0) (𝓝 α) ∧
      AllIndices μ (index d α)

def Near (α : ℝ) (j : ℕ) (ν σ : ProbabilityMeasure (Space d)) : Prop :=
  ∃ s : Finset (Space d), s.card ≤ stageN d α j ∧
    ((s : Set (Space d)) ⊆ (ν : Measure (Space d)).support) ∧
    (σ : Measure (Space d)).support ⊆ ⋃ x ∈ s, closedBall x (radius (j+1)/2)

theorem limit_covers {ν : ℕ → ProbabilityMeasure (Space d)}
    (ha : 0 < α) (h0 : (ν 0 : Measure (Space d)).support ⊆ closedBall 0 1)
    (hn : ∀ j, Near α j (ν j) (ν (j+1))) :
    ∃ μ : ProbabilityMeasure (Space d), ∃ φ : ℕ → ℕ,
      Tendsto (ν ∘ φ) atTop (𝓝 μ) ∧ IsCompact (μ : Measure (Space d)).support ∧
      BoxGrowth (μ : Measure (Space d)).support α := by
  unfold Near at hn
  choose s hc hs ht using hn
  have hbound (m : ℕ) : (ν m : Measure (Space d)) (closedBall 0 2)ᶜ = 0 := by
    apply measure_mono_null (compl_subset_compl.mpr (support_bounded ν s hs ht h0 m))
    exact Measure.measure_compl_support
  obtain ⟨σ, φ, hφ, hw⟩ := weak_subseq (isCompact_closedBall 0 2) hbound
  have hσ := weak_support hw (isClosed_closedBall (x:=(0 : Space d)) (ε:=2))
    (.of_forall fun n => hbound (φ n))
  refine ⟨σ,φ,hw,(isCompact_closedBall 0 2).of_isClosed_subset Measure.isClosed_support hσ, ?_⟩
  refine DyadicCover.toBoxGrowth ?_ ha (mildWeight_exp_sqrt d)
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  cases j with
  | zero => omega
  | succ j =>
    refine ⟨s j,?_,?_⟩
    · apply weak_support hw (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)
      filter_upwards [hφ.tendsto_atTop (eventually_ge_atTop (j+1))] with m hm
      exact measure_mono_null (compl_subset_compl.mpr
        (support_nested ν s hs ht (j:=j) (m:=φ m) hm)) Measure.measure_compl_support
    · refine (Nat.cast_le.mpr (hc j)).trans ((stageN_le ha d j).trans_eq ?_)
      simp only [stageUnrounded,stageD,expWeight,stageJ,Nat.cast_mul,
        Nat.cast_succ,show (2:ℝ) = 1+1 by norm_num,add_assoc,mul_assoc]

theorem endpoint_of_stages (ha : 0 < α) (had : α < d)
    (ν : ℕ → ProbabilityMeasure (Space d)) (u : ℕ → ℝ)
    (h0 : (ν 0 : Measure (Space d)).support ⊆ closedBall 0 1)
    (hn : ∀ j, Near α j (ν j) (ν (j+1)))
    (hu : ∀ j, UniformEstimate (ν j : Measure (Space d)) (index d α) (u j))
    (hm : ∃ M : ℝ, 0 < M ∧ ∀ j, u j ≤ M) :
    Endpoint d α := by
  obtain ⟨M,hM,hM'⟩ := hm
  obtain ⟨σ,φ,ht,hc,hbox⟩ := limit_covers ha h0 hn
  have hp := index_gt ha had
  have hw : Weighted σ expWeight (index d α) (M+1) := by
    apply weighted_weak_limit ht
    intro i
    exact tested_of_uniform hp (hu (φ i)) (by nlinarith [hM' (φ i)])
  have hi := allIndices_of_weighted (by linarith) (by linarith) hw
  obtain ⟨C,_,hC⟩ := hi.2
  have hb := growth_of_weak hC
  have hd : 0 < (d:ℝ) := ha.trans had
  have he : 2 * (d:ℝ) / index d α = α := by unfold index; field_simp
  rw [he] at hb
  have hμ : (σ : Measure (Space d)) (σ : Measure (Space d)).support = 1 :=
    (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp Measure.measure_compl_support
  obtain ⟨hh,hub⟩ := dimensions_eq ha hμ hbox hb
  exact ⟨σ,hc,hh,hub,log_coverCount_tendsto ha hμ hbox hb,hi⟩
end Lorentz
