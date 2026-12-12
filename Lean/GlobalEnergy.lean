import WeakLimit
import WeakBall
import LocalEnergy
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

open Metric
variable {p K U : ℝ}

theorem tested_of_uniform (hp : 2 < p) (h : UniformEstimate (μ : Measure (Space d)) p U)
    (hUK : 2 * U ≤ K^2) : Tested μ expWeight p K := by
  intro f
  let Q (i : ℕ) := closedBall (0 : Space d) i
  let F := extension μ f
  let u (i : ℕ) := (Q i).indicator F
  have hf := bc_mem μ f
  have ht (x : Space d) : Tendsto (fun i => u i x) atTop (𝓝 (F x)) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop n] with i hi
    have hx : x ∈ Q i := mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact hn.le.trans (Nat.cast_le.mpr hi))
    exact (indicator_of_mem hx F).symm
  have hb (i : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂volume, ‖u i x‖ ≤ M := by
    refine ⟨lpNorm f 2 (μ : Measure (Space d)),lpNorm_nonneg,?_⟩
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ Q i
    · rw [show u i x = F x from indicator_of_mem hx F]
      exact norm_extension_le hf x
    · rw [show u i x = 0 from indicator_of_notMem hx F,norm_zero]
      exact lpNorm_nonneg
  refine weightedBound_limit (u:=u) (f:=F) (D:=fun _ => K * lpNorm f 2 (μ : Measure (Space d)))
    ht hb tendsto_const_nhds ?_
  intro i
  have hQ : MeasurableSet (Q i) := measurableSet_closedBall
  have hbd : Bornology.IsBounded (Q i) := isBounded_closedBall
  let : IsFiniteMeasure (volume.restrict (Q i)) :=
    isFiniteMeasure_restrict.mpr hbd.measure_lt_top.ne
  have hh : 2 * Xenergy (volume.restrict (Q i)) p F ≤ (K * lpNorm f 2 (μ : Measure (Space d)))^2 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (h (Q i) hQ hbd f hf) zero_le_two).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hUK (sq_nonneg _))
  have hw := weightedBound_exp_of_Xsq (extension_local_mem hf hbd) hp hh
  intro n
  unfold u
  simp_rw [rearr_cut hQ]
  exact hw n

/-- The finite-index inequality is written for the s-th power of the quasi-norm. -/
def FiniteEstimate (μ : ProbabilityMeasure (Space d)) (p s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ g : Space d → ℂ, MemLp g 2 (μ : Measure (Space d)) →
    lorentzMass volume (extension μ g) p s ≤
      ENNReal.ofReal (C * (lpNorm g 2 (μ : Measure (Space d))) ^ s)

def AllIndices (μ : ProbabilityMeasure (Space d)) (p : ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → FiniteEstimate μ p s) ∧
    ∃ C : ℝ, 0 < C ∧ WeakEstimate μ p C

theorem allIndices_of_weighted (hp : 0 < p) (hK : 1 ≤ K) (h : Weighted μ expWeight p K) :
    AllIndices μ p := by
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hb (g : Space d → ℂ) (hg : MemLp g 2 (μ : Measure (Space d))) :
      ∀ᵐ x ∂volume, ‖extension μ g x‖ ≤ K * lpNorm g 2 (μ : Measure (Space d)) := by
    apply Eventually.of_forall
    intro x
    exact (norm_extension_le hg x).trans (le_mul_of_one_le_left lpNorm_nonneg hK)
  constructor
  · intro s hs
    obtain ⟨C,hC,hb'⟩ := lorentzMass_uniform_exp (volume : Measure (Space d)) ℂ hp hs
    refine ⟨C*K^s,by positivity,?_⟩
    intro g hg
    rw [mul_assoc, ← Real.mul_rpow hK'.le lpNorm_nonneg]
    exact hb' _ _ (mul_nonneg hK'.le lpNorm_nonneg) (hb g hg) (h g hg)
  · refine ⟨2^(1/p)*K,by positivity,?_⟩
    intro g hg t ht
    rw [mul_assoc]
    exact weak_bound (mul_nonneg hK'.le lpNorm_nonneg) (hb g hg) hp
      (fun k => Real.one_le_exp_iff.mpr (Real.sqrt_nonneg _)) (h g hg) ht
end Lorentz
