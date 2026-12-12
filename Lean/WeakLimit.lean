import WeakExtension
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace BoundedContinuousFunction
noncomputable section
namespace Lorentz
open Rearr
variable {d : ℕ} {μ : ProbabilityMeasure (Space d)} {g : Space d → ℂ}

theorem bc_approx (hg : MemLp g 2 (μ : Measure (Space d))) :
    ∃ f : ℕ → (Space d →ᵇ ℂ),
      Tendsto (fun i => lpNorm (f i) 2 (μ : Measure (Space d))) atTop
        (𝓝 (lpNorm g 2 (μ : Measure (Space d)))) ∧
      ∀ x, Tendsto (fun i => extension μ (f i) x) atTop (𝓝 (extension μ g x)) := by
  let m := (μ : Measure (Space d))
  let F := BoundedContinuousFunction.toLp 2 m ℂ (E:=ℂ)
  have hd : DenseRange F := BoundedContinuousFunction.toLp_denseRange ℂ m ℂ (by norm_num)
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hd (hg.toLp g))
  choose f hf using hu
  have he (i : ℕ) : (u i : Space d → ℂ) =ᵐ[m] (f i : Space d → ℂ) := by
    rw [← hf i]
    exact BoundedContinuousFunction.coeFn_toLp 2 m ℂ (f i)
  refine ⟨f, ?_, ?_⟩
  · have hn (i : ℕ) : ‖u i‖ = lpNorm (f i) 2 m := by
      rw [Lp.norm_def, eLpNorm_congr_ae (he i)]
      rfl
    have ht' := ht.norm
    simp_rw [hn, Lp.norm_toLp] at ht'
    exact ht'
  intro x
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun i => dist_nonneg) ?_ (tendsto_iff_dist_tendsto_zero.mp ht)
  intro i
  rw [dist_eq_norm, extension_sub (bc_mem μ (f i)) hg, dist_eq_norm, Lp.norm_def]
  have hfg : ((u i - hg.toLp g : Lp ℂ 2 m) : Space d → ℂ) =ᵐ[m] (⇑(f i) - g) := by
    refine (Lp.coeFn_sub _ _).trans ?_
    exact (he i).sub hg.coeFn_toLp
  rw [eLpNorm_congr_ae hfg]
  exact norm_extension_le ((bc_mem μ (f i)).sub hg) x

def Weighted (μ : ProbabilityMeasure (Space d)) (W : ℕ → ℝ) (p K : ℝ) : Prop :=
  ∀ g : Space d → ℂ, MemLp g 2 (μ : Measure (Space d)) →
    weightedBound volume (extension μ g) W p (K * lpNorm g 2 (μ : Measure (Space d)))

def Tested (μ : ProbabilityMeasure (Space d)) (W : ℕ → ℝ) (p K : ℝ) : Prop :=
  ∀ g : Space d →ᵇ ℂ, weightedBound volume (extension μ g) W p
    (K * lpNorm g 2 (μ : Measure (Space d)))

theorem extension_bc_bounded (ν : ProbabilityMeasure (Space d)) (f : Space d →ᵇ ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂(volume : Measure (Space d)), ‖extension ν f x‖ ≤ M := by
  refine ⟨lpNorm f 2 (ν : Measure (Space d)), lpNorm_nonneg, ?_⟩
  apply Filter.Eventually.of_forall
  intro x
  exact norm_extension_le (bc_mem ν f) x

set_option maxHeartbeats 300000
theorem weighted_of_tested {p K : ℝ} {W : ℕ → ℝ} (h : Tested μ W p K) :
    Weighted μ W p K := by
  intro g hg
  obtain ⟨f,hn,ht⟩ := bc_approx hg
  refine weightedBound_limit (μ:=(volume : Measure (Space d))) (f:=extension μ g)
    (u:=fun i => extension μ (f i)) (W:=W) (p:=p)
    (D:=fun i => K * lpNorm (f i) 2 (μ : Measure (Space d))) ht ?_ (hn.const_mul K) ?_
  · exact fun i => extension_bc_bounded μ (f i)
  · exact fun i => h (f i)
    
theorem weighted_weak_limit {p K : ℝ} {W : ℕ → ℝ} {ν : ℕ → ProbabilityMeasure (Space d)}
    (ht : Tendsto ν atTop (𝓝 μ)) (h : ∀ i, Tested (ν i) W p K) :
    Weighted μ W p K := by
  apply weighted_of_tested
  intro f
  refine weightedBound_limit (μ:=(volume : Measure (Space d))) (f:=extension μ f)
    (u:=fun i => extension (ν i) f) (W:=W) (p:=p)
    (D:=fun i => K * lpNorm f 2 (ν i : Measure (Space d))) ?_ ?_ ?_ ?_
  · exact extension_tendsto ht f
  · exact fun i => extension_bc_bounded (ν i) f
  · exact (bc_lpNorm_tendsto ht f).const_mul K
  · exact fun i => h i f

theorem weak_subseq {ν : ℕ → ProbabilityMeasure (Space d)} {K : Set (Space d)}
    (hK : IsCompact K) (h : ∀ i, (ν i : Measure (Space d)) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure (Space d), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
  have hc : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε he
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n,rfl⟩,rfl⟩
    exact (h n).trans_le he.le
  obtain ⟨σ, _, φ, hm, ht⟩ := hc.tendsto_subseq (x:=ν) (fun i =>
    subset_closure (mem_range_self i))
  exact ⟨σ, φ, hm, ht⟩

theorem weak_support {ν : ℕ → ProbabilityMeasure (Space d)} {K : Set (Space d)}
    (ht : Tendsto ν atTop (𝓝 μ)) (hK : IsClosed K)
    (h : ∀ᶠ i in atTop, (ν i : Measure (Space d)) Kᶜ = 0) :
    (μ : Measure (Space d)).support ⊆ K := by
  apply Measure.support_subset_of_isClosed hK
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hK.isOpen_compl
  rw [liminf_congr h, liminf_const] at hle
  exact le_bot_iff.mp hle
end Lorentz
