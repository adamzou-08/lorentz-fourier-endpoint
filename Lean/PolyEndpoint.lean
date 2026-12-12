import UniformLimit
import PolyJoint
import PolyBall
import PolyPairSalem
import PolyEmpirical
import EndpointGeometry
open MeasureTheory Filter Topology Set
open scoped ENNReal MeasureTheory
noncomputable section
namespace Lorentz
open Geom Metric Rearr
variable {d : ℕ} {α : ℝ}
theorem limit_dyadicP {ν : ℕ → ProbabilityMeasure (Space d)}
    (ha : 0 < α) (h0 : (ν 0 : Measure (Space d)).support ⊆ closedBall 0 1)
    (hn : ∀ j, NearP α j (ν j) (ν (j+1))) :
    ∃ μ : ProbabilityMeasure (Space d), ∃ φ : ℕ → ℕ,
      Tendsto (ν ∘ φ) atTop (𝓝 μ) ∧ IsCompact (μ : Measure (Space d)).support ∧
      DyadicCover (μ : Measure (Space d)).support α (fun j => 1 + (d:ℝ)*j) := by
  unfold NearP at hn
  choose s hc hs ht using hn
  have hbound (m : ℕ) : (ν m : Measure (Space d)) (closedBall 0 2)ᶜ = 0 := by
    apply measure_mono_null (compl_subset_compl.mpr (support_bounded ν s hs ht h0 m))
    exact Measure.measure_compl_support
  obtain ⟨σ, φ, hφ, hw⟩ := weak_subseq (isCompact_closedBall 0 2) hbound
  have hσ := weak_support hw (isClosed_closedBall (x:=(0 : Space d)) (ε:=2))
    (.of_forall fun n => hbound (φ n))
  refine ⟨σ,φ,hw,(isCompact_closedBall 0 2).of_isClosed_subset Measure.isClosed_support hσ, ?_⟩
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
    · refine (Nat.cast_le.mpr (hc j)).trans ((stageN_leP ha d j).trans_eq ?_)
      simp only [stageUnroundedP,stageD,linWeight,stageJ,Nat.cast_mul,
        Nat.cast_succ,show (2:ℝ) = 1+1 by norm_num,add_assoc,mul_assoc]

/-- The same measure satisfies the extension estimate and all three bounds in (2). -/
theorem polynomial_geometry (ha : 0 < α) (had : α < (d:ℝ)) :
    ∃ μ : ProbabilityMeasure (Space d),
      let F := (μ : Measure (Space d)).support
      let w := fun j : ℕ => 1 + (d:ℝ)*j
      IsCompact F ∧ dimH F = ENNReal.ofReal α ∧ upperBoxDim F = ENNReal.ofReal α ∧
      Tendsto (fun r : ℝ => Real.log (coverCount F r) / (-Real.log r)) (𝓝[>] 0) (𝓝 α) ∧
      AllIndicesP μ (index d α) ∧ DyadicCover F α w ∧
      DyadicMass (μ : Measure (Space d)) α w ∧ Pair.FourierDecayP μ α ∧
      (∃ C : ℝ, 0 < C ∧ ∀ x : Space d, ‖Pair.freq (μ : Measure (Space d)) (-x)‖ ≤
        C * (1 + ‖x‖)^(-(α/2))) ∧
      (∃ U : ℝ, 0 < U ∧ UniformEstimateP (μ : Measure (Space d)) (index d α) U) ∧
      ¬ SigmaFinite ((μH[α]).restrict F) := by
  have hp := index_gt ha had
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun e => by simp [e] at had; linarith
  obtain ⟨A,hA⟩ := exists_nat_gt (2 / stageDelta α)
  obtain ⟨b,hb⟩ := Smooth.empiricalP d A hp
  obtain ⟨ν,ψ,hs,hψ,hr⟩ := Smooth.exists_decay_frames d
  obtain ⟨C,hC,hf⟩ := hψ b
  obtain ⟨B,hB,h⟩ := hb ν C ψ hC hf
  obtain ⟨τ,hτ,hn,h0,hsteps,M,hM,huniform,K,hK,hbound⟩ := joint_processP ha had hB hA.le hs h
  obtain ⟨μ,φ,ht,hc,hcover⟩ := limit_dyadicP ha hτ hn
  have hU := uniform_weak_limitP hp ht (fun i => huniform (φ i))
  have hw := weighted_weak_limit ht (fun i => hbound (φ i))
  have hi := allIndices_of_weightedP (by linarith) hK hw
  have hm := dyadicMass_endpointP hd ha hw
  have hfdec := Pair.weak_fourier_decayP ha hr h0 hsteps ht
  have hμ : (μ : Measure (Space d)) (μ : Measure (Space d)).support = 1 :=
    (prob_compl_eq_zero_iff Measure.isClosed_support.measurableSet).mp Measure.measure_compl_support
  have hweight := mildWeight_linear d
  obtain ⟨hh,hu⟩ := dimensions_eq_dyadic ha hμ hweight hcover hm
  have hlim := log_coverCount_tendsto_dyadic ha hμ hweight hcover hm
  have hwtop : Tendsto (fun j : ℕ => 1 + (d:ℝ)*j) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun j : ℕ => (j:ℝ)) _ tendsto_natCast_atTop_atTop
    intro j
    have hv : (1:ℝ) ≤ d := by exact_mod_cast hd
    exact le_add_of_nonneg_of_le zero_le_one (le_mul_of_one_le_left (Nat.cast_nonneg _) hv)
  have hns := hm.not_sigmaFinite ha hwtop (hμ.trans_ne one_ne_zero)
  exact ⟨μ,hc,hh,hu,hlim,hi,hcover,hm,hfdec,hfdec.classical ha,⟨M,hM,hU⟩,hns⟩

#print axioms polynomial_geometry
end Lorentz
