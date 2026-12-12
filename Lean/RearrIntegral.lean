import RearrBasic
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [SeminormedAddCommGroup F]
variable {μ : Measure X} {f : X → F} {B a b p s : ℝ} {W : ℕ → ℝ}

/-- Integral of a single power, allowing an integrable singularity at zero. -/
theorem lintegral_rpow_Ioc_zero (hb : 0 ≤ b) (ha : 0 < a) :
    (∫⁻ t in Ioc (0:ℝ) b, ENNReal.ofReal (t^(a-1))) = ENNReal.ofReal (b^a / a) := by
  have hl : -1 < a-1 := by linarith
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b) hl).1
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) b)] (fun t : ℝ => t ^ (a-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hb,
      integral_rpow (Or.inl hl), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

theorem mass_on_set_le (hp : 0 < p) (hs : 0 < s) (hb : 0 ≤ b) (ha : 0 ≤ a)
    {A : Set ℝ} (hA : MeasurableSet A) (hsub : A ⊆ Ioc 0 b)
    (hmaj : ∀ t ∈ A, rearr μ f t ≤ a) :
    (∫⁻ t in A, ENNReal.ofReal (t^(s/p-1) * rearr μ f t ^ s))
      ≤ ENNReal.ofReal (a^s * (b^(s/p) / (s/p))) := by
  calc
    _ ≤ ∫⁻ t in A, ENNReal.ofReal (a^s) * ENNReal.ofReal (t^(s/p-1)) := by
      refine setLIntegral_mono' hA ?_
      intro t ht
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm (a^s)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (rearr_nonneg _ _ _) (hmaj t ht) hs.le)
        (Real.rpow_nonneg (hsub ht).1.le _))
    _ ≤ ∫⁻ t in Ioc (0:ℝ) b, ENNReal.ofReal (a^s) * ENNReal.ofReal (t^(s/p-1)) :=
      lintegral_mono_set hsub
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_rpow_Ioc_zero hb (div_pos hs hp), ENNReal.ofReal_mul (by positivity)]

def sample (μ : Measure X) (f : X → F) (p : ℝ) (k : ℕ) : ℝ :=
  ((2:ℝ)^k)^(1/p) * rearr μ f (2^k)

theorem sample_nonneg (μ : Measure X) (f : X → F) (p : ℝ) (k : ℕ) :
    0 ≤ sample μ f p k :=
  mul_nonneg (by positivity) (rearr_nonneg _ _ _)

theorem dyadic_mass_le (hB : 0 ≤ B) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B)
    (hp : 0 < p) (hs : 0 < s) (k : ℕ) :
    (∫⁻ t in Ico ((2:ℝ)^k) (2^(k+1)), ENNReal.ofReal (t^(s/p-1) * rearr μ f t ^ s))
     ≤ ENNReal.ofReal ((2:ℝ)^(s/p) / (s/p)) * ENNReal.ofReal (sample μ f p k ^ s) := by
  have hsub : Ico ((2:ℝ)^k) (2^(k+1)) ⊆ Ioc 0 (2^(k+1):ℝ) := by
    intro t ht
    exact ⟨lt_of_lt_of_le (by positivity) ht.1, ht.2.le⟩
  refine (mass_on_set_le hp hs (by positivity) (rearr_nonneg μ f (2^k)) measurableSet_Ico hsub
    (fun _ ht => rearr_antitone hB hf ht.1)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold sample
  rw [pow_succ, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (rearr_nonneg _ _ _), ← Real.rpow_mul (by positivity),
      show (1:ℝ)/p*s=s/p by ring]
  ring

theorem lorentzMass_le_samples (hB : 0 ≤ B) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B)
    (hp : 0 < p) (hs : 0 < s) :
    lorentzMass μ f p s ≤ ENNReal.ofReal (B^s * (1 / (s/p))) +
      ENNReal.ofReal ((2:ℝ)^(s/p) / (s/p)) *
      ∑' k : ℕ, ENNReal.ofReal (sample μ f p k ^ s) := by
  let A : ℕ → Set ℝ := fun k => Ico ((2:ℝ)^k) (2^(k+1))
  have hsub : Ioi (0:ℝ) ⊆ Ioc 0 1 ∪ ⋃ k, A k := by
    intro t ht
    by_cases h : t ≤ 1
    · exact Or.inl ⟨ht,h⟩
    · obtain ⟨k, hk⟩ := exists_nat_pow_near (le_of_not_ge h) (show (1:ℝ) < 2 by norm_num)
      exact Or.inr (mem_iUnion.mpr ⟨k,hk⟩)
  unfold lorentzMass
  refine ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans
    (add_le_add ?_ ?_)
  · simpa only [Real.one_rpow] using
      (mass_on_set_le hp hs (by norm_num : (0:ℝ) ≤ 1) hB measurableSet_Ioc
        (Set.Subset.refl _) (fun t _ => rearr_le_of_aeBound hB hf t))
  · rw [← ENNReal.tsum_mul_left]
    exact (lintegral_iUnion_le A _).trans (tsum_le_tsum (dyadic_mass_le hB hf hp hs))

theorem sample_mul_weight_le (hB : 0 ≤ B) (hW : ∀ k, 0 < W k)
    (hw : weightedBound μ f W p B) (k : ℕ) :
    W k * sample μ f p k ≤ B := by
  apply (sq_le_sq₀ (mul_nonneg (hW k).le (sample_nonneg _ _ _ _)) hB).mp
  unfold sample
  rw [← mul_assoc]
  refine le_trans ?_ (hw (k+1))
  exact Finset.single_le_sum (f := fun i => (W i * ((2:ℝ)^i)^(1/p) * rearr μ f (2^i))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))

theorem sample_pow_le (hB : 0 ≤ B) (hW : ∀ k, 0 < W k)
    (hw : weightedBound μ f W p B) (hs : 0 < s) (k : ℕ) :
    sample μ f p k ^ s ≤ B^s * W k ^ (-s) := by
  have h := sample_mul_weight_le hB hW hw k
  rw [Real.rpow_neg (hW k).le, ← div_eq_mul_inv, ← Real.div_rpow hB (hW k).le]
  exact Real.rpow_le_rpow (sample_nonneg _ _ _ _) ((le_div_iff₀' (hW k)).mpr h) hs.le

/-- Integral estimate (8), valid for every s > 0 with an inverse s-summable weight. -/
theorem lorentzMass_le (hB : 0 ≤ B) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B)
    (hp : 0 < p) (hs : 0 < s) (hW : ∀ k, 0 < W k)
    (hw : weightedBound μ f W p B) (hsum : Summable (fun k => W k ^ (-s))) :
    lorentzMass μ f p s ≤ ENNReal.ofReal (B^s * (1 / (s/p))) +
      ENNReal.ofReal ((2:ℝ)^(s/p) / (s/p)) * ENNReal.ofReal (B^s) *
      ENNReal.ofReal (∑' k : ℕ, W k ^ (-s)) := by
  refine (lorentzMass_le_samples hB hf hp hs).trans (add_le_add le_rfl ?_)
  rw [mul_assoc, ENNReal.ofReal_tsum_of_nonneg (fun i => Real.rpow_nonneg (hW i).le _) hsum,
    ← ENNReal.tsum_mul_left (a := ENNReal.ofReal (B^s))]
  refine mul_le_mul' le_rfl (tsum_le_tsum fun k => ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (sample_pow_le hB hW hw hs k)

end Lorentz.Rearr
