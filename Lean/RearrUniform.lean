import RearrIntegral
import RearrWeights

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [SeminormedAddCommGroup F]
variable {μ : Measure X} {f : X → F} {B t p s : ℝ} {W : ℕ → ℝ}

theorem weak_bound (hB : 0 ≤ B) (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ B)
    (hp : 0 < p) (hW : ∀ k, 1 ≤ W k)
    (hw : weightedBound μ f W p B) (ht : 0 < t) :
    t^(1/p) * rearr μ f t ≤ (2:ℝ)^(1/p) * B := by
  by_cases ht1 : t ≤ 1
  · exact mul_le_mul (Real.rpow_le_rpow ht.le (ht1.trans one_le_two) (by positivity))
      (rearr_le_of_aeBound hB hf _) (rearr_nonneg _ _ _) (by positivity)
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (le_of_not_ge ht1) (show (1:ℝ)<2 by norm_num)
  have hkk : sample μ f p k ≤ B := by
    refine le_trans ?_ (sample_mul_weight_le hB (fun i => zero_lt_one.trans_le (hW i)) hw k)
    exact le_mul_of_one_le_left (sample_nonneg _ _ _ _) (hW k)
  calc
    _ ≤ ((2:ℝ)^(k+1))^(1/p) * rearr μ f (2^k) :=
      mul_le_mul (Real.rpow_le_rpow ht.le hk'.le (by positivity))
        (rearr_antitone hB hf hk) (rearr_nonneg _ _ _) (by positivity)
    _ = (2:ℝ)^(1/p) * sample μ f p k := by
      rw [pow_succ', Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hkk (by positivity)

theorem lorentzMass_uniform (μ : Measure X) (F : Type*) [SeminormedAddCommGroup F]
    (hp : 0 < p) (hs : 0 < s) (hW : ∀ k, 0 < W k)
    (hsum : Summable (fun k => W k ^ (-s))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → F) (B : ℝ), 0 ≤ B → (∀ᵐ x ∂μ, ‖f x‖ ≤ B) →
      weightedBound μ f W p B → lorentzMass μ f p s ≤ ENNReal.ofReal (C * B ^ s) := by
  have hn : 0 ≤ ∑' k, W k ^ (-s) := tsum_nonneg (fun i => Real.rpow_nonneg (hW i).le _)
  refine ⟨1 / (s/p) + ((2:ℝ)^(s/p) / (s/p)) * ∑' k, W k^(-s), by positivity, ?_⟩
  intro f B hB hf hw
  refine (lorentzMass_le hB hf hp hs hW hw hsum).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^(s/p) / (s/p)),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

theorem lorentzMass_uniform_exp (μ : Measure X) (F : Type*) [SeminormedAddCommGroup F]
    (hp : 0 < p) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → F) (B : ℝ), 0 ≤ B → (∀ᵐ x ∂μ, ‖f x‖ ≤ B) →
      weightedBound μ f (fun k => Real.exp (Real.sqrt k)) p B →
      lorentzMass μ f p s ≤ ENNReal.ofReal (C * B ^ s) :=
  lorentzMass_uniform μ F hp hs (fun _ => Real.exp_pos _) (exp_sqrt_summable s hs)

end Lorentz.Rearr
