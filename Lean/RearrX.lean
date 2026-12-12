import RearrDsq
import NormSeries

open MeasureTheory Lorentz.Norm
open scoped ENNReal
noncomputable section
namespace Lorentz.Rearr
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
variable {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} {B p : ℝ}
  {W : ℕ → ℝ} {r : ℝ≥0∞}

def leftCoeff (k : ℕ) : ℝ := ((2:ℝ)^k)⁻¹
def rightCoeff (r : ℝ≥0∞) (k : ℕ) : ℝ := ((2:ℝ)^k)^(-(2/r.toReal))
def scaleCoeff (W : ℕ → ℝ) (p : ℝ) (k : ℕ) : ℝ := (W k * ((2:ℝ)^k)^(1/p))^2

theorem rearr_sq_sum_le_Xsq (hf : MemLp f 2 μ) (hr : 1 ≤ r) (hrf : r ≠ ∞)
    (hc : Summable (fun k => scaleCoeff W p k * leftCoeff k)) (n : ℕ) :
    ∑ k ∈ Finset.range n, (W k * ((2:ℝ)^k)^(1/p) * rearr μ f (2^k))^2 ≤
      2 * Xsq μ r leftCoeff (rightCoeff r) (scaleCoeff W p) f := by
  have hu (k : ℕ) : 0 ≤ leftCoeff k := by unfold leftCoeff; positivity
  have hv (k : ℕ) : 0 ≤ rightCoeff r k := by unfold rightCoeff; positivity
  have hw (k : ℕ) : 0 ≤ scaleCoeff W p k := sq_nonneg _
  have ht := Xsq_summable (r := r) hu hv hw hc hf
  have hsum := ht.sum_le_tsum (Finset.range n)
    (fun i _ => mul_nonneg (hw i) (Dsq_nonneg (hu i) (hv i) hf))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow _ (rearr _ _ _), mul_left_comm (2:ℝ) (scaleCoeff W p k)]
  exact mul_le_mul_of_nonneg_left
    (rearr_sq_le_Dsq hf (by positivity : (0:ℝ) < 2^k) hr hrf) (hw k)

theorem weightedBound_of_Xsq (hf : MemLp f 2 μ) (hr : 1 ≤ r) (hrf : r ≠ ∞)
    (hc : Summable (fun k => scaleCoeff W p k * leftCoeff k))
    (hX : 2 * Xsq μ r leftCoeff (rightCoeff r) (scaleCoeff W p) f ≤ B^2) :
    weightedBound μ f W p B :=
  fun n => (rearr_sq_sum_le_Xsq hf hr hrf hc n).trans hX

theorem rearr_tsum_le_Xsq (hf : MemLp f 2 μ) (hr : 1 ≤ r) (hrf : r ≠ ∞)
    (hc : Summable (fun k => scaleCoeff W p k * leftCoeff k)) :
    Summable (fun k : ℕ => (W k * ((2:ℝ)^k)^(1/p) * rearr μ f (2^k))^2) ∧
    ∑' k : ℕ, (W k * ((2:ℝ)^k)^(1/p) * rearr μ f (2^k))^2 ≤
      2 * Xsq μ r leftCoeff (rightCoeff r) (scaleCoeff W p) f := by
  have h := rearr_sq_sum_le_Xsq hf hr hrf hc
  have hm := summable_of_sum_range_le (f := fun k : ℕ =>
    (W k * ((2:ℝ)^k)^(1/p) * rearr μ f (2^k))^2) (fun k => sq_nonneg _) h
  exact ⟨hm, hm.tsum_le_of_sum_range_le h⟩

end Lorentz.Rearr
