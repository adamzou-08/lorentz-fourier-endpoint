import NormSeries

/-!
Midpoint estimates under taking the infimum over decompositions and summing
the scales. These transfer theorems keep the exact constant of the Lʳ input.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Lorentz.Norm
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure Ω} {r : ℝ≥0∞} {u v C : ℝ} {f g : Ω → E}

def Midpoint (μ : Measure Ω) (r : ℝ≥0∞) (C : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  ∀ f g : Ω → E, MemLp f r μ → MemLp g r μ →
    lpNorm (f + g) r μ ^ 2 + lpNorm (f - g) r μ ^ 2 ≤
      2 * lpNorm f r μ ^ 2 + 2 * C * lpNorm g r μ ^ 2

lemma L2_parallelogram (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    lpNorm (f + g) 2 μ ^ 2 + lpNorm (f - g) 2 μ ^ 2 =
      2 * (lpNorm f 2 μ ^ 2 + lpNorm g 2 μ ^ 2) := by
  have h := parallelogram_law_with_norm ℝ (hf.toLp f) (hg.toLp g)
  rw [← MemLp.toLp_add, ← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp,
    Lp.norm_toLp, Lp.norm_toLp] at h
  exact h

theorem Dsq_midpoint_of_lp (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 1 ≤ C)
    (hmid : Midpoint μ r C E) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Dsq μ r u v (f + g) + Dsq μ r u v (f - g) ≤
      2 * Dsq μ r u v f + 2 * C * Dsq μ r u v g := by
  refine transfer_two hf hg (by norm_num) (by positivity) ?_
  intro a b z t ha hb he hz ht he'
  have hp : f + g = (a + z) + (b + t) := by rw [he,he']; abel
  have hm : f - g = (a - z) + (b - t) := by rw [he,he']; abel
  refine (add_le_add (Dsq_le_cost hu hv (ha.add hz) (hb.add ht) hp)
    (Dsq_le_cost hu hv (ha.sub hz) (hb.sub ht) hm)).trans ?_
  unfold cost
  linarith only [congrArg (fun x : ℝ => u * x) (L2_parallelogram ha hz),
    mul_le_mul_of_nonneg_left (hmid b t hb ht) hv,
    mul_le_mul_of_nonneg_right hC (mul_nonneg hu (sq_nonneg (lpNorm z 2 μ)))]

theorem Xsq_midpoint_of_lp {u v w : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k))
    (hC : 1 ≤ C) (hmid : Midpoint μ r C E) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Xsq μ r u v w (f + g) + Xsq μ r u v w (f - g) ≤
      2 * Xsq μ r u v w f + 2 * C * Xsq μ r u v w g := by
  have hp := Xsq_summable (r := r) hu hv hw hs (hf.add hg)
  have hm := Xsq_summable (r := r) hu hv hw hs (hf.sub hg)
  have hx := (Xsq_summable (r := r) hu hv hw hs hf).mul_left 2
  have hy := (Xsq_summable (r := r) hu hv hw hs hg).mul_left (2 * C)
  unfold Xsq
  rw [← hp.tsum_add hm, ← tsum_mul_left, ← tsum_mul_left, ← hx.tsum_add hy]
  refine (hp.add hm).tsum_le_tsum ?_ (hx.add hy)
  intro k
  linarith only [mul_le_mul_of_nonneg_left
    (Dsq_midpoint_of_lp (hu k) (hv k) hC hmid hf hg) (hw k)]

end Lorentz.Norm
