import NormSquare

/-!
Pass from a single interpolation functional to a countable weighted square
sum. Convergence follows from the L² trial, independently of the second
weight. The square-function bound works for every nonnegative finite family.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Lorentz.Norm
variable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {r : ℝ≥0∞} {u v w : ℕ → ℝ} {f : Ω → E}

lemma Xsq_nonneg (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hw : ∀ k, 0 ≤ w k)
    (hf : MemLp f 2 μ) : 0 ≤ Xsq μ r u v w f :=
  tsum_nonneg fun k => mul_nonneg (hw k) (Dsq_nonneg (hu k) (hv k) hf)

lemma Xsq_summable (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * u k)) (hf : MemLp f 2 μ) :
    Summable (fun k => w k * Dsq μ r (u k) (v k) f) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k) (Dsq_nonneg (hu k) (hv k) hf))
    ?_ (hs.mul_right (lpNorm f 2 μ ^ 2))
  intro k
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Dsq_le_left (hu k) (hv k) hf) (hw k)

lemma Xsq_upper (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * u k)) (hf : MemLp f 2 μ) :
    Xsq μ r u v w f ≤ (∑' k, w k * u k) * lpNorm f 2 μ ^ 2 := by
  rw [← tsum_mul_right]
  refine (Xsq_summable hu hv hw hs hf).tsum_le_tsum ?_ (hs.mul_right _)
  intro k
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Dsq_le_left (hu k) (hv k) hf) (hw k)

theorem Xsq_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hw : ∀ k, 0 ≤ w k)
    (hs : Summable (fun k => w k * u k)) (hf : MemLp f 2 μ) (c : 𝕜) :
    Xsq μ r u v w (c • f) = ‖c‖ ^ 2 * Xsq μ r u v w f := by
  unfold Xsq
  refine HasSum.tsum_eq ?_
  convert ((Xsq_summable (r := r) hu hv hw hs hf).hasSum.mul_left (‖c‖ ^ 2)) using 1
  ext k
  rw [Dsq_smul (hu k) (hv k) hf, mul_left_comm]

variable [NormedSpace ℝ E]

theorem Xsq_weighted (hr : 2 ≤ r) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k))
    {s : Finset ι} {b : ι → ℝ} {g : ι → Ω → E} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hf : MemLp f 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ ∑ i ∈ s, b i * ‖g i x‖ ^ 2) :
    Xsq μ r u v w f ≤ ∑ i ∈ s, b i * Xsq μ r u v w (g i) := by
  let G := fun i k => b i * (w k * Dsq μ r (u k) (v k) (g i))
  have hG : ∀ i ∈ s, Summable (G i) :=
    fun i hi => (Xsq_summable hu hv hw hs (hg i hi)).mul_left _
  refine le_trans ((Xsq_summable hu hv hw hs hf).tsum_le_tsum ?_ (summable_sum hG)) ?_
  · intro k
    refine (mul_le_mul_of_nonneg_left (Dsq_weighted hr (hu k) (hv k) hb hf hg h)
      (hw k)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => mul_left_comm _ _ _)
  · rw [Summable.tsum_finsetSum hG]
    exact le_of_eq (Finset.sum_congr rfl (fun _ _ => tsum_mul_left))

theorem Xsq_square (hr : 2 ≤ r) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k))
    {s : Finset ι} {g : ι → Ω → E} (hf : MemLp f 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ ∑ i ∈ s, ‖g i x‖ ^ 2) :
    Xsq μ r u v w f ≤ ∑ i ∈ s, Xsq μ r u v w (g i) := by
  simpa using Xsq_weighted hr hu hv hw hs (b := fun _ => 1) (fun _ _ => zero_le_one)
    hf hg (by simpa using h)

end Lorentz.Norm
