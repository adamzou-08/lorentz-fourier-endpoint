import NormCore
import Mathlib.Tactic.Choose

/-!
The square-function inequality with coefficient one. The pointwise splitting
uses only a real scalar action, so complex and real functions are both covered.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Lorentz.Norm
variable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {r : ℝ≥0∞} {u v : ℝ} {f : Ω → E} {s : Finset ι} {g : ι → Ω → E}

lemma sq_mem (hf : MemLp f r μ) : MemLp (fun x => ‖f x‖ ^ 2) (r / 2) μ := by
  simpa [Real.rpow_two] using hf.norm_rpow_div 2

lemma sq_lp (r : ℝ≥0∞) (hf : AEStronglyMeasurable f μ) :
    lpNorm (fun x => ‖f x‖ ^ 2) (r / 2) μ = lpNorm f r μ ^ 2 := by
  have h := eLpNorm_norm_rpow (p := r / 2) f hf (by norm_num : (0 : ℝ) < 2)
  rw [ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at h
  simpa [Real.rpow_two, ENNReal.rpow_two, toReal_eLpNorm] using congrArg ENNReal.toReal h

lemma lp_sq_dom (hr : 2 ≤ r) (hf : AEStronglyMeasurable f μ)
    (hg : ∀ i ∈ s, MemLp (g i) r μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ ∑ i ∈ s, ‖g i x‖ ^ 2) :
    MemLp f r μ ∧ lpNorm f r μ ^ 2 ≤ ∑ i ∈ s, lpNorm (g i) r μ ^ 2 := by
  let F := fun x => ‖f x‖ ^ 2
  let G := fun i x => ‖g i x‖ ^ 2
  have hG : ∀ i ∈ s, MemLp (G i) (r / 2) μ := fun i hi => sq_mem (hg i hi)
  have hs : MemLp (∑ i ∈ s, G i) (r / 2) μ := by
    simpa only [← Finset.sum_apply] using memLp_finsetSum s hG
  have hF : AEStronglyMeasurable F μ := by
    simpa only [F, sq] using! hf.norm.mul hf.norm
  have hle : ∀ᵐ x ∂μ, ‖F x‖ ≤ ‖(∑ i ∈ s, G i) x‖ := by
    filter_upwards [h] with x hx
    simp only [F, G, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f x‖), Finset.sum_apply]
    exact hx.trans (le_abs_self _)
  constructor
  · apply (memLp_norm_rpow_iff (q := 2) hf (by norm_num) (by norm_num)).mp
    simpa [Real.rpow_two, F] using hs.mono hF hle
  · have hr' : 1 ≤ r / 2 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
      exact hr
    rw [← sq_lp r hf]
    calc
      lpNorm F (r / 2) μ ≤ lpNorm (∑ i ∈ s, G i) (r / 2) μ :=
        ENNReal.toReal_mono hs.eLpNorm_ne_top (eLpNorm_mono_ae hF hle)
      _ ≤ ∑ i ∈ s, lpNorm (G i) (r / 2) μ := lpNorm_sum_le hG hr'
      _ = _ := Finset.sum_congr rfl (fun i hi => sq_lp r (hg i hi).aestronglyMeasurable)

lemma euclidean_triangle (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, a i ^ 2) + Real.sqrt (∑ i ∈ s, b i ^ 2)) ^ 2 := by
  have ha : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hb : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    Real.sq_sqrt ha, Real.sq_sqrt hb]
  gcongr
  exact Real.sum_mul_le_sqrt_mul_sqrt s a b

variable [NormedSpace ℝ E]

lemma split_bounds (f : E) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (h : ‖f‖ ≤ A + B) :
    ‖(A / (A + B)) • f‖ ≤ A ∧ ‖f - (A / (A + B)) • f‖ ≤ B := by
  rcases (add_nonneg ha hb).eq_or_lt with he|he
  · have hz : f = 0 := norm_le_zero_iff.mp (h.trans_eq he.symm)
    simpa [hz] using And.intro ha hb
  have h1 : 1 - A / (A + B) = B / (A + B) := by field_simp; ring
  have h2 : f - (A / (A + B)) • f = (B / (A + B)) • f := by
    rw [← h1, sub_smul, one_smul]
  rw [h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ha he.le), abs_of_nonneg (div_nonneg hb he.le)]
  constructor
  · exact (mul_le_mul_of_nonneg_left h (div_nonneg ha he.le)).trans_eq
      (div_mul_cancel₀ A he.ne')
  · exact (mul_le_mul_of_nonneg_left h (div_nonneg hb he.le)).trans_eq
      (div_mul_cancel₀ B he.ne')

lemma Dsq_square_trial (hr : 2 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : MemLp f 2 μ) {a b : ι → Ω → E}
    (ha : ∀ i ∈ s, MemLp (a i) 2 μ) (hb : ∀ i ∈ s, MemLp (b i) r μ)
    (he : ∀ i ∈ s, g i = a i + b i)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ ∑ i ∈ s, ‖g i x‖ ^ 2) :
    Dsq μ r u v f ≤ ∑ i ∈ s, cost μ r u v (a i) (b i) := by
  let A := fun x => Real.sqrt (∑ i ∈ s, ‖a i x‖ ^ 2)
  let B := fun x => Real.sqrt (∑ i ∈ s, ‖b i x‖ ^ 2)
  have hA : AEStronglyMeasurable A μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (memLp_finsetSum s (fun i hi => sq_mem (ha i hi))).aestronglyMeasurable
  have hB : AEStronglyMeasurable B μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (memLp_finsetSum s (fun i hi => sq_mem (hb i hi))).aestronglyMeasurable
  let P := fun x => (A x / (A x + B x)) • f x
  have hP : AEStronglyMeasurable P μ :=
    (hA.aemeasurable.div (hA.add hB).aemeasurable).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  have hsplit : ∀ᵐ x ∂μ, ‖P x‖ ^ 2 ≤ ∑ i ∈ s, ‖a i x‖ ^ 2 ∧
      ‖(f - P) x‖ ^ 2 ≤ ∑ i ∈ s, ‖b i x‖ ^ 2 := by
    filter_upwards [h] with x hx
    have hax : 0 ≤ A x := Real.sqrt_nonneg _
    have hbx : 0 ≤ B x := Real.sqrt_nonneg _
    have hs : ‖f x‖ ^ 2 ≤ (A x + B x) ^ 2 := by
      refine hx.trans (le_trans (Finset.sum_le_sum ?_)
        (euclidean_triangle s (fun i => ‖a i x‖) (fun i => ‖b i x‖)))
      intro i hi
      rw [he i hi, Pi.add_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
    have hx' : ‖f x‖ ≤ A x + B x := le_of_sq_le_sq hs (add_nonneg hax hbx)
    obtain ⟨hp,hq⟩ := split_bounds _ hax hbx hx'
    exact ⟨(pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖a i x‖))),
      (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans_eq
      (Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖b i x‖)))⟩
  obtain ⟨hp,hpa⟩ := lp_sq_dom le_rfl hP ha (hsplit.mono fun _ hh => hh.1)
  obtain ⟨hq,hqb⟩ := lp_sq_dom hr (hf.aestronglyMeasurable.sub hP) hb
    (hsplit.mono fun _ hh => hh.2)
  refine (Dsq_le_cost hu hv hp hq (add_sub_cancel _ _).symm).trans ?_
  simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hpa hu) (mul_le_mul_of_nonneg_left hqb hv)

theorem Dsq_square (hr : 2 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : MemLp f 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ ∑ i ∈ s, ‖g i x‖ ^ 2) :
    Dsq μ r u v f ≤ ∑ i ∈ s, Dsq μ r u v (g i) := by
  classical
  by_contra! hlt
  let δ := Dsq μ r u v f - ∑ i ∈ s, Dsq μ r u v (g i)
  let ε := δ / (s.card + 1 : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hlt
  have hε : 0 < ε := by unfold ε; positivity
  have hcard : ε * (s.card + 1 : ℝ) = δ := div_mul_cancel₀ _ (by positivity)
  choose! a b ha hb he hcost using fun i hi => near_decomp r u v (hg i hi) hε
  have hle := (Dsq_square_trial hr hu hv hf ha hb he h).trans
    (Finset.sum_le_sum (s := s) fun i hi => (hcost i hi).le)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hle
  unfold δ at hcard
  linarith

theorem Dsq_weighted (hr : 2 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i)
    (hf : MemLp f 2 μ) (hg : ∀ i ∈ s, MemLp (g i) 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ ∑ i ∈ s, b i * ‖g i x‖ ^ 2) :
    Dsq μ r u v f ≤ ∑ i ∈ s, b i * Dsq μ r u v (g i) := by
  let G := fun i => Real.sqrt (b i) • g i
  have hG : ∀ i ∈ s, MemLp (G i) 2 μ := fun i hi => (hg i hi).const_smul _
  refine (Dsq_square hr hu hv hf hG ?_).trans_eq ?_
  · filter_upwards [h] with x hx
    refine hx.trans_eq (Finset.sum_congr rfl ?_)
    intro i hi
    simp only [G, Pi.smul_apply, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (hb i hi)]
  · refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [G, Dsq_smul hu hv (hg i hi), Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hb i hi)]

end Lorentz.Norm
