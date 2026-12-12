import NormSeries

/-!
The square-function estimate implies the triangle inequality by the two-term
weighted Cauchy inequality. This also descends to the usual L² quotient.
-/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Lorentz.Norm
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {r : ℝ≥0∞} {f g : Ω → E}

private lemma cauchy_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    (x + y) ^ 2 ≤ (a+b)/a * x ^ 2 + (a+b)/b * y ^ 2 := by
  field_simp
  linarith only [sq_nonneg (b*x-a*y)]

omit [MeasurableSpace Ω] in
private lemma pair_triangle (S : (Ω → E) → ℝ) (hf : 0 ≤ S f) (hg : 0 ≤ S g)
    (bound : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (∀ x, ‖(f+g) x‖ ^ 2 ≤ a * ‖f x‖ ^ 2 + b * ‖g x‖ ^ 2) →
      S (f+g) ≤ a * S f + b * S g) :
    Real.sqrt (S (f+g)) ≤ Real.sqrt (S f) + Real.sqrt (S g) := by
  by_contra! hlt
  let ε := (Real.sqrt (S (f+g)) - (Real.sqrt (S f) + Real.sqrt (S g))) / 3
  have hε : 0 < ε := by unfold ε; linarith
  let a := Real.sqrt (S f) + ε
  let b := Real.sqrt (S g) + ε
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have h₁ : 0 ≤ (a+b)/a := by positivity
  have h₂ : 0 ≤ (a+b)/b := by positivity
  have hle := bound _ _ h₁ h₂ (fun x =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f x) (g x)) 2).trans
      (cauchy_two ha hb _ _))
  have hfa : S f ≤ a ^ 2 := by
    calc
      S f = Real.sqrt (S f) ^ 2 := (Real.sq_sqrt hf).symm
      _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hε.le) 2
  have hgb : S g ≤ b ^ 2 := by
    calc
      S g = Real.sqrt (S g) ^ 2 := (Real.sq_sqrt hg).symm
      _ ≤ b ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hε.le) 2
  have hs : Real.sqrt (S (f+g)) ≤ a+b := by
    refine (Real.sqrt_le_left (by positivity)).mpr
      ((hle.trans (add_le_add (mul_le_mul_of_nonneg_left hfa h₁)
        (mul_le_mul_of_nonneg_left hgb h₂))).trans_eq ?_)
    field_simp
  unfold a b ε at hs
  linarith

variable [NormedSpace ℝ E]

private def two {α : Type*} (a b : α) : Bool → α
  | true => a
  | false => b

private lemma two_good {α : Type*} {a b : α} {P : α → Prop} (ha : P a) (hb : P b) :
    ∀ i ∈ Finset.univ, P (two a b i) := by
  rintro (_|_) _
  · exact hb
  · exact ha

theorem Dsq_triangle {u v : ℝ} (hr : 2 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (Dsq μ r u v (f+g)) ≤ Real.sqrt (Dsq μ r u v f) + Real.sqrt (Dsq μ r u v g) := by
  refine pair_triangle _ (Dsq_nonneg hu hv hf) (Dsq_nonneg hu hv hg) ?_
  intro a b ha hb h
  have h' := Dsq_weighted hr hu hv (two_good (P := fun x => 0 ≤ x) ha hb)
    (hf.add hg) (two_good (P := fun z => MemLp z 2 μ) hf hg)
    (Eventually.of_forall (fun x => by simpa [Fintype.sum_bool,two] using h x))
  simpa [Fintype.sum_bool,two] using h'

variable {u v w : ℕ → ℝ}

theorem Xsq_triangle (hr : 2 ≤ r) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k))
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (Xsq μ r u v w (f+g)) ≤
      Real.sqrt (Xsq μ r u v w f) + Real.sqrt (Xsq μ r u v w g) := by
  refine pair_triangle _ (Xsq_nonneg hu hv hw hf) (Xsq_nonneg hu hv hw hg) ?_
  intro a b ha hb h
  have h' := Xsq_weighted hr hu hv hw hs (two_good (P := fun x => 0 ≤ x) ha hb)
    (hf.add hg) (two_good (P := fun z => MemLp z 2 μ) hf hg)
    (Eventually.of_forall (fun x => by simpa [Fintype.sum_bool,two] using h x))
  simpa [Fintype.sum_bool,two] using h'

theorem Xsq_congr (hr : 2 ≤ r) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k))
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : f =ᵐ[μ] g) :
    Xsq μ r u v w f = Xsq μ r u v w g := by
  have mono : ∀ a b : Ω → E, MemLp a 2 μ → MemLp b 2 μ → a =ᵐ[μ] b →
      Xsq μ r u v w a ≤ Xsq μ r u v w b := by
    intro a b ha hb e
    have h' := Xsq_square hr hu hv hw hs (s := ({()} : Finset Unit)) (g := fun _ => b)
      ha (fun _ _ => hb) (e.mono fun x hx => by simp [hx])
    simpa using h'
  exact le_antisymm (mono f g hf hg h) (mono g f hg hf h.symm)

/-- The functional on equivalence classes, homogeneous over ℝ or ℂ. -/
def Xseminorm (𝕜 E : Type*) [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] (μ : Measure Ω)
    (hr : 2 ≤ r) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k)
    (hw : ∀ k, 0 ≤ w k) (hs : Summable (fun k => w k * u k)) :
    Seminorm 𝕜 (Lp E 2 μ) :=
  Seminorm.of (fun f : Lp E 2 μ => Real.sqrt (Xsq μ r u v w (⇑f)))
    (fun f g => by
      rw [Xsq_congr hr hu hv hw hs (Lp.memLp _) ((Lp.memLp f).add (Lp.memLp g))
        (Lp.coeFn_add f g)]
      exact Xsq_triangle hr hu hv hw hs (Lp.memLp f) (Lp.memLp g))
    (fun c f => by
      rw [Xsq_congr hr hu hv hw hs (Lp.memLp _) ((Lp.memLp f).const_smul c)
        (Lp.coeFn_smul c f), Xsq_smul hu hv hw hs (Lp.memLp f) c,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])

end Lorentz.Norm
