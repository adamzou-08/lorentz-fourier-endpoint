import NormEquiv
import NormMidpoint
import GreedLStep

/-!
A complex Banach space with the norm from (3). The identity on L² equivalence classes is a continuous linear
equivalence in both directions. Its smoothness constant is r - 1.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Lorentz.Norm
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The same equivalence classes as complex L², with a new norm. -/
def X (μ : Measure Ω) (_P : Spec) := Lp ℂ 2 μ

variable (μ : Measure Ω) (P : Spec)

instance : AddCommGroup (X μ P) := inferInstanceAs (AddCommGroup (Lp ℂ 2 μ))
instance : Module ℂ (X μ P) := inferInstanceAs (Module ℂ (Lp ℂ 2 μ))
instance : Module ℝ (X μ P) := inferInstanceAs (Module ℝ (Lp ℂ 2 μ))
instance : IsScalarTower ℝ ℂ (X μ P) := inferInstanceAs (IsScalarTower ℝ ℂ (Lp ℂ 2 μ))

private def seminormX (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] :
    Seminorm 𝕜 (Lp ℂ 2 μ) :=
  Xseminorm 𝕜 ℂ μ P.hr P.hu P.hv P.hw P.hs

instance : _root_.Norm (X μ P) := ⟨fun f => seminormX μ P ℂ f⟩

lemma norm_X_sq (f : X μ P) :
    ‖f‖ ^ 2 = Xsq μ P.r P.u P.v P.w (⇑(show Lp ℂ 2 μ from f)) :=
  Real.sq_sqrt (Xsq_nonneg P.hu P.hv P.hw (Lp.memLp _))

variable [IsFiniteMeasure μ]

private theorem Xcore : NormedSpace.Core ℂ (X μ P) where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_smul c f := map_smul_eq_mul (seminormX μ P ℂ) c (show Lp ℂ 2 μ from f)
  norm_triangle f g := map_add_le_add (seminormX μ P ℂ)
    (show Lp ℂ 2 μ from f) (show Lp ℂ 2 μ from g)
  norm_eq_zero_iff f := by
    constructor
    · intro h
      have h0 : ‖(show Lp ℂ 2 μ from f)‖ ^ 2 ≤
          ((1 + volumeFactor μ P.r ^ 2) / P.w 0) * ‖f‖ ^ 2 := by
        rw [norm_X_sq]
        exact Xsq_lower P (Lp.memLp _)
      rw [h,zero_pow (by norm_num),mul_zero] at h0
      have hzero : ‖(show Lp ℂ 2 μ from f)‖ = 0 := by nlinarith only [h0]
      exact norm_eq_zero.mp hzero
    · rintro rfl
      exact map_zero (seminormX μ P ℂ)

instance : NormedAddCommGroup (X μ P) := .ofCore (Xcore μ P)
instance : NormedSpace ℂ (X μ P) := .ofCore (Xcore μ P)
instance : NormedSpace ℝ (X μ P) where
  norm_smul_le c f := (map_smul_eq_mul (seminormX μ P ℝ) c (show Lp ℂ 2 μ from f)).le

private def linX : Lp ℂ 2 μ ≃ₗ[ℂ] X μ P where
  toFun f := f
  invFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def equivX : Lp ℂ 2 μ ≃L[ℂ] X μ P := by
  refine (linX μ P).toContinuousLinearEquivOfBounds
    (Real.sqrt (∑' k, P.w k * P.u k))
    (Real.sqrt ((1 + volumeFactor μ P.r ^ 2) / P.w 0)) ?_ ?_
  · intro f
    have hc : 0 ≤ ∑' k, P.w k * P.u k :=
      tsum_nonneg fun k => mul_nonneg (P.hw k) (P.hu k)
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_X_sq, mul_pow, Real.sq_sqrt hc]
    exact Xsq_upper P.hu P.hv P.hw P.hs (Lp.memLp f)
  · intro f
    have hw := P.hw0
    have hc : 0 ≤ (1 + volumeFactor μ P.r ^ 2) / P.w 0 := by positivity
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hc, norm_X_sq]
    exact Xsq_lower P (Lp.memLp _)

def fromL2 : Lp ℂ 2 μ →L[ℂ] X μ P := (equivX μ P).toContinuousLinearMap
def toL2 : X μ P →L[ℂ] Lp ℂ 2 μ := (equivX μ P).symm.toContinuousLinearMap

@[simp] lemma toL2_fromL2 (f : Lp ℂ 2 μ) : toL2 μ P (fromL2 μ P f) = f := rfl
@[simp] lemma fromL2_toL2 (f : X μ P) : fromL2 μ P (toL2 μ P f) = f := rfl

lemma equivX_sq (f : Lp ℂ 2 μ) :
    ‖equivX μ P f‖ ^ 2 = Xsq μ P.r P.u P.v P.w (⇑f) :=
  norm_X_sq μ P (equivX μ P f)

lemma equivX_toLp_sq {μ : Measure Ω} [IsFiniteMeasure μ] (P : Spec)
    {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    ‖equivX μ P (hf.toLp f)‖ ^ 2 = Xsq μ P.r P.u P.v P.w f :=
  (equivX_sq μ P _).trans
    (Xsq_congr P.hr P.hu P.hv P.hw P.hs (Lp.memLp _) hf hf.coeFn_toLp)

private def uniformX : Lp ℂ 2 μ ≃ᵤ X μ P where
  toEquiv := (equivX μ P).toEquiv
  uniformContinuous_toFun := (fromL2 μ P).uniformContinuous
  uniformContinuous_invFun := (toL2 μ P).uniformContinuous

instance : CompleteSpace (X μ P) :=
  (uniformX μ P).completeSpace_iff.mp inferInstance

theorem smoothX : Lorentz.Net.Smooth (X μ P) (P.r.toReal - 1) := by
  intro g h
  obtain ⟨a,rfl⟩ := (equivX μ P).surjective g
  obtain ⟨b,rfl⟩ := (equivX μ P).surjective h
  rw [← map_add, ← map_sub, equivX_sq, equivX_sq, equivX_sq, equivX_sq,
    Xsq_congr P.hr P.hu P.hv P.hw P.hs (Lp.memLp _) ((Lp.memLp a).add (Lp.memLp b))
      (Lp.coeFn_add a b),
    Xsq_congr P.hr P.hu P.hv P.hw P.hs (Lp.memLp _) ((Lp.memLp a).sub (Lp.memLp b))
      (Lp.coeFn_sub a b)]
  exact Xsq_midpoint P.hr P.hrt P.hu P.hv P.hw P.hs (Lp.memLp a) (Lp.memLp b)

end Lorentz.Norm
