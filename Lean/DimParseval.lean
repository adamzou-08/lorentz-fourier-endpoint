import WeakExtension
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Parseval on a Euclidean ball from the unit torus

The support is strictly inside the half-open fundamental cube. We use
the measure-preserving representatives of Mathlib's unit additive torus.
The coefficient convention is the positive exponential, so opposite modes
appear in the bilinear identity.
-/

open MeasureTheory Filter Topology Set Metric UnitAddTorus
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section

namespace Lorentz.Geom

variable {d : ℕ} {F G : Space d → ℂ}

/-- Positive-sign Fourier coefficient at an integer lattice point. -/
def coef (f : Space d → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∫ z, phase (WithLp.toLp 2 (fun i => (k i : ℝ))) z * f z

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def corner (d : ℕ) : Fin d → ℝ := fun _ => -(1/2)

private def cube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Ioc (corner d i) (corner d i + 1)}

private theorem measurable_cube (d : ℕ) : MeasurableSet (cube d) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

private def rep (t : UnitAddTorus (Fin d)) : Space d :=
  WithLp.toLp 2 ((measurableEquivPiIoc (corner d)) t).val

private theorem rep_mem (hF : MemLp F 2 volume) :
    MemLp (fun t => F (rep t)) 2 volume := by
  have h1 := (hF.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d))).restrict (cube d)
  have h2 := h1.comp_measurePreserving (measurePreserving_subtype_coe (measurable_cube d))
  exact h2.comp_measurePreserving (measurePreserving_equivPiIoc (corner d))

private theorem mem_cube_of_mem_ball {x : Fin d → ℝ}
    (hx : WithLp.toLp 2 x ∈ closedBall (0 : Space d) (1/4)) : x ∈ cube d := by
  rw [mem_closedBall, dist_zero_right] at hx
  intro i
  have hi : ‖x i‖ ≤ (1:ℝ)/4 := (PiLp.norm_apply_le (WithLp.toLp 2 x) i).trans hx
  rw [Real.norm_eq_abs, abs_le] at hi
  simp only [corner, mem_Ioc]
  constructor <;> linarith

private theorem integral_rep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space d → E) (hf : ∀ z, z ∉ closedBall (0 : Space d) (1/4) → f z = 0) :
    (∫ t : UnitAddTorus (Fin d), f (rep t)) = ∫ z, f z := by
  rw [integral_preimage _ (corner d),
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding f]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube d)
    (fun x hx => hf (WithLp.toLp 2 x) (mt mem_cube_of_mem_ball hx)))
  apply setIntegral_congr_fun (measurable_cube d)
  intro x hx
  let z : {x : Fin d → ℝ // ∀ i, x i ∈ Ioc (corner d i) (corner d i + 1)} := ⟨x,hx⟩
  change f (WithLp.toLp 2 ((measurableEquivPiIoc (corner d))
    ((measurableEquivPiIoc (corner d)).symm z)).val) = _
  rw [MeasurableEquiv.apply_symm_apply]

private theorem mFourier_coe_phase (k : Fin d → ℤ) (x : Fin d → ℝ) :
    mFourier k (fun i => (x i : UnitAddCircle)) =
      phase (WithLp.toLp 2 (fun i => (k i : ℝ))) (WithLp.toLp 2 x) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one,
    phase, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast, Complex.ofReal_ofNat,
    Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  ring

private theorem mFourier_phase (k : Fin d → ℤ) (t : UnitAddTorus (Fin d)) :
    mFourier k t = phase (WithLp.toLp 2 (fun i => (k i : ℝ))) (rep t) := by
  let e := measurableEquivPiIoc (corner d)
  have he : mFourier k (e.symm (e t)) = mFourier k t := by rw [MeasurableEquiv.symm_apply_apply]
  exact he.symm.trans (mFourier_coe_phase k (e t).val)

private theorem mFourierCoeff_rep {u : UnitAddTorus (Fin d) → ℂ}
    (hu : u =ᵐ[volume] fun t => F (rep t))
    (sF : ∀ z, z ∉ closedBall (0 : Space d) (1/4) → F z = 0) (k : Fin d → ℤ) :
    mFourierCoeff u k = coef F (-k) := by
  rw [mFourierCoeff, coef]
  refine Eq.trans ?_ (integral_rep
    (fun z => phase (WithLp.toLp 2 (fun i => ((-k) i : ℝ))) z * F z)
    (fun z hz => by rw [sF z hz, mul_zero]))
  apply integral_congr_ae
  filter_upwards [hu] with t ht
  rw [ht, smul_eq_mul, mFourier_phase]

private theorem conj_mFourierCoeff {u : UnitAddTorus (Fin d) → ℂ}
    (hu : u =ᵐ[volume] fun t => conj (F (rep t)))
    (sF : ∀ z, z ∉ closedBall (0 : Space d) (1/4) → F z = 0) (k : Fin d → ℤ) :
    conj (mFourierCoeff u k) = coef F k := by
  rw [mFourierCoeff, ← integral_conj, coef]
  refine Eq.trans ?_ (integral_rep
    (fun z => phase (WithLp.toLp 2 (fun i => (k i : ℝ))) z * F z)
    (fun z hz => by rw [sF z hz, mul_zero]))
  apply integral_congr_ae
  filter_upwards [hu] with t ht
  simp only [ht, smul_eq_mul, map_mul, mFourier_neg, starRingEnd_self_apply, mFourier_phase]

/-- Bilinear Parseval, using the coefficient convention of the smoothing step. -/
theorem hasSum_prod_coef (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (sF : ∀ z, z ∉ closedBall (0 : Space d) (1/4) → F z = 0)
    (sG : ∀ z, z ∉ closedBall (0 : Space d) (1/4) → G z = 0) :
    HasSum (fun k => coef F k * coef G (-k)) (∫ z, F z * G z) := by
  have hf : MemLp (fun t => conj (F (rep t))) 2 volume := (rep_mem hF).star
  have hg := rep_mem hG
  let f := hf.toLp _
  let g := hg.toLp _
  have hfa : ⇑f =ᵐ[volume] fun t => conj (F (rep t)) := hf.coeFn_toLp
  have hga : ⇑g =ᵐ[volume] fun t => G (rep t) := hg.coeFn_toLp
  have he : (∫ t, conj (f t) * g t) = ∫ z, F z * G z := by
    refine Eq.trans ?_ (integral_rep (fun z => F z * G z) (fun z hz => by rw [sF z hz, zero_mul]))
    apply integral_congr_ae
    filter_upwards [hfa, hga] with t hft hgt
    simp only [hft, hgt, starRingEnd_self_apply]
  rw [← he]
  apply (hasSum_prod_mFourierCoeff f g).congr_fun
  intro k
  rw [conj_mFourierCoeff hfa sF, mFourierCoeff_rep hga sG]

/-- Squared Parseval on Euclidean space for functions supported inside the unit cube. -/
theorem hasSum_sq_coef (hF : MemLp F 2 volume)
    (sF : ∀ z, z ∉ closedBall (0 : Space d) (1/4) → F z = 0) :
    HasSum (fun k => ‖coef F k‖ ^ 2) (∫ z, ‖F z‖ ^ 2) := by
  have hf := rep_mem hF
  let f := hf.toLp _
  have hfa : ⇑f =ᵐ[volume] fun t => F (rep t) := hf.coeFn_toLp
  have he : (∫ t, ‖f t‖ ^ 2) = ∫ z, ‖F z‖ ^ 2 := by
    refine Eq.trans ?_ (integral_rep (fun z => ‖F z‖ ^ 2) (fun z hz => by simp [sF z hz]))
    apply integral_congr_ae
    filter_upwards [hfa] with t hft
    rw [hft]
  rw [← he]
  apply ((Equiv.neg (Fin d → ℤ)).hasSum_iff.mpr (hasSum_sq_mFourierCoeff f)).congr_fun
  intro k
  change ‖coef F k‖ ^ 2 = ‖mFourierCoeff (⇑f) (-k)‖ ^ 2
  rw [mFourierCoeff_rep hfa sF, neg_neg]

end Lorentz.Geom
