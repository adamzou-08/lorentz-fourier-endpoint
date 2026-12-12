import WeakExtension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! A compactly supported unit L² bump and a uniform seminorm bound for its
positive-sign Fourier integral, using the same phase as the extension. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory
open scoped FourierTransform

theorem exists_bump (d : ℕ) :
    ∃ ψ : SchwartzMap (Space d) ℂ, (∀ z, 1/4 < ‖z‖ → ψ z = 0) ∧
      (∫ z, ‖ψ z‖ ^ (2:ℕ)) = 1 := by
  let b : ContDiffBump (0 : Space d) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have hcomp : HasCompactSupport (Complex.ofRealCLM ∘ b) := b.hasCompactSupport.comp_left rfl
  let g := hcomp.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hg (z : Space d) : g z = (b z : ℂ) := rfl
  have hg₀ : g 0 = 1 := by
    rw [hg,b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    simp
  let I := ∫ z, ‖g z‖ ^ (2:ℕ)
  have hI : 0 < I := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    · exact g.continuous.norm.pow 2
    · have hs : HasCompactSupport (g : Space d → ℂ) := hcomp
      simp_rw [sq]
      exact (hs.norm.mul_left (f := fun z => ‖g z‖))
    · exact fun z => sq_nonneg _
    · simp [hg₀]
  let c := (Real.sqrt I)⁻¹
  refine ⟨c • g, ?_, ?_⟩
  · intro z hz
    have hz' : b.rOut ≤ dist z 0 := by rw [dist_zero_right]; exact hz.le
    change c • g z = 0
    rw [hg, b.zero_of_le_dist hz', Complex.ofReal_zero, smul_zero]
  · change (∫ z, ‖c • g z‖ ^ (2:ℕ)) = 1
    simp_rw [norm_smul, mul_pow]
    rw [integral_const_mul, Real.norm_eq_abs, sq_abs]
    change c^2 * I = 1
    rw [show c^2 = I⁻¹ by unfold c; rw [inv_pow, Real.sq_sqrt hI.le], inv_mul_cancel₀ hI.ne']

theorem phase_inv {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (y : Space d) :
    (∫ z, phase y z * ψ z) = (𝓕⁻ ψ) y := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [phase, smul_eq_mul, real_inner_comm y]

theorem phase_decay {d : ℕ} (ψ : SchwartzMap (Space d) ℂ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Space d, ‖∫ z, phase y z * ψ z‖ * (1 + ‖y‖) ^ m ≤ C := by
  let C := 2 ^ m * (Finset.Iic (m, 0)).sup
    (fun p : ℕ × ℕ => SchwartzMap.seminorm ℝ p.1 p.2) (𝓕⁻ ψ)
  refine ⟨|C| + 1, by positivity, fun y => ?_⟩
  rw [phase_inv, mul_comm]
  refine le_trans ?_ ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  simpa only [norm_iteratedFDeriv_zero, C] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m,0))
      (le_refl m) (le_refl 0) (𝓕⁻ ψ) y

#print axioms exists_bump
#print axioms phase_decay
end
end Lorentz.Pair
