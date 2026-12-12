import FrameBuild
import PairFourier
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
The exact same probability law supplies the modulation frame and rapidly
decaying Fourier transform. Squaring the norm preserves smoothness even at
the zero set of the complex-valued bump.
-/
noncomputable section
open MeasureTheory Lorentz.Pair
namespace Lorentz.Smooth
variable {d : ℕ}

theorem bumpLaw_decay (φ : SchwartzMap (Space d) ℂ)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (hn : (∫ z, ‖φ z‖ ^ 2) = 1) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : Space d,
      ‖freq (bumpLaw φ hn : Measure (Space d)) y‖ * (1 + ‖y‖)^m ≤ C := by
  let F := Complex.ofRealCLM ∘ (fun z => ‖φ z‖ ^ 2)
  have hF : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) (1/4)) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    simp [F, hs z hz]
  let G := hF.toSchwartzMap (Complex.ofRealCLM.contDiff.comp ((φ.smooth _).norm_sq ℝ))
  have he (y : Space d) :
      freq (bumpLaw φ hn : Measure (Space d)) y = ∫ z, phase y z * G z := by
    change (∫ z, phase y z ∂volume.withDensity (bumpDensity φ)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (bumpDensity_measurable φ.continuous) (bumpDensity_finite φ)]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    dsimp only
    rw [bumpDensity_real, Complex.real_smul, mul_comm]
    rfl
  simp_rw [he]
  exact phase_decay G m

theorem exists_decay_frames (d : ℕ) :
    ∃ (ν : ProbabilityMeasure (Space d)) (ψ : Mode d → Space d → ℂ),
      (ν : Measure (Space d)).support ⊆ Metric.closedBall 0 (1/2) ∧
      (∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ Frame ν b C ψ) ∧
      ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y : Space d,
        ‖freq (ν : Measure (Space d)) y‖ * (1 + ‖y‖)^m ≤ C := by
  obtain ⟨φ,hs,hn⟩ := Pair.exists_bump d
  exact ⟨bumpLaw φ hn, translatedMode φ, bumpLaw_support φ.continuous hn hs,
    all_frames_of_bump φ hs hn, bumpLaw_decay φ hs hn⟩

end Lorentz.Smooth
