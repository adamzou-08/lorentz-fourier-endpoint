import FrameDensity
import SmoothFrame
import DimParseval
import PairBump

/-!
Build the single smoothing law and its complete family of translated modes.
The positive-sign Fourier convention gives opposite lattice indices for the
two factors. The family has unit mass and all polynomial decay orders.
-/
noncomputable section
open MeasureTheory Lorentz.Geom
open scoped InnerProductSpace
namespace Lorentz.Smooth
variable {d : ℕ} {φ : Space d → ℂ}

def translatedMode (φ : Space d → ℂ) (i : Mode d) (x : Space d) : ℂ :=
  coef (modulation φ x) (-i)

def latticeVec (i : Mode d) : Space d := WithLp.toLp 2 (fun j => (i j : ℝ))

lemma translatedMode_shift (φ : Space d → ℂ) (i : Mode d) (x : Space d) :
    translatedMode φ i x = ∫ z, phase (x - latticeVec i) z * φ z := by
  have hneg : latticeVec (-i) = -latticeVec i := by
    ext j
    simp [latticeVec]
  change (∫ z, phase (latticeVec (-i)) z * (phase x z * φ z)) = _
  rw [hneg]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  dsimp only
  rw [← mul_assoc, mul_comm (phase (-latticeVec i) z)]
  unfold phase
  rw [← Complex.exp_add, inner_sub_left, inner_neg_left]
  congr 2
  push_cast
  ring

private lemma radius_le_shift (i : Mode d) (x : Space d) :
    radius x.ofLp i ≤ ‖x - latticeVec i‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  exact PiLp.norm_apply_le (x - latticeVec i) j

lemma translatedMode_mass (hc : Continuous φ) (hn : (∫ z, ‖φ z‖ ^ 2) = 1)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (x : Space d) :
    HasSum (fun i => ‖translatedMode φ i x‖^2) 1 := by
  have h := hasSum_sq_coef (modulation_mem hc hn x) (modulation_support hs x)
  simp_rw [modulation_norm, hn] at h
  exact (Equiv.neg (Mode d)).hasSum_iff.mpr h

lemma translatedMode_expand (hc : Continuous φ) (hn : (∫ z, ‖φ z‖ ^ 2) = 1)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (g : Space d → ℂ)
    (hg : MemLp g 2 (bumpLaw φ hn : Measure (Space d))) :
    ∃ c : Mode d → ℂ,
      HasSum (fun i => ‖c i‖^2) (∫ z, ‖g z‖^2 ∂(bumpLaw φ hn : Measure (Space d))) ∧
      ∀ x, HasSum (fun i => translatedMode φ i x * c i)
        (∫ z, phase x z * g z ∂(bumpLaw φ hn : Measure (Space d))) := by
  obtain ⟨F,hF,sF,hsize,hprod⟩ := exists_lift_bumpLaw hc hn hs g hg
  refine ⟨coef F, ?_, ?_⟩
  · rw [← hsize]
    exact hasSum_sq_coef hF sF
  · intro x
    rw [← hprod x]
    refine (hasSum_prod_coef hF (modulation_mem hc hn x) sF
      (modulation_support hs x)).congr_fun ?_
    exact fun _ => mul_comm _ _

theorem all_frames_of_bump (φ : SchwartzMap (Space d) ℂ)
    (hs : ∀ z, 1/4 < ‖z‖ → φ z = 0) (hn : (∫ z, ‖φ z‖ ^ 2) = 1) :
    ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ Frame (bumpLaw φ hn) b C (translatedMode φ) := by
  have hc : Continuous (φ : Space d → ℂ) := φ.continuous
  intro b
  obtain ⟨C,hC,hdec⟩ := Pair.phase_decay φ b
  refine ⟨C,hC, translatedMode_mass hc hn hs, ?_, translatedMode_expand hc hn hs⟩
  intro i x
  rw [translatedMode_shift]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg zero_le_one (radius_nonneg _ _))
      (add_le_add le_rfl (radius_le_shift i x)) b) (norm_nonneg _)) ?_
  exact hdec (x - latticeVec i)

/-- One law and one mode family work for every integer decay order. -/
theorem exists_all_frames (d : ℕ) :
    ∃ (ν : ProbabilityMeasure (Space d)) (ψ : Mode d → Space d → ℂ),
      (ν : Measure (Space d)).support ⊆ Metric.closedBall 0 (1/2) ∧
      ∀ b : ℕ, ∃ C : ℝ, 0 < C ∧ Frame ν b C ψ := by
  obtain ⟨φ,hs,hn⟩ := Pair.exists_bump d
  exact ⟨bumpLaw φ hn, translatedMode φ, bumpLaw_support φ.continuous hn hs,
    all_frames_of_bump φ hs hn⟩

theorem exists_frame (d b : ℕ) :
    ∃ (ν : ProbabilityMeasure (Space d)) (C : ℝ) (ψ : Mode d → Space d → ℂ),
      (ν : Measure (Space d)).support ⊆ Metric.closedBall 0 (1/2) ∧
      0 < C ∧ Frame ν b C ψ := by
  obtain ⟨ν,ψ,hs,h⟩ := exists_all_frames d
  obtain ⟨C,hC,hf⟩ := h b
  exact ⟨ν,C,ψ,hs,hC,hf⟩

end Lorentz.Smooth
