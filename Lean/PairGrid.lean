import WeakExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! An explicit Euclidean grid and a phase Lipschitz bound. -/
namespace Lorentz.Pair
noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
variable {d : ℕ}

theorem frequency_grid {R e : ℝ} (hR : 0 < R) (he : 0 < e) (d : ℕ) :
    ∃ T : Finset (Space d), (T.card:ℝ) ≤ (2*R/e+1)^d ∧
      ∀ x : Space d, ‖x‖ ≤ R → ∃ y ∈ T, ‖x-y‖ ≤ (d+1:ℝ)*e := by
  classical
  let K := ⌊2*R/e⌋₊+1
  let pt (v : Fin d → Fin K) : Space d :=
    WithLp.toLp 2 (fun i => ((v i).val:ℝ)*e-R)
  refine ⟨univ.image pt, ?_, ?_⟩
  · have hk : (K:ℝ) ≤ 2*R/e+1 := by
      unfold K
      push_cast
      exact add_le_add (Nat.floor_le (by positivity)) le_rfl
    have ha := card_image_le (s := (univ : Finset (Fin d → Fin K))) (f := pt)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at ha
    refine (Nat.cast_le.mpr ha).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hk _
  · intro x hx
    have hb (i : Fin d) : |x i| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans hx
    have hf (i : Fin d) : ⌊(x i+R)/e⌋₊ < K :=
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (hb i)).2]) he.le))
    let v : Fin d → Fin K := fun i => ⟨_, hf i⟩
    refine ⟨pt v, mem_image.mpr ⟨v,mem_univ _,rfl⟩,?_⟩
    have hc (i : Fin d) : |(x-pt v) i| ≤ e := by
      have hp : 0 ≤ (x i+R)/e :=
        div_nonneg (by linarith [(abs_le.mp (hb i)).1]) he.le
      have h1 := (le_div_iff₀ he).mp (Nat.floor_le hp)
      have h2 := (div_lt_iff₀ he).mp (Nat.lt_floor_add_one ((x i+R)/e))
      change |x i - ((⌊(x i+R)/e⌋₊:ℝ)*e-R)| ≤ e
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ((d:ℝ)+1)*e),
      EuclideanSpace.real_norm_sq_eq]
    have hs := sum_le_sum (s := univ) fun i _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
    simp only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    rw [mul_pow]
    exact hs.trans (mul_le_mul_of_nonneg_right (by nlinarith : (d:ℝ) ≤ (d+1:ℝ)^2) (sq_nonneg _))

theorem phase_diff (x y ξ : Space d) :
    ‖phase x ξ - phase y ξ‖ ≤ 2*π*‖x-y‖*‖ξ‖ := by
  have he : phase (x-y) ξ * phase y ξ = phase x ξ := by
    unfold phase
    rw [← Complex.exp_add, inner_sub_left, mul_sub, Complex.ofReal_sub, sub_mul,
      sub_add_cancel]
  rw [← he, ← sub_one_mul, norm_mul, norm_phase, mul_one]
  unfold phase
  rw [mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*π), mul_assoc (2*π)]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)

end
end Lorentz.Pair
