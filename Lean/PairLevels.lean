import PairTail
open Finset Real
namespace Lorentz.Pair
noncomputable section

def mesh (τ : ℝ) (j : ℕ) := 1/(1+τ)^j
def gap (τ : ℝ) (j : ℕ) := (mesh τ j)^2 - (mesh τ (j+1))^2
def factor (τ : ℝ) := (1+τ)/(1-2*τ)

variable {τ : ℝ}

theorem mesh_pos (hτ : 0 < τ) (j : ℕ) : 0 < mesh τ j := by
  unfold mesh
  positivity

theorem mesh_le (hτ : 0 < τ) (j : ℕ) : mesh τ j ≤ 1 :=
  (div_le_one (by positivity : 0 < (1+τ)^j)).mpr (one_le_pow₀ (by linarith))

theorem mesh_step (hτ : 0 < τ) (j : ℕ) : mesh τ j = (1+τ)*mesh τ (j+1) := by
  unfold mesh
  rw [pow_succ]
  have h : 0 < 1+τ := by positivity
  field_simp

theorem mesh_anti (hτ : 0 < τ) (j : ℕ) : mesh τ (j+1) ≤ mesh τ j := by
  calc
   _ ≤ (1+τ)*mesh τ (j+1) := le_mul_of_one_le_left (mesh_pos hτ _).le (by linarith)
   _ = _ := (mesh_step hτ j).symm

theorem gap_bounds (hτ : 0 < τ) (ht : τ ≤ 1) (j : ℕ) :
    0 ≤ gap τ j ∧ gap τ j ≤ 3*τ*(mesh τ (j+1))^2 := by
  unfold gap
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (mesh_pos hτ _).le (mesh_anti hτ _) 2)
  · rw [mesh_step hτ j, mul_pow]
    have h : (1+τ)^2-1 ≤ 3*τ := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (mesh τ (j+1)))]

theorem layer_top (hτ : 0 < τ) (K : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖z‖^2 ≤ (mesh τ K)^2 +
      ∑ j ∈ range K, gap τ j * mark (mesh τ (j+1)) z := by
  let F (j : ℕ) := min (‖z‖^2) ((mesh τ j)^2)
  have hdiff (j : ℕ) :
      F j - F (j+1) ≤ gap τ j * mark (mesh τ (j+1)) z := by
    have hx := mesh_anti hτ j
    unfold F gap mark
    split
    next h =>
      rw [min_eq_right (pow_le_pow_left₀ (mesh_pos hτ _).le h.le 2), mul_one]
      exact sub_le_sub (min_le_right _ _) le_rfl
    next h =>
      have h1 := le_of_not_gt h
      rw [min_eq_left (pow_le_pow_left₀ (norm_nonneg _) (h1.trans hx) 2),
          min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h1 2), sub_self, mul_zero]
  have hs := sum_le_sum (s := range K) (fun j _ => hdiff j)
  rw [sum_range_sub'] at hs
  have hz0 : F 0 = ‖z‖^2 := by
    unfold F
    apply min_eq_left
    simpa [mesh] using (pow_le_pow_left₀ (norm_nonneg z) hz 2)
  rw [hz0] at hs
  linarith only [hs, show F K ≤ (mesh τ K)^2 from min_le_right _ _]

theorem layer_bottom (hτ : 0 < τ) (ht : τ < 1/2) (K : ℕ) (z : ℂ) :
    ∑ j ∈ range K, gap τ j * mark ((1-2*τ)*mesh τ (j+1)) z ≤
      factor τ ^ 2 * ‖z‖^2 := by
  let b := factor τ * ‖z‖
  let F (j : ℕ) := min (b^2) ((mesh τ j)^2)
  have hdiff (j : ℕ) :
      gap τ j * mark ((1-2*τ)*mesh τ (j+1)) z ≤ F j - F (j+1) := by
    have hx := mesh_anti hτ j
    unfold F gap mark
    split
    next h =>
      have hp : 0 < 1 - 2*τ := by linarith
      have hb : mesh τ j ≤ b := by
        rw [mesh_step hτ j]
        unfold b factor
        rw [div_mul_eq_mul_div, le_div_iff₀ hp]
        linarith only [mul_le_mul_of_nonneg_left h.le (show 0 ≤ 1+τ by positivity)]
      rw [min_eq_right (pow_le_pow_left₀ (mesh_pos hτ _).le hb 2),
          min_eq_right (pow_le_pow_left₀ (mesh_pos hτ _).le (hx.trans hb) 2), mul_one]
    next h =>
      rw [mul_zero]
      exact sub_nonneg.mpr (min_le_min le_rfl
        (pow_le_pow_left₀ (mesh_pos hτ _).le hx 2))
  have hs := sum_le_sum (s := range K) (fun j _ => hdiff j)
  rw [sum_range_sub'] at hs
  have h0 : 0 ≤ F K := le_min (sq_nonneg _) (sq_nonneg _)
  have h1 : F 0 ≤ b^2 := min_le_left _ _
  rw [show b^2 = factor τ ^ 2 * ‖z‖^2 by exact mul_pow _ _ _] at h1
  linarith only [hs,h0,h1]

end
end Lorentz.Pair
