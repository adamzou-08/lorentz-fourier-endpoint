import PairTail
open Real
namespace Lorentz.Pair
noncomputable section

def iidConst (C : ℝ) : ℝ := 2048 * (C+1)

theorem iidConst_pos {C : ℝ} (h : 0 ≤ C) : 0 < iidConst C := by
  unfold iidConst
  positivity

theorem compare_samples {C H η L S Y m : ℝ}
    (hC : 0 ≤ C) (hH : 0 < H) (hp : 0 < η) (he : η ≤ 1/8)
    (hl : 1 ≤ L) (hm : 0 ≤ m)
    (hpair : S ≤ (1+η)/2*(S+Y) + C*H*L^2/η^3)
    (hghost : Y ≤ (1+η)*m + H/η) :
    S ≤ (1+8*η)*m + iidConst C * H * L^2 / (8*η)^3 := by
  let B := H*L^2/η^3
  have hL : 0 ≤ L := by linarith
  have hB : 0 ≤ B := by unfold B; positivity
  have hB1 : H/η ≤ B := by
    have hs : η^2 ≤ L^2 := pow_le_pow_left₀ hp.le (by linarith) 2
    unfold B
    calc
      _ = H*η^2/η^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hH.le) (by positivity)
  have hx : (1-η)*S ≤ (1+η)^2*m+2*B+2*C*B := by
    rw [show C*H*L^2/η^3 = C*B by unfold B; ring] at hpair
    have h₁ := mul_le_mul_of_nonneg_left hghost (show 0 ≤ 1+η by positivity)
    have h₂ : (1+η)*(H/η) ≤ 2*B :=
      mul_le_mul (by linarith) hB1 (by positivity) (by norm_num)
    linarith only [hpair,h₁,h₂]
  have hy : (1+η)^2 ≤ (1-η)*(1+8*η) := by nlinarith
  have hz : 2*B+2*C*B ≤ (1-η)*(4*(C+1)*B) := by
    have hu := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ (1-η)*4 by linarith)
      (show 0 ≤ (C+1)*B by positivity)
    linarith only [hu]
  rw [show iidConst C * H * L^2 / (8*η)^3 = 4*(C+1)*B by unfold iidConst B; ring]
  apply le_of_mul_le_mul_left _ (show 0 < 1-η by linarith)
  linarith only [hx,hz,mul_le_mul_of_nonneg_right hy hm]
end
end Lorentz.Pair
