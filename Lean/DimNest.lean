import DimDyadic
import WeakExtension

/-!
# Nesting of the sampled supports

At step j the new support is contained in the union of radius
2^{-(j+1)}/2 balls around selected points of the previous support.
We retain the unused tail of the geometric series in the induction.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

noncomputable section

namespace Lorentz.Geom

theorem radius_succ (j : ℕ) : radius (j+1) = radius j / 2 := by
  rw [radius, radius, pow_succ]
  ring

variable {d : ℕ}
  (ν : ℕ → ProbabilityMeasure (Space d)) (s : ℕ → Finset (Space d))
  (hs : ∀ j, (↑(s j) : Set (Space d)) ⊆ (ν j : Measure (Space d)).support)
  (ht : ∀ j, (ν (j+1) : Measure (Space d)).support ⊆
    ⋃ x ∈ s j, closedBall x (radius (j+1) / 2))

include hs ht in
/-- The finite-depth estimate before replacing the geometric sum by its limit. -/
theorem support_nested_finite {j m : ℕ} (hm : j+1 ≤ m) :
    (ν m : Measure (Space d)).support ⊆
      ⋃ x ∈ s j, closedBall x (radius (j+1) - radius (m+1)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine (ht j).trans (Set.iUnion₂_mono fun x _ => closedBall_subset_closedBall ?_)
    rw [radius_succ (j+1)]
    linarith
  | succ n _ ih =>
    intro z hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (ht n hz)
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ih (hs n hy))
    refine Set.mem_iUnion₂.mpr ⟨x, hx, mem_closedBall.mpr ?_⟩
    have ha := mem_closedBall.mp hzy
    have hb := mem_closedBall.mp hyx
    refine (dist_triangle z y x).trans ?_
    rw [radius_succ (n+1)]
    linarith

include hs ht in
theorem support_nested {j m : ℕ} (hm : j+1 ≤ m) :
    (ν m : Measure (Space d)).support ⊆
      ⋃ x ∈ s j, closedBall x (radius (j+1)) :=
  (support_nested_finite ν s hs ht hm).trans
    (Set.iUnion₂_mono fun _ _ => closedBall_subset_closedBall
      (sub_le_self _ (radius_pos _).le))

include hs ht in
/-- A fixed compact ball containing every stage. -/
theorem support_bounded (h0 : (ν 0 : Measure (Space d)).support ⊆ closedBall 0 1) (m : ℕ) :
    (ν m : Measure (Space d)).support ⊆ closedBall 0 2 := by
  cases m with
  | zero => exact h0.trans (closedBall_subset_closedBall (by norm_num))
  | succ n =>
    intro z hz
    obtain ⟨x, hx, hz'⟩ := Set.mem_iUnion₂.mp
      (support_nested ν s hs ht (j := 0) (m := n+1) (Nat.succ_le_succ (Nat.zero_le _)) hz)
    have ha := mem_closedBall.mp hz'
    have hb := mem_closedBall.mp (h0 (hs 0 hx))
    refine mem_closedBall.mpr ((dist_triangle z x 0).trans ?_)
    norm_num [radius] at ha
    linarith

end Lorentz.Geom
