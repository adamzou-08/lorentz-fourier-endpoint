import SmoothSeries

/-!
The smoothing inequality on arbitrary finite output windows.  S denotes the
**square** of the local output norm. The property used is the weighted
finite-family form of (4), with a predicate for analytic side conditions
(e.g. MemLp on the output cube). The number of Fourier modes is unrestricted.
-/
noncomputable section
open Finset Filter
namespace Lorentz.Smooth

variable {X : Type*} {ι κ : Type}

/-- Weighted finite-family square domination. The index type is independent
of the underlying physical space. -/
def SquareControl (Good : (X → ℂ) → Prop) (S : (X → ℂ) → ℝ) : Prop :=
  ∀ {I : Type} (s : Finset I) (b : I → ℝ) (g : I → X → ℂ) (f : X → ℂ),
    (∀ i ∈ s, 0 ≤ b i) → Good f → (∀ i ∈ s, Good (g i)) →
    (∀ x, ‖f x‖ ^ 2 ≤ ∑ i ∈ s, b i * ‖g i x‖ ^ 2) →
    S f ≤ ∑ i ∈ s, b i * S (g i)

variable {Good : (X → ℂ) → Prop} {S : (X → ℂ) → ℝ}

/-- Add a uniform squared residual to the finite family. -/
theorem SquareControl.remainder (hc : SquareControl Good S)
    (s : Finset ι) (b : ι → ℝ) (g : ι → X → ℂ) (f : X → ℂ) (a : ℝ)
    (ha : 0 ≤ a) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h1 : Good (fun _ => 1)) (hf : Good f) (hg : ∀ i ∈ s, Good (g i))
    (h : ∀ x, ‖f x‖ ^ 2 ≤ a + ∑ i ∈ s, b i * ‖g i x‖ ^ 2) :
    S f ≤ a * S (fun _ => 1) + ∑ i ∈ s, b i * S (g i) := by
  classical
  let z : Finset (Option ι) := insert none (s.map Function.Embedding.some)
  let B : Option ι → ℝ := fun i => i.elim a b
  let G : Option ι → X → ℂ := fun i => i.elim (fun _ => 1) g
  have hB : ∀ i ∈ z, 0 ≤ B i := by
    intro i hi
    cases i with
    | none => exact ha
    | some i =>
      exact hb i (by simpa [z] using hi)
  have hG : ∀ i ∈ z, Good (G i) := by
    intro i hi
    cases i with
    | none => exact h1
    | some i => exact hg i (by simpa [z] using hi)
  have h0 : (none : Option ι) ∉ s.map Function.Embedding.some := by simp
  have hF (x : X) : ‖f x‖ ^ 2 ≤ ∑ i ∈ z, B i * ‖G i x‖ ^ 2 := by
    simpa [z, Finset.sum_insert h0, Finset.sum_map, B, G] using h x
  simpa [z, Finset.sum_insert h0, Finset.sum_map, B, G] using hc z B G f hB hf hG hF

/-- Charge the central tile at most once and the remaining tiles to δ. -/
theorem central_tile [DecidableEq κ] {B : κ → ℝ} (o : κ)
    (hc : B o = 1) {δ : ℝ}
    (ht : ∀ t : Finset κ, o ∉ t → ∑ m ∈ t, B m ≤ δ)
    (t : Finset κ) : ∑ m ∈ t, B m ≤ 1 + δ := by
  by_cases h : o ∈ t
  · rw [← Finset.sum_erase_add t B h, hc, add_comm]
    exact add_le_add_right (ht (t.erase o) (Finset.notMem_erase _ _)) 1
  · exact (ht t h).trans (by linarith)

/-- The mode restricted to the physical tile with label m. -/
def onTile [DecidableEq κ] (tile : ι → X → κ) (f : ι → X → ℂ)
    (i : ι) (m : κ) (x : X) : ℂ := if m = tile i x then f i x else 0

theorem onTile_sum [DecidableEq κ] (tile : ι → X → κ) (f : ι → X → ℂ)
    (i : ι) (x : X) (B : κ → ℝ) (t : Finset κ) (ht : tile i x ∈ t) :
    ∑ m ∈ t, B m * ‖onTile tile f i m x‖ ^ 2 =
      B (tile i x) * ‖f i x‖ ^ 2 := by
  rw [Finset.sum_eq_single_of_mem (tile i x) ht]
  · simp [onTile]
  · intro m _ hm
    simp [onTile, hm]

/-- Restricted mode contributions for a finite family of Fourier modes.
The domain X is one finite observation window. The local bound only tests
one tile of one mode at a time. -/
theorem tile_estimate [DecidableEq κ]
    (hc : SquareControl Good S)
    {tile : ι → X → κ} {f : ι → X → ℂ} {F : X → ℂ}
    {B : κ → ℝ} {q : ι → ℝ} {A D K a : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hB : ∀ m, 0 ≤ B m) (hb : ∀ t : Finset κ, ∑ m ∈ t, B m ≤ D)
    (hq : ∀ i, 0 ≤ q i)
    (htile : ∀ i, ∃ t : Finset κ, ∀ x, tile i x ∈ t)
    (h1 : Good (fun _ => 1)) (hF : Good F)
    (hG : ∀ i m, Good (onTile tile f i m))
    (hlocal : ∀ i m, S (onTile tile f i m) ≤ K * q i)
    (s : Finset ι)
    (h : ∀ x, ‖F x‖ ^ 2 ≤ A * (a + ∑ i ∈ s, B (tile i x) * ‖f i x‖ ^ 2)) :
    S F ≤ A * a * S (fun _ => 1) + A * D * K * ∑ i ∈ s, q i := by
  classical
  choose tiles htiles using htile
  let t := s.biUnion tiles
  let b : ι × κ → ℝ := fun z => A * B z.2
  let g : ι × κ → X → ℂ := fun z => onTile tile f z.1 z.2
  have hpoint (x : X) :
      ‖F x‖ ^ 2 ≤ A * a + ∑ z ∈ s ×ˢ t, b z * ‖g z x‖ ^ 2 := by
    refine (h x).trans_eq ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hx : tile i x ∈ t := Finset.mem_biUnion.mpr ⟨i, hi, htiles i x⟩
    rw [← onTile_sum tile f i x B t hx, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => (mul_assoc A (B m) _).symm)
  refine (hc.remainder (s ×ˢ t) b g F (A * a) (mul_nonneg hA ha)
    (fun z _ => mul_nonneg hA (hB z.2)) h1 hF (fun z _ => hG z.1 z.2) hpoint).trans ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro i _
  calc
    ∑ m ∈ t, b (i,m) * S (g (i,m)) ≤ ∑ m ∈ t, A * B m * (K * q i) :=
      Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_left (hlocal i m) (mul_nonneg hA (hB m))
    _ = A * (∑ m ∈ t, B m) * (K * q i) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ A * D * (K * q i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb t) hA) (mul_nonneg hK (hq i))
    _ = A * D * K * q i := (mul_assoc _ _ _).symm

/-- Abstract (14) on an arbitrary observation window with the same
multiplicative constant on every window. K and E are already squared quantities.
η is the excess over the Parseval identity, δ the sum of the outer tile weights.
The Fourier identity hF is the input from smoothing; the series converges
absolutely by absolute_modes. -/
theorem smooth_window [DecidableEq κ]
    (hc : SquareControl Good S)
    {tile : ι → X → κ} {f ψ : ι → X → ℂ} {F : X → ℂ}
    {B : κ → ℝ} {w : ι → X → ℝ} {q : ι → ℝ}
    {η δ K E : ℝ} (o : κ)
    (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hB : ∀ m, 0 ≤ B m) (h0 : B o = 1)
    (hb : ∀ t : Finset κ, o ∉ t → ∑ m ∈ t, B m ≤ δ)
    (hcov : ∀ i, ∃ t : Finset κ, ∀ x, tile i x ∈ t)
    (hw : ∀ i x, 0 < w i x) (hw1 : ∀ i x, w i x ≤ 1)
    (hwB : ∀ i x, w i x ≤ B (tile i x))
    (h1 : Good (fun _ => 1)) (hgood : Good F)
    (hG : ∀ i m, Good (onTile tile f i m))
    (hlocal : ∀ i m, S (onTile tile f i m) ≤ K * q i)
    (hq0 : ∀ i, 0 ≤ q i)
    (hq : HasSum q E) (hf : ∀ i x, ‖f i x‖ ^ 2 ≤ q i)
    (hp : ∀ x, HasSum (fun i => ‖ψ i x‖ ^ 2) 1)
    (htail : ∀ x (s : Finset ι),
      ∑ i ∈ s, (‖ψ i x‖ ^ 2 / w i x - ‖ψ i x‖ ^ 2) ≤ η)
    (hF : ∀ x, F x = ∑' i, ψ i x * f i x) :
    S F ≤ (1 + η) * (1 + δ) * K * E := by
  have he (s : Finset ι) : ∑ i ∈ s, q i ≤ E := by
    simpa only [hq.tsum_eq] using hq.summable.sum_le_tsum s (fun i _ => hq0 i)
  have hfinite (s : Finset ι) :
      S F ≤ (1 + η) * (E - ∑ i ∈ s, q i) * S (fun _ => 1) +
        (1 + η) * (1 + δ) * K * ∑ i ∈ s, q i := by
    refine tile_estimate hc (by positivity) (sub_nonneg.mpr (he s)) hK hB
      (central_tile o h0 hb) hq0 hcov h1 hgood hG hlocal s ?_
    intro x
    rw [hF x]
    refine (modes_with_remainder hη (fun i => hw i x) (fun i => hw1 i x)
      (hp x) (htail x) hq (fun i => hf i x) s).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hwB i x) (sq_nonneg _))) (by positivity)
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, q i) atTop (nhds E) := hq
  have hlim := (((tendsto_const_nhds (x := E)).sub ht).const_mul (1+η)).mul_const
    (S (fun _ => 1))
  have result := ge_of_tendsto (hlim.add (ht.const_mul ((1+η)*(1+δ)*K)))
    (Filter.Eventually.of_forall hfinite)
  simpa using result

end Lorentz.Smooth
