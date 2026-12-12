import GreedLStep
import EntropyBound

/-! Uniform nets for evaluations of the complex dual unit ball.
The dictionary is finite, may repeat vectors, and need not be orthogonal.
The constant in the entropy bound is independent of the ambient space. -/

noncomputable section
namespace Lorentz.Net
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {C u : ℝ} {m n : ℕ}

/-- All simultaneous evaluations, in the original order of the dictionary. -/
def evalSet (v : ι → E) : Set (ι → ℂ) :=
  {z | ∃ ℓ : E →L[ℂ] ℂ, ‖ℓ‖ ≤ 1 ∧ z = fun i => ℓ (v i)}

theorem eval_bound {v : ι → E} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∀ z ∈ evalSet v, ∀ i, ‖z i‖ ≤ 1 := by
  rintro z ⟨ℓ,hℓ,rfl⟩ i
  refine (ℓ.le_opNorm (v i)).trans ?_
  simpa only [one_mul] using mul_le_mul hℓ (hv i) (norm_nonneg _) zero_le_one

/-- The original finite-alphabet argument gives intrinsic centers, with the
target cardinality even for radii larger than one. -/
theorem fin_net (hs : Smooth E C) (hc : 0 ≤ C) (hm : 0 < m)
    (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hu : 0 < u) :
    ∃ T : Finset (Fin m → ℂ), T.Nonempty ∧ (↑T : Set (Fin m → ℂ)) ⊆ evalSet v ∧
    Real.log (T.card : ℝ) ≤ 192 * (C + 1) * (1 / u) ^ 2 * Real.log (2 * (m : ℝ)) ∧
    ∀ z ∈ evalSet v, ∃ w ∈ T, ∀ i, ‖z i - w i‖ ≤ u := by
  let ρ := 1 / (8 * (C + 1))
  have hp : 0 < C + 1 := by positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hbρ : 2 * 1 * ρ ≤ 1 := by
    unfold ρ
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hcρ : C * ρ ≤ 1 / 8 := by
    unfold ρ
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let B : Set (E →L[ℂ] ℂ) := {ℓ | ‖ℓ‖ ≤ 1}
  let z : (E →L[ℂ] ℂ) → Fin m → ℂ := fun ℓ i => ℓ (v i)
  let D : E → Fin m → ℂ := fun g => z (J g)
  let a : ℝ → Fin m × Fin 4 → E := fun y ij => update (v ij.1) ij.2 y
  have hB : B.Nonempty := ⟨0, by simp [B]⟩
  have hr (ℓ : E →L[ℂ] ℂ) (hℓ : ℓ ∈ B) : dist (z ℓ) (D 0) ≤ 1 * 1 := by
    rw [dist_eq_norm, mul_one]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    simpa [z, D] using eval_bound hv (z ℓ) ⟨ℓ,hℓ,rfl⟩ i
  have hstart (ℓ : E →L[ℂ] ℂ) (_ : ℓ ∈ B) : potential ℓ 0 ≤ 0 := by simp
  have hlow (ℓ : E →L[ℂ] ℂ) (hℓ : ℓ ∈ B) (g : E) : -1 ≤ potential ℓ g :=
    (by norm_num : (-1:ℝ) ≤ -(1/2)).trans (potential_min hℓ g)
  have hquad (ℓ : E →L[ℂ] ℂ) (_ : ℓ ∈ B) (g : E) (_ : potential ℓ g ≤ 0)
      (ij : Fin m × Fin 4) (y : ℝ) (hy : 0 ≤ y) (_ : y ≤ 1) :
      potential ℓ (g + a y ij) ≤ potential ℓ g +
        y * (DJR.Greedy.slope ((z ℓ - D g) ij.1) ij.2 / 1) + C * y ^ 2 := by
    rw [div_one]
    exact potential_step hs hc ℓ g (v ij.1) (hv _) ij.2 y hy
  obtain ⟨T,hT,ht,_,_,hlog,hcov⟩ := DJR.Greedy.joint_entropy hm B hB z a D potential
    hu zero_lt_one hρ hbρ hcρ hr hstart hlow hquad
  have hconst : 24 / ρ = 192 * (C + 1) := by
    unfold ρ
    field_simp
    ring
  rw [hconst] at hlog
  refine ⟨T,hT,?_,hlog,?_⟩
  · intro w hw
    obtain ⟨ℓ,hℓ,rfl⟩ := ht hw
    exact ⟨ℓ,hℓ,rfl⟩
  · rintro w ⟨ℓ,hℓ,rfl⟩
    obtain ⟨a',ha',hd⟩ := hcov ℓ hℓ
    rw [dist_eq_norm] at hd
    exact ⟨a',ha',(pi_norm_le_iff_of_nonneg hu.le).mp hd⟩

/-- Equation (10), in arbitrary finite labels and in pointwise coordinates. -/
theorem net [Fintype ι] (hs : Smooth E C) (hc : 0 ≤ C) (hm : 0 < Fintype.card ι)
    (v : ι → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hu : 0 < u) :
    ∃ T : Finset (ι → ℂ),
    (T.card:ℝ) ≤ Real.exp (192 * (C + 1) *
      (1 + Real.log (Fintype.card ι : ℝ)) / u ^ 2) ∧
    ∀ z ∈ evalSet v, ∃ w ∈ T, ∀ i, ‖z i - w i‖ ≤ u := by
  let e := Fintype.equivFin ι
  obtain ⟨S,hS,_,hlog,hcov⟩ := fin_net hs hc hm (v ∘ e.symm) (fun i => hv _) hu
  let f : (Fin (Fintype.card ι) → ℂ) → ι → ℂ := fun w i => w (e i)
  refine ⟨S.image f, ?_, ?_⟩
  · have hm' : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast hm
    have hS' : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
    refine (Nat.cast_le.mpr (Finset.card_image_le (s := S) (f := f))).trans ?_
    apply (Real.log_le_iff_le_exp hS').mp
    refine hlog.trans ?_
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hm'.ne']
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have ht : Real.log 2 ≤ 1 := by linarith
    refine (mul_le_mul_of_nonneg_left
      (add_le_add_left ht (Real.log (Fintype.card ι : ℝ))) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · rintro z ⟨ℓ,hℓ,rfl⟩
    obtain ⟨w,hw,hn⟩ := hcov (fun i => ℓ ((v ∘ e.symm) i)) ⟨ℓ,hℓ,rfl⟩
    refine ⟨f w, Finset.mem_image.mpr ⟨w,hw,rfl⟩, ?_⟩
    intro i
    simpa [Function.comp_apply, f] using hn (e i)

/-- The paired-sample net interface. The constant is 192 * (C + 1). -/
theorem paired_net (hs : Smooth E C) (hc : 0 ≤ C) (hn : 0 < n)
    (v : Fin n × Bool → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∀ radius ∈ Set.Ioc (0:ℝ) 1, ∃ T : Finset (Fin n × Bool → ℂ),
    (T.card:ℝ) ≤ Real.exp (192 * (C + 1) * (1 + Real.log (2 * n)) / radius ^ 2) ∧
    ∀ z ∈ evalSet v, ∃ w ∈ T, ∀ i, ‖z i - w i‖ ≤ radius := by
  intro radius hr
  have hn' : 0 < Fintype.card (Fin n × Bool) := by
    simp [Fintype.card_prod, hn]
  have he := net hs hc hn' v hv hr.1
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm (n : ℝ) 2] using he

#print axioms net
#print axioms paired_net
end Lorentz.Net
