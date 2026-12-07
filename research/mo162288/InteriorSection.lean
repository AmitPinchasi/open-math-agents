import BoundarySupport

/-!
# Interior points for a positive cone section

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open scoped BigOperators
open Set
open MO162288Boundary MO162288Facet MO162288Support

namespace MO162288Interior

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem positive_on_generated (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) {v : E}
    (hv : Generated x v) (hvne : v ≠ 0) : 0 < inner ℝ u v := by
  obtain ⟨c, hc, rfl⟩ := hv
  rw [inner_sum]
  simp only [inner_smul_right]
  have hn : ∀ i, 0 ≤ c i * inner ℝ u (x i) :=
    fun i => mul_nonneg (hc i) (hp i).le
  have hs : 0 ≤ ∑ i, c i * inner ℝ u (x i) :=
    Finset.sum_nonneg fun i _ => hn i
  apply lt_of_le_of_ne hs
  intro heq
  have hz : ∀ i, c i = 0 := by
    intro i
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
      heq.symm i (Finset.mem_univ i)
    exact (mul_eq_zero.mp ht).resolve_right (ne_of_gt (hp i))
  apply hvne
  simp [hz]

theorem smul_interior_generated (x : ι → E) {v : E}
    (hv : v ∈ interior {v | Generated x v}) {a : ℝ} (ha : 0 < a) :
    a • v ∈ interior {v | Generated x v} := by
  have hm : Set.MapsTo (fun v : E => a • v) {v | Generated x v}
      {v | Generated x v} := fun _ hw => generated_smul x hw ha.le
  exact (isOpenMap_smul₀ (ne_of_gt ha)).mapsTo_interior hm hv

theorem exists_interior_outside (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (S : Submodule ℝ E) (hS : S ≠ ⊤) :
    ∃ v : E, v ∈ interior {v | Generated x v} ∧ v ∉ S := by
  have hne := generated_interior_nonempty x hspan
  by_contra hno
  have hsub : interior {v | Generated x v} ⊆ S := by
    intro v hv
    by_contra hvS
    exact hno ⟨v, hv, hvS⟩
  have hsubi : interior {v | Generated x v} ⊆ interior (S : Set E) := by
    simpa only [interior_interior] using interior_mono hsub
  exact hS (S.eq_top_of_nonempty_interior' (hne.mono hsubi))

/-- A positive hyperplane section meets the interior away from every proper
linear subspace. This lets us select a genuine two-dimensional section
through any two distinct normalized extreme rays. -/
theorem exists_normalized_interior_outside (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i))
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (S : Submodule ℝ E) (hS : S ≠ ⊤) :
    ∃ v : E, v ∈ interior {v | Generated x v} ∧
      inner ℝ u v = 1 ∧ v ∉ S := by
  obtain ⟨v, hv, hvS⟩ := exists_interior_outside x hspan S hS
  have hvne : v ≠ 0 := by intro hz; exact hvS (hz ▸ S.zero_mem)
  have hvgen : v ∈ {w | Generated x w} := interior_subset hv
  have hpos := positive_on_generated x u hp hvgen hvne
  let a : ℝ := (inner ℝ u v)⁻¹
  have ha : 0 < a := inv_pos.mpr hpos
  refine ⟨a • v, smul_interior_generated x hv ha, ?_, ?_⟩
  · simp [a, inner_smul_right, ne_of_gt hpos]
  · intro hm
    apply hvS
    have := S.smul_mem a⁻¹ hm
    simpa [smul_smul, ne_of_gt ha] using this

end MO162288Interior

#print axioms MO162288Interior.positive_on_generated
#print axioms MO162288Interior.exists_normalized_interior_outside
