import OMAStatements.S_mo_259740
import Mathlib

open OMA.S_mo_259740

private theorem sep {X : Type*} (A B : Covering X) (hAB : ¬ A ≤ B) :
    let _ : TopologicalSpace (Covering X) := intervalTopology X
    ∃ U V : Set (Covering X), IsOpen U ∧ IsOpen V ∧ A ∈ U ∧ B ∈ V ∧ Disjoint U V := by
  classical
  obtain ⟨s, hs, hmiss⟩ : ∃ s ∈ A.blocks, ∀ t ∈ B.blocks, ¬ s ⊆ t := by
    change ¬ ∀ s ∈ A.blocks, ∃ t ∈ B.blocks, s ⊆ t at hAB; push Not at hAB; exact hAB
  obtain ⟨x, hx⟩ := A.nonempty_block s hs
  obtain ⟨t, ht, hxt⟩ := B.covers x
  obtain ⟨y, hy, hyt⟩ := Set.not_subset.1 (hmiss t ht)
  have hxy : x ≠ y := fun h => hyt (h ▸ hxt)
  let D : Covering X :=
    { blocks := (fun z => ({z} : Set X)ᶜ) '' s
      nonempty_block := by rintro _ ⟨z, -, rfl⟩; exact if h : x = z then ⟨y, fun hyz => hxy (h.trans hyz.symm)⟩ else ⟨x, h⟩
      covers := fun z => if h : z = x then ⟨_, ⟨y, hy, rfl⟩, fun hzy => hxy (h.symm.trans hzy)⟩ else ⟨_, ⟨x, hx, rfl⟩, h⟩
      incomparable := by rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h; exact congrArg (fun z => ({z} : Set X)ᶜ) (by_contra fun hab => h (Ne.symm hab) rfl) }
  let E : Covering X :=
    { blocks := {u | u = s ∨ ∃ z ∉ s, u = {z}}
      nonempty_block := by rintro _ (rfl | ⟨z, -, rfl⟩); exact ⟨x, hx⟩; exact ⟨z, rfl⟩
      covers := fun z => if hz : z ∈ s then ⟨s, .inl rfl, hz⟩ else ⟨{z}, .inr ⟨z, hz, rfl⟩, rfl⟩
      incomparable := by
        rintro _ (rfl | ⟨a, ha, rfl⟩) _ (rfl | ⟨b, hb, rfl⟩) h
        · rfl
        · exact (hb ((h hx : x = b) ▸ hx)).elim
        · exact (ha (h rfl)).elim
        · exact congrArg singleton (h rfl) }
  refine ⟨{C | ¬ C ≤ D}, {C | ¬ E ≤ C},
    TopologicalSpace.isOpen_generateFrom_of_mem (.inl ⟨D, rfl⟩),
    TopologicalSpace.isOpen_generateFrom_of_mem (.inr ⟨E, rfl⟩),
    fun h => by obtain ⟨_, ⟨z, hz, rfl⟩, hsu⟩ := h s hs; exact hsu hz rfl,
    fun h => by obtain ⟨u, hu, hsu⟩ := h s (.inl rfl); exact hmiss u hu hsu,
    Set.disjoint_left.2 fun C hCD hEC => hCD fun v hv => ?_⟩
  obtain ⟨z, hz, hzv⟩ := Set.not_subset.1 fun hsv => hEC fun w hw => by
    rcases hw with rfl | ⟨z, -, rfl⟩
    · exact ⟨v, hv, hsv⟩
    · obtain ⟨u, hu, hzu⟩ := C.covers z; exact ⟨u, hu, Set.singleton_subset_iff.2 hzu⟩
  exact ⟨_, ⟨z, hz, rfl⟩, fun w hw hwz => hzv (hwz ▸ hw)⟩

theorem OMA.solution : type_of% @OMA.S_mo_259740.main := by
  classical
  intro X _
  let _ : TopologicalSpace (Covering X) := intervalTopology X
  refine (t2Space_iff (Covering X)).2 fun A B h => ?_
  by_cases hAB : A ≤ B
  · obtain ⟨U, V, hU, hV, hBU, hAV, hd⟩ := sep B A fun hBA => h (le_antisymm hAB hBA)
    exact ⟨V, U, hV, hU, hAV, hBU, hd.symm⟩
  · exact sep A B hAB
