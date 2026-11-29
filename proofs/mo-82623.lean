import OMAStatements.S_mo_82623
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82623.main) := by
  intro h
  let τ : TopologicalSpace ℕ :=
    { IsOpen := fun U => U = ∅ ∨ (0 ∈ U ∧ Uᶜ.Finite)
      isOpen_univ := .inr ⟨trivial, by simp⟩
      isOpen_inter := fun s t hs ht => by
        by_cases h0 : (s ∩ t).Nonempty
        · obtain ⟨x, hxs, hxt⟩ := h0
          obtain ⟨h0s, hfs⟩ := hs.resolve_left (Set.nonempty_iff_ne_empty.1 ⟨x, hxs⟩)
          obtain ⟨h0t, hft⟩ := ht.resolve_left (Set.nonempty_iff_ne_empty.1 ⟨x, hxt⟩)
          exact .inr ⟨⟨h0s, h0t⟩, by rw [Set.compl_inter]; exact hfs.union hft⟩
        · exact .inl (Set.not_nonempty_iff_eq_empty.1 h0)
      isOpen_sUnion := fun S hS => by
        by_cases h0 : (⋃₀ S).Nonempty
        · obtain ⟨x, t, htS, hxt⟩ := h0
          obtain ⟨h0t, hft⟩ := (hS t htS).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨x, hxt⟩)
          exact .inr ⟨⟨t, htS, h0t⟩, hft.subset fun y hy hyt => hy ⟨t, htS, hyt⟩⟩
        · exact .inl (Set.not_nonempty_iff_eq_empty.1 h0) }
  let _ : TopologicalSpace ℕ := τ
  let A (i : ℕ) : Set ℕ := Set.Iic i
  let f (x : ℕ) : Prop := x = 0
  have hf := h ℕ Prop ℕ A f
    (fun i j => (le_total i j).imp Set.Iic_subset_Iic.2 Set.Iic_subset_Iic.2)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, Set.mem_Iic.2 le_rfl⟩)
    (fun i => dense_iff_inter_open.2 fun U hU hne =>
      ⟨0, (hU.resolve_left (Set.nonempty_iff_ne_empty.1 hne)).1, Nat.zero_le i⟩)
    fun i => by
      rw [continuousOn_iff_continuous_domRestrict, continuous_Prop, isOpen_induced_iff]
      refine ⟨{x | x = 0 ∨ i < x}, .inr ⟨.inl rfl, (Set.finite_Iic i).subset fun x hx => ?_⟩, ?_⟩
      · change ¬(x = 0 ∨ i < x) at hx; change x ≤ i; omega
      · ext ⟨x, hx⟩; change (x = 0 ∨ i < x) ↔ x = 0; change x ≤ i at hx; omega
  rcases continuous_Prop.1 hf with he | ⟨-, hfin⟩
  · exact Set.notMem_empty 0 (he ▸ show f 0 from rfl)
  · exact (Set.infinite_range_of_injective Nat.succ_injective).not_finite
      (hfin.subset <| by rintro _ ⟨n, rfl⟩; simp [f])
