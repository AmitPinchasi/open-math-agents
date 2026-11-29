import OMAStatements.S_mo_433443
import Mathlib

open OMA.S_mo_433443

theorem OMA.solution : type_of% @OMA.S_mo_433443.main := by
  intro V _ n F hF k
  classical
  let 𝒢 := (F k).powerset.filter fun G => G.card + 1 = (F k).card ∧ ∃ i < k, G ⊆ F i
  let e := 𝒢.equivFin
  let L (j : Fin 𝒢.card) : Finset V := (e.symm j).1
  have hL (j) : L j ⊆ F k ∧ (L j).card + 1 = (F k).card ∧ ∃ i < k, L j ⊆ F i := by
    have hj := (e.symm j).2; simp only [𝒢, Finset.mem_filter, Finset.mem_powerset] at hj; exact hj
  have hinj {i j} (h : L i = L j) : i = j := e.symm.injective (Subtype.ext h)
  refine ⟨𝒢.card, L, ⟨fun i j h => hinj (Finset.eq_of_subset_of_card_le h (by linarith [(hL i).2.1, (hL j).2.1])),
    fun j σ hσ ⟨i, hij, hσi⟩ => ⟨L j ∩ L i, Finset.subset_inter hσ hσi, Finset.inter_subset_left, ?_, i, hij, Finset.inter_subset_right⟩⟩,
    Set.ext fun σ => ⟨fun ⟨j, hj⟩ => let ⟨h1, _, i, hi, h3⟩ := hL j; ⟨hj.trans h1, i, hi, hj.trans h3⟩,
      fun ⟨hσ, hex⟩ => let ⟨G, hσG, hGk, hGc, hGi⟩ := hF.2 k σ hσ hex
        ⟨e ⟨G, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hGk, hGc, hGi⟩⟩, by simpa [L] using hσG⟩⟩⟩
  have hU := Finset.card_le_card (Finset.union_subset (hL i).1 (hL j).1)
  have hlt : (L j).card < (L i ∪ L j).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨Finset.subset_union_right, fun h => hij.ne <| hinj <| Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_left) (by linarith [(hL i).2.1, (hL j).2.1])⟩)
  have h2 := Finset.card_union_add_card_inter (L i) (L j)
  rw [Finset.inter_comm]; linarith [(hL i).2.1, (hL j).2.1]
