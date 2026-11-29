import OMAStatements.S_mo_313768
import Mathlib

open scoped BigOperators
open OMA.S_mo_313768

theorem OMA.solution : type_of% @OMA.S_mo_313768.main := by
  intro M _
  have inv {k S} (h : History M k S) : S.card = k ∧ S ⊆ board M := by
    induction h with
    | start => simp
    | erase _ h1 h2 hx _ ih => exact ⟨by rw [Finset.card_insert_of_notMem hx, ih.1], Finset.insert_subset_iff.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, ih.2⟩⟩
  have hmv (S x) : x ∈ moves M S ↔ 1 ≤ x ∧ x ≤ M ∧ x ∉ S ∧ (S.card + 1) ∣ (∑ i ∈ S, i) + x := by simp [moves, board, and_assoc]
  have hlv (k S) : S ∈ level M k ↔ History M k S := by
    induction k generalizing S with
    | zero => exact ⟨fun h => Finset.mem_singleton.1 h ▸ .start, fun h => by cases h; simp [level]⟩
    | succ k ih =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨T, hT, hi⟩ := Finset.mem_biUnion.1 h
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
        obtain ⟨h1, h2, hn, hd⟩ := (hmv T x).1 hx
        exact ((ih T).1 hT).erase h1 h2 hn (by simpa [(inv ((ih T).1 hT)).1] using hd)
      · cases h with | @erase _ T x hT h1 h2 hn hd =>
          exact Finset.mem_biUnion.2 ⟨T, (ih T).2 hT, Finset.mem_image.2 ⟨x, (hmv T x).2 ⟨h1, h2, hn, by simpa [(inv hT).1] using hd⟩, rfl⟩⟩
  have bnd {k S} (h : History M k S) : k ≤ M := (inv h).1 ▸ by simpa [board] using Finset.card_le_card (inv h).2
  have hcor (k) : k ∈ terminalLengths M ↔ canStop M k := by
    rw [terminalLengths, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, S, hS⟩ => ?_, fun ⟨S, hH, hd⟩ => ⟨Nat.lt_succ_of_le (bnd hH), S, Finset.mem_filter.2 ⟨(hlv k S).2 hH, Finset.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩⟩⟩
    · obtain ⟨hSk, he⟩ := Finset.mem_filter.1 hS
      exact ⟨S, (hlv k S).1 hSk, fun x h1 h2 hx dv => Finset.eq_empty_iff_forall_notMem.1 he x ((hmv S x).2 ⟨h1, h2, hx, by simpa [(inv ((hlv k S).1 hSk)).1] using dv⟩)⟩
    · obtain ⟨h1, h2, hxS, dv⟩ := (hmv S x).1 hx
      exact hd x h1 h2 hxS (by simpa [(inv hH).1] using dv)
  let ks := (Finset.range (M + 1)).filter fun k => (level M k).Nonempty
  have hks : ks.Nonempty := ⟨0, Finset.mem_filter.2 ⟨by simp, ∅, by simp [level]⟩⟩
  obtain ⟨_, S, hSk⟩ := Finset.mem_filter.1 (Finset.max'_mem ks hks)
  have hH := (hlv _ S).1 hSk
  have hne : (terminalLengths M).Nonempty := ⟨ks.max' hks, (hcor _).2 ⟨S, hH, fun x h1 h2 hx hd =>
    Nat.not_succ_le_self _ (Finset.le_max' ks _ (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (bnd (hH.erase h1 h2 hx hd))), insert x S, (hlv _ _).2 (hH.erase h1 h2 hx hd)⟩))⟩⟩
  exact ⟨hne, hcor, ⟨(hcor _).1 (Finset.min'_mem _ hne), fun j hj => Finset.min'_le _ j ((hcor j).2 hj)⟩,
    ⟨(hcor _).1 (Finset.max'_mem _ hne), fun j hj => Finset.le_max' _ j ((hcor j).2 hj)⟩⟩
