import OMAStatements.S_arxiv_1812_01940

open OMA.S_arxiv_1812_01940

private def Hw : Finset (Finset (Fin 6)) :=
  {{1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4},
   {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {0, 4, 5}}

private def ind (x : Fin 6) : ℕ := if 1 ≤ x.1 ∧ x.1 ≤ 3 then 1 else 0

private lemma fc {α : Type*} (P : List (List α)) (h : ∀ p ∈ P, 3 ≤ p.length) :
    (P.map fun p => p.length + 1 - 3).sum + 2 * P.length = P.flatten.length := by
  induction P with
  | nil => simp
  | cons p P ih =>
    have := h p List.mem_cons_self; have := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons, List.length_append]; omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_01940.main) := by
  intro h
  have hge : 11 ≤ ex 3 6 4 := le_csSup
    ⟨Fintype.card (Finset (Fin 6)), by rintro _ ⟨H, -, -, rfl⟩; exact Finset.card_le_univ H⟩
    ⟨Hw, by decide, fun ⟨P, hnd, hlen, hsum, hwin⟩ => by
      have hL : P.flatten.length ≤ 6 := by simpa using hnd.length_le_card
      have hc := fc P hlen
      rcases P with _ | ⟨p, _ | ⟨q, _⟩⟩
      · simp at hsum
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
        have hp6 : p.length = 6 := by have := hlen p List.mem_cons_self; omega
        rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hp6
        have hpn : [a, b, c, d, e, f].Nodup := by simpa using hnd
        have hw := hwin [a, b, c, d, e, f] List.mem_cons_self
        rw [show windows 3 [a, b, c, d, e, f] = [[a, b, c].toFinset, [b, c, d].toFinset, [c, d, e].toFinset, [d, e, f].toFinset] from rfl] at hw
        have wi : ∀ x y z : Fin 6, [x, y, z].toFinset ∈ Hw → ind x + ind y + ind z ≠ 1 := by decide
        have hs : ([a, b, c, d, e, f].map ind).sum = 3 := by
          rw [← List.sum_toFinset _ hpn, Finset.eq_univ_of_card [a, b, c, d, e, f].toFinset (by rw [List.toFinset_card_of_nodup hpn]; rfl)]; decide
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
        have il (x : Fin 6) : ind x ≤ 1 := by unfold ind; split_ifs <;> omega
        have := wi a b c (hw _ (by simp)); have := wi b c d (hw _ (by simp))
        have := wi c d e (hw _ (by simp)); have := wi d e f (hw _ (by simp))
        have := il a; have := il b; have := il c; have := il d; have := il e; have := il f
        omega
      · simp only [List.length_cons] at hc; omega, by decide⟩
  rw [h 3 4 6 (by decide) (by decide) (by decide) (by decide)] at hge
  exact absurd hge (by decide)
