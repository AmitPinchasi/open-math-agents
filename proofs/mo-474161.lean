import OMAStatements.S_mo_474161

open OMA.S_mo_474161 Equiv

private def chk : ℕ → List Permutation → Permutation → Bool
  | 0, _, _ => true
  | n + 1, r, acc => r.eraseDups.all fun p => decide (acc * p ≠ 1) && chk n (r.erase p) (acc * p)

private lemma chk_ok : ∀ n r w acc, chk n r acc = true → w.length ≤ n → w.Subperm r → w ≠ [] → acc * w.prod ≠ 1
  | 0, _, w, _, _, hl, _, hne => (hne (List.length_eq_zero_iff.1 (Nat.eq_zero_of_le_zero hl))).elim
  | _ + 1, r, [], _, _, _, _, hne => (hne rfl).elim
  | n + 1, r, p :: tl, acc, h, hl, hs, _ => by
    have hb := List.all_eq_true.1 h p (List.mem_eraseDups.2 (hs.subset List.mem_cons_self))
    rw [Bool.and_eq_true] at hb
    obtain ⟨h1, h2⟩ := hb
    cases tl with
    | nil => simpa using of_decide_eq_true h1
    | cons q rs =>
      simpa [← mul_assoc] using chk_ok n (r.erase p) (q :: rs) (acc * p) h2 (by simpa using hl) (by simpa using hs.erase p) (by simp)

private def w : List Permutation :=
  [swap 3 4, swap 2 3, swap 1 2, swap 0 1 * swap 2 3 * swap 3 4] ++ List.replicate 5 (swap 0 2 * swap 1 4 * swap 4 3)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474161.main) := by
  intro h
  obtain ⟨b, hne, hs, hp⟩ := h w rfl (by decide)
  exact chk_ok 9 w b 1 (by decide +kernel) hs.length_le hs hne (by simp [hp])
