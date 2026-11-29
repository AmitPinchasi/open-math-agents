import OMAStatements.S_mo_390977

open OMA.S_mo_390977

private lemma gen : ∀ (ws : List ℕ) (pool : Finset ℕ) (n : ℕ), ∃ T : Finset (List ℕ),
    (∀ xs, xs ∈ T ↔ valid ws xs pool n) ∧ T.card = count ws pool n
  | [], pool, n => ⟨if n = 0 then {[]} else ∅, fun xs => by
      unfold valid
      split_ifs with hn
      · simp [hn, List.forall₂_nil_left_iff]; rintro rfl; simp
      · simp [List.forall₂_nil_left_iff]; rintro rfl _ _; exact Ne.symm hn,
    by unfold count; split_ifs <;> simp⟩
  | a :: as, pool, n => by
    choose T hT hc using gen as
    refine ⟨(pool.filter fun x => a ∣ x ∧ x ≤ n).biUnion fun x =>
      (T (pool.erase x) (n - x)).image (x :: ·), fun xs => ?_, ?_⟩
    · rw [Finset.mem_biUnion]
      cases xs with
      | nil => simp [valid]
      | cons x xs =>
        have hv : valid (a :: as) (x :: xs) pool n ↔
            (x ∈ pool ∧ a ∣ x ∧ x ≤ n) ∧ valid as xs (pool.erase x) (n - x) := by
          unfold valid
          simp only [List.forall₂_cons, List.nodup_cons, List.mem_cons, List.sum_cons,
            forall_eq_or_imp, Finset.mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ =>
              ⟨⟨h5, h1, by omega⟩, h2, h4, fun y hy => ⟨fun e => h3 (e ▸ hy), h6 y hy⟩, by omega⟩,
            fun ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ =>
              ⟨⟨h2, h4⟩, ⟨fun hx => (h6 x hx).1 rfl, h5⟩, ⟨h1, fun y hy => (h6 y hy).2⟩, by omega⟩⟩
        rw [hv]
        constructor
        · rintro ⟨y, hy, hm⟩
          obtain ⟨ys, hys, heq⟩ := Finset.mem_image.mp hm
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          exact ⟨by simpa using Finset.mem_filter.mp hy, (hT _ _ _).mp hys⟩
        · rintro ⟨hx, hxs⟩
          exact ⟨x, Finset.mem_filter.mpr hx, Finset.mem_image.mpr ⟨xs, (hT _ _ _).mpr hxs, rfl⟩⟩
    · rw [Finset.card_biUnion]
      · simp only [count]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_image_of_injective _ (List.cons_injective), hc]
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        rintro _ hl1 hl2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hl1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hl2
        exact hxy (List.cons.inj h).1.symm

theorem OMA.solution : type_of% @OMA.S_mo_390977.main :=
  fun ws n => gen ws (Finset.Icc 1 n) n
