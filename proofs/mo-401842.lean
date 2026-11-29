import OMAStatements.S_mo_401842

open OMA.S_mo_401842

theorem OMA.solution : type_of% @OMA.S_mo_401842.main := by
  intro d hd N
  let H : Matrix (Fin (N + 2)) (Fin (N + 2)) ℕ := fun i j =>
    if j < i then 0 else if i < j then d else if (i : ℕ) = 0 ∨ (i : ℕ) = N + 1 then d else 1
  refine ⟨N + 2, by omega, H, fun i => ?_, fun j => ?_, ⟨0, 0, by simp [H]; omega⟩, ?_, ?_⟩
  · refine (?_ : d ≤ H i (Fin.last (N + 1))).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    by_cases h : i = Fin.last (N + 1)
    · subst h; simp [H]
    · have hl := lt_of_le_of_ne (Fin.le_last i) h; simp [H, hl, not_lt_of_gt hl]
  · refine (?_ : d ≤ H 0 j).trans (Finset.single_le_sum (f := fun i => H i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
    by_cases h : j = 0
    · subst h; simp [H]
    · have hl := Fin.pos_iff_ne_zero.2 h; simp [H, hl, not_lt_of_gt hl]
  · unfold perfectMatchings
    rw [Finset.sum_eq_single 1]
    · simp only [Equiv.Perm.coe_one, id_eq]
      rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, Finset.prod_eq_one fun i _ => by
        simp only [H, lt_irrefl, ite_false]; rw [if_neg]; simp only [Fin.val_succ, Fin.val_castSucc]; omega]
      simp [H]; ring
    · intro σ _ hσ
      obtain ⟨i, hi⟩ : ∃ i, σ i < i := by
        simp only [← not_le, ← not_forall]; intro hall; apply hσ; ext j
        exact ((Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin (N + 2))))
          (f := fun i => (i : ℕ)) (g := fun i => (σ i : ℕ)) fun i _ => hall i).1
          (Equiv.sum_comp σ fun i : Fin (N + 2) => (i : ℕ)).symm j (Finset.mem_univ j)).symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [H, hi])
    · simp
  · induction d, hd using Nat.le_induction with
    | base => decide
    | succ m hm ih => rw [Nat.factorial_succ]; nlinarith [Nat.mul_lt_mul_of_pos_left ih (by omega : 0 < m + 1)]
