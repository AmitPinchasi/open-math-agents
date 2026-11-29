import OMAStatements.S_oeis_a290199

open OMA.S_oeis_a290199

private def P : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | 1, x, y => decide (2 ≤ x.natAbs + y.natAbs)
  | 2, x, y => !decide (x.natAbs = 1 ∧ y.natAbs = 1)
  | 3, x, y => !decide (x.natAbs ≤ 1 ∧ y.natAbs ≤ 1 ∧ ¬(x = 0 ∧ y = 0))
  | _ + 4, x, y => !decide (x = 0 ∧ y = 0)

private lemma P_far : ∀ t, 0 < t → ∀ u v : ℤ, 3 ≤ u.natAbs + v.natAbs → P t u v = true
  | 1, _, _, _, h => by simp [P]; omega
  | 2, _, _, _, h => by simp [P]; omega
  | 3, _, _, _, h => by simp [P]; omega
  | _ + 4, _, _, _, h => by simp [P]; omega

private lemma step (t : ℕ) (x y : ℤ) :
    Nat.testBit 721 ((P t x y).toNat + 2 * ((P t (x - 1) y).toNat + (P t (x + 1) y).toNat +
      (P t x (y - 1)).toNat + (P t x (y + 1)).toNat)) = P (t + 1) x y := by
  by_cases h : x.natAbs + y.natAbs ≤ 3
  · have : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by omega
    rcases this with ⟨_, _, _, _⟩
    match t with
    | 0 | 1 | 2 | 3 => interval_cases x <;> interval_cases y <;> rfl
    | m + 4 =>
      rw [show m + 4 + 1 = (m + 1) + 4 by omega]
      simp only [P]
      interval_cases x <;> interval_cases y <;> rfl
  · rcases t with _ | t
    · have e : ∀ u v : ℤ, 3 ≤ u.natAbs + v.natAbs → P 0 u v = false := by
        intro u v _; simp [P]; omega
      rw [e x y (by omega), e (x - 1) y (by omega), e (x + 1) y (by omega),
        e x (y - 1) (by omega), e x (y + 1) (by omega), P_far 1 (by omega) x y (by omega)]; rfl
    · rw [P_far _ (by omega) x y (by omega), P_far _ (by omega) (x - 1) y (by omega),
        P_far _ (by omega) (x + 1) y (by omega), P_far _ (by omega) x (y - 1) (by omega),
        P_far _ (by omega) x (y + 1) (by omega), P_far _ (by omega) x y (by omega)]; rfl

private lemma state_eq : ∀ t x y, state t x y = P t x y
  | 0, _, _ => rfl
  | t + 1, x, y => by simp [state, state_eq t, step]

theorem OMA.solution : type_of% @OMA.S_oeis_a290199.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hsum : a (m + 4) = ∑ k ∈ Finset.range (m + 4), 2 ^ k := by
    rw [a, Finset.sum_range_succ']
    simp only [state_eq, P, Nat.cast_zero, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, add_zero, Nat.cast_eq_zero, Nat.succ_ne_zero, decide_false, Bool.not_false,
      ↓reduceIte, Nat.sub_succ]
    rw [← Finset.sum_range_reflect (fun k => 2 ^ k) (m + 4)]
    refine Finset.sum_congr rfl fun k _ => by congr 1; simp only [Nat.pred_eq_sub_one]; omega
  rw [hsum]
  have hg : ∀ k, (∑ i ∈ Finset.range k, (2 : ℤ) ^ i) = 2 ^ k - 1 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  push_cast
  exact hg (m + 4)
