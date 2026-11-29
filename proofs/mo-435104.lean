import OMAStatements.S_mo_435104
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_435104 Finset

private def W (b : Bool) (h : ℕ → ℕ) (k : ℕ) : ℕ := k * h k + b.toNat * h (k - 1)

private lemma wordSum_cons (b : Bool) (w : List Bool) (k : ℕ) :
    wordSum (b :: w) k = W b (wordSum w) k := by
  classical
  have hm (c : Bool) (u : Fin w.length → Bool) : marks (Fin.cons c u) = c.toNat + marks u := by
    simp [marks, Fin.sum_univ_succ]
  have hp (c : Bool) (u : Fin w.length → Bool) :
      pathWeight (b :: w).get (Fin.cons c u) =
        (if c then b.toNat else 1 + marks u) * pathWeight w.get u := by
    simp [pathWeight, Fin.prod_univ_succ, Fin.sum_univ_succ, marks]
  let f (u : Fin (w.length + 1) → Bool) := if marks u + 1 = k then pathWeight (b :: w).get u else 0
  let e := Fin.consEquiv (fun _ : Fin (w.length + 1) => Bool)
  change ∑ u, f u = _
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type,
    Fintype.sum_bool]
  have ht : ∀ u, f (e (true, u)) =
      b.toNat * (if marks u + 1 = k - 1 then pathWeight w.get u else 0) := fun u => by
    change (if marks (Fin.cons true u) + 1 = k then pathWeight (b :: w).get (Fin.cons true u) else 0) = _
    rw [hm, hp]; simp only [Bool.toNat_true, ite_true]
    by_cases h : marks u + 1 = k - 1 <;> split_ifs <;> simp_all <;> omega
  have hf : ∀ u, f (e (false, u)) =
      k * (if marks u + 1 = k then pathWeight w.get u else 0) := fun u => by
    change (if marks (Fin.cons false u) + 1 = k then pathWeight (b :: w).get (Fin.cons false u) else 0) = _
    rw [hm, hp]; simp only [Bool.toNat_false, zero_add, Bool.false_eq_true, ite_false]
    split_ifs with h
    · rw [← h, Nat.add_comm]
    · rfl
  simp_rw [ht, hf, ← Finset.mul_sum]
  exact Nat.add_comm _ _

private lemma wordSum_one (w : List Bool) : wordSum w 1 = 1 := by
  induction w with
  | nil => simp [wordSum, marks, pathWeight]
  | cons b w ih => rw [wordSum_cons, W, ih]; simp [wordSum]

private lemma even_lift (h : ℕ → ℕ) (h0 : h 0 = 0) (h1 : h 1 = 1) (k : ℕ) :
    evenRow (fun j => ((W true h j : ℕ) : ℚ)) k = ((W true (W false h) k : ℕ) : ℚ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [evenRow, W, h0]
  | one => simp [evenRow, W, h0, h1]
  | more k _ ih =>
    rw [evenRow, ih]
    simp only [W, Bool.toNat_true, Bool.toNat_false, zero_mul, add_zero, one_mul,
      Nat.add_sub_cancel_right, show k + 2 - 1 = k + 1 by omega]
    push_cast
    have hn : (k : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring

private lemma entries_eq (n : ℕ) : entries n = fun k => ((W true (H n) k : ℕ) : ℚ) := by
  induction n using Nat.binaryRec with
  | zero =>
    funext k
    simp only [entries, Nat.binaryRec_zero, H, W, Bool.toNat_true, one_mul, wordSum, marks,
      pathWeight]
    rcases k with _ | _ | _ | k <;> simp
  | bit b n ih =>
    by_cases hn : n = 0 ∧ b = false
    · rcases hn with ⟨rfl, rfl⟩; simpa using ih
    · have hb : n = 0 → b = true := by cases b <;> simp_all
      have hH : H (n.bit b) = W b (H n) := funext fun k => by
        rw [H, Nat.bits_append_bit n b hb, wordSum_cons]; rfl
      rw [entries, Nat.binaryRec_eq b n (Or.inr hb), ← entries, ih, hH]
      cases b
      · exact funext (even_lift (H n) (by simp [H, wordSum]) (wordSum_one _) ·)
      · funext k; simp [W]

private lemma wordSum_rep (r k : ℕ) :
    wordSum (List.replicate r true) k = Nat.stirlingSecond (r + 1) k := by
  induction r generalizing k with
  | zero =>
    rcases k with _ | _ | k
    · simp [wordSum]
    · simp [wordSum, marks, pathWeight, Nat.stirlingSecond_one_right]
    · simp [wordSum, marks, Nat.stirlingSecond_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ r ih =>
    rcases k with _ | k
    · simp [wordSum]
    · rw [List.replicate_succ, wordSum_cons, Nat.stirlingSecond_succ_left (r + 1) (k + 1) (by omega)]
      simp [W, ih]

theorem OMA.solution : type_of% @OMA.S_mo_435104.main := by
  have hbits : ∀ r, (2 ^ r - 1).bits = List.replicate r true := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      have h : 2 ^ (r + 1) - 1 = Nat.bit true (2 ^ r - 1) := by
        have := Nat.pow_pos (a := 2) (n := r) (by omega)
        simp [Nat.bit, pow_succ]; omega
      rw [h, Nat.bits_append_bit _ _ (fun _ => rfl), ih, List.replicate_succ]
  refine ⟨fun n k _ => by simp [entries_eq, W], fun r k hk => ?_⟩
  rw [entries_eq]
  simp only [W, Bool.toNat_true, one_mul, H, hbits, wordSum_rep,
    Nat.stirlingSecond_succ_left (r + 1) k hk.ne']
