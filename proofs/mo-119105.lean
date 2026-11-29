import OMAStatements.S_mo_119105

open OMA.S_mo_119105

theorem OMA.solution : type_of% @OMA.S_mo_119105.main := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hpC, hp⟩ := Nat.exists_infinite_primes (C + 2)
  have _ : Fact (1 < p) := ⟨hp.one_lt⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have h := hC p hp (p - 1) (fun _ => {0, 1}) (fun _ => ⟨0, by simp⟩)
    (by simp [Finset.card_pair (zero_ne_one : (0 : ZMod p) ≠ 1)]; omega) 1 0
  have r0 : reps p (p - 1) (fun _ => {0, 1}) 0 ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    suffices key : ∀ v ∈ (Fintype.piFinset fun _ : Fin (p - 1) => ({0, 1} : Finset (ZMod p))).filter (fun v => ∑ i, v i = 0), v = 0 by
      rw [key a ha, key b hb]
    intro v hv; rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
    have hv1 (i) : (v i).val ≤ 1 := by
      rcases Finset.mem_insert.1 (hv.1 i) with h0 | h1
      · rw [h0, ZMod.val_zero]; omega
      · rw [Finset.mem_singleton.1 h1, ZMod.val_one]
    have hs : ∑ i, (v i).val ≤ p - 1 := (Finset.sum_le_sum fun i _ => hv1 i).trans_eq (by simp)
    have hd : p ∣ ∑ i, (v i).val := (ZMod.natCast_eq_zero_iff _ p).1 (by rw [Nat.cast_sum]; simpa using hv.2)
    have h0 := Nat.eq_zero_of_dvd_of_lt hd (by have := hp.one_lt; omega)
    exact funext fun i => (ZMod.val_eq_zero _).1 (Finset.sum_eq_zero_iff.1 h0 i (Finset.mem_univ i))
  have r1 : p - 1 ≤ reps p (p - 1) (fun _ => {0, 1}) 1 := by
    simpa [reps] using Finset.card_le_card_of_injOn (s := Finset.univ)
      (t := (Fintype.piFinset fun _ : Fin (p - 1) => ({0, 1} : Finset (ZMod p))).filter fun v => ∑ i, v i = 1)
      (fun i => Pi.single i (1 : ZMod p))
      (fun i _ => by simp only [Finset.coe_filter, Set.mem_ofPred, Fintype.mem_piFinset]; exact ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩)
      fun i _ j _ hij => by_contra fun hne => (zero_ne_one (α := ZMod p)) (by simpa [Pi.single_apply, hne] using (congrFun hij i).symm)
  have hle : reps p (p - 1) (fun _ => {0, 1}) 1 ≤ C := h.trans (by simpa using Nat.mul_le_mul_left C r0)
  omega
