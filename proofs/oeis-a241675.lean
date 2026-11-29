import OMAStatements.S_oeis_a241675

open OMA.S_oeis_a241675

theorem OMA.solution : type_of% @OMA.S_oeis_a241675.main := by
  have hpos (n : ℕ) : 0 < a n ↔ ∃ k, 0 < k ∧ 2 * k < n ∧ (∃ i, Nat.fib i = k) ∧
      ∀ x : ℤ, ¬ x ^ 2 ≡ (k : ℤ) [ZMOD (n : ℤ)] :=
    Set.ncard_pos ((Set.finite_lt_nat n).subset fun k hk => show k < n by have := hk.2.1; omega)
  have hnsq (d : ℕ) (hd : d = 3 ∨ d = 4) {n : ℕ} (h : d ∣ n) (x : ℤ) :
      ¬ x ^ 2 ≡ (2 : ℤ) [ZMOD (n : ℤ)] := fun hx => by
    have h1 := hx.of_dvd (by exact_mod_cast h : (d : ℤ) ∣ n)
    rw [Int.ModEq, pow_two, Int.mul_emod] at h1
    rcases hd with rfl | rfl
    · push_cast at h1
      rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with r | r | r <;>
        rw [r] at h1 <;> norm_num at h1
    · push_cast at h1
      rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with r | r | r | r <;>
        rw [r] at h1 <;> norm_num at h1
  refine ⟨fun H p hp hp3 => ?_, fun C n hn => (hpos n).mpr ?_⟩
  · have hp4 : 4 < p := by
      have : p ≠ 4 := fun h4 => by rw [h4] at hp; norm_num at hp
      omega
    obtain ⟨k, hk0, hk2, hkf, hkx⟩ := (hpos p).mp (H p hp4)
    exact ⟨k, by omega, by omega, hkf, hkx⟩
  · by_cases hnp : n.Prime
    · obtain ⟨k, hk1, hk2, hkf, hkx⟩ := C n hnp (by omega)
      exact ⟨k, by omega, by omega, hkf, hkx⟩
    · by_cases h4 : 4 ∣ n
      · exact ⟨2, by omega, by omega, ⟨3, by decide⟩, hnsq 4 (Or.inr rfl) h4⟩
      · have hex : ∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ 2 * p ≤ n := by
          by_cases h2 : n.minFac = 2
          · obtain ⟨m, hm⟩ := h2 ▸ Nat.minFac_dvd n
            have hm2 : ¬ 2 ∣ m := fun ⟨t, ht⟩ => h4 ⟨t, by omega⟩
            exact ⟨m.minFac, Nat.minFac_prime (by omega), fun h => hm2 (h ▸ Nat.minFac_dvd m),
              hm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) 2,
              by have := Nat.minFac_le (show 0 < m by omega); omega⟩
          · obtain ⟨m, hm⟩ := Nat.minFac_dvd n
            have hm2 : 2 ≤ m := by
              by_contra h
              rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
              · omega
              · rw [mul_one] at hm; exact hnp (hm ▸ Nat.minFac_prime (by omega))
            exact ⟨n.minFac, Nat.minFac_prime (by omega), h2, Nat.minFac_dvd n,
              by nlinarith⟩
        obtain ⟨p, hp, hp2, hpn, h2p⟩ := hex
        by_cases hp3 : p = 3
        · exact ⟨2, by omega, by omega, ⟨3, by decide⟩, hnsq 3 (Or.inl rfl) (hp3 ▸ hpn)⟩
        · obtain ⟨k, hk1, hk2, hkf, hkx⟩ := C p hp (by have := hp.two_le; omega)
          exact ⟨k, by omega, by omega, hkf, fun x hx => hkx x (hx.of_dvd (by exact_mod_cast hpn))⟩
