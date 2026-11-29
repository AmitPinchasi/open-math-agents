import OMAStatements.S_mo_481268
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481268.main) := by
  rintro ⟨A, f, -, hu⟩
  have key {a1 a2 : ℤ} {s2 : ℕ} (h1 : a1 ∈ A) (h2 : a2 ∈ A) (hs2 : f a2 ≤ s2)
      (hz : a2 + (s2 : ℤ) ^ 2 ≤ a1 - 4 * (f a1 : ℤ) - 4) : (a1 - a2) % 4 = 2 := by
    have coll (t t' : ℕ) (ht : f a2 ≤ t) (ht' : f a1 ≤ t') (he : a2 + (t : ℤ) ^ 2 = a1 + (t' : ℤ) ^ 2) : False := by
      obtain ⟨_, -, hq⟩ := hu (a2 + (t : ℤ) ^ 2)
      have e : a2 = a1 := congrArg Prod.fst ((hq (a2, t) ⟨h2, ht, rfl⟩).trans (hq (a1, t') ⟨h1, ht', he⟩).symm)
      have : (0 : ℤ) ≤ (s2 : ℤ) ^ 2 := by positivity
      have : (0 : ℤ) ≤ (f a1 : ℤ) := by positivity
      linarith
    have hs2' : (f a2 : ℤ) ≤ s2 := by exact_mod_cast hs2
    have hd : (s2 : ℤ) ^ 2 + 4 * (f a1 : ℤ) + 4 ≤ a1 - a2 := by linarith
    have : 0 ≤ (s2 : ℤ) ^ 2 := by positivity
    have : 0 ≤ (f a1 : ℤ) := by positivity
    rcases (by omega : (a1 - a2) % 2 = 1 ∨ (a1 - a2) % 4 = 0 ∨ (a1 - a2) % 4 = 2) with ho | h0 | h2'
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, a1 - a2 = 2 * (k : ℤ) + 1 :=
        ⟨((a1 - a2 - 1) / 2).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
      have : (s2 : ℤ) ≤ k + 1 := by nlinarith [sq_nonneg ((s2 : ℤ) - 1)]
      have : (f a1 : ℤ) ≤ k := by nlinarith
      exact (coll (k + 1) k (by omega) (by omega) (by push_cast; linear_combination -hk)).elim
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, a1 - a2 = 4 * (k : ℤ) :=
        ⟨((a1 - a2) / 4).toNat, by rw [Int.toNat_of_nonneg (by omega)]; omega⟩
      have hk1 : 1 ≤ k := by omega
      have : (s2 : ℤ) ≤ k + 1 := by nlinarith [sq_nonneg ((s2 : ℤ) - 2)]
      have : (f a1 : ℤ) ≤ (k : ℤ) - 1 := by nlinarith
      exact (coll (k + 1) (k - 1) (by omega) (by omega) (by rw [Nat.cast_sub hk1]; push_cast; linear_combination -hk)).elim
    · exact h2'
  obtain ⟨⟨a1, _⟩, ⟨ha1, -, -⟩, -⟩ := hu 0
  obtain ⟨⟨a2, s2⟩, ⟨ha2, hs2, he2⟩, -⟩ := hu (a1 - 4 * (f a1 : ℤ) - 4)
  obtain ⟨⟨a3, s3⟩, ⟨ha3, hs3, he3⟩, -⟩ := hu (a2 - 4 * (f a2 : ℤ) - 4)
  dsimp only at ha1 ha2 hs2 he2 ha3 hs3 he3
  have k12 := key ha1 ha2 hs2 (by linarith)
  have k23 := key ha2 ha3 hs3 (by linarith)
  have k13 := key ha1 ha3 hs3 (by linarith [sq_nonneg (s2 : ℤ), Int.natCast_nonneg (f a2)])
  omega
