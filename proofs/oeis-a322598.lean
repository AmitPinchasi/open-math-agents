import OMAStatements.S_oeis_a322598
import Mathlib

open OMA.S_oeis_a322598 PowerSeries

private lemma rec_a (m : ℕ) :
    a (m + 7) - a (m + 6) - a (m + 5) + a (m + 3) + a (m + 2) - a (m + 1) = 0 := by
  have h : m = 6 * (m / 6) + m % 6 := (Nat.div_add_mod m 6).symm
  have hr : m % 6 < 6 := Nat.mod_lt _ (by omega)
  generalize m / 6 = q, m % 6 = r at h hr
  subst h; simp only [a]
  interval_cases r <;> (push_cast; ring_nf; generalize (q : ℤ) ^ 2 = Q; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a322598.main := by
  refine ⟨?_, fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    simp only [Nat.reduceSubDiff]; linarith [rec_a m]⟩
  let F : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)
  rw [show F * ((1 - X) ^ 3 * (1 + X) * (1 + X + X ^ 2)) =
      F - F * X ^ 1 - F * X ^ 2 + F * X ^ 4 + F * X ^ 5 - F * X ^ 6 by ring,
    show (X * (1 + 2 * X + 4 * X ^ 2 + 2 * X ^ 3) : PowerSeries ℚ) =
      X ^ 1 + C 2 * X ^ 2 + C 4 * X ^ 3 + C 2 * X ^ 4 by simp only [map_ofNat]; ring]
  ext n
  simp only [F, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C]
  by_cases hn : n < 7
  · interval_cases n <;> norm_num [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have h : ((a (m + 7) - a (m + 6) - a (m + 5) + a (m + 3) + a (m + 2) - a (m + 1) : ℤ) : ℚ) = 0 :=
      by exact_mod_cast rec_a m
    push_cast at h
    simp only [Nat.reduceSubDiff]
    split_ifs <;> first | omega | linarith | contradiction
