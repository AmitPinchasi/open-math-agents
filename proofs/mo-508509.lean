import OMAStatements.S_mo_508509
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_508509.main := by
  refine ⟨⟨11, 3, by norm_num, by norm_num, by norm_num, by
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      exact orderOf_eq_prime (x := ((3 : ℕ) : ZMod 121)) (by decide) (by decide)⟩,
    fun p a hp h1 h2 => ?_⟩
  have hp2 := hp.two_le
  have cop {m : ℕ} (hm0 : 0 < m) (hmp : m < p) : Nat.Coprime (p ^ 2) m :=
    (hp.coprime_iff_not_dvd.2 fun hd => by linarith [Nat.le_of_dvd hm0 hd]).pow_left 2
  have _ : NeZero (p ^ 2) := ⟨by positivity⟩
  have hpos : 0 < orderOf (a : ZMod (p ^ 2)) := by
    rw [← ZMod.coe_unitOfCoprime a (cop (by omega) (by omega)).symm, orderOf_units]; exact orderOf_pos _
  by_contra! hlt
  obtain ⟨k, hke⟩ : ∃ k, orderOf (a : ZMod (p ^ 2)) = k := ⟨_, rfl⟩
  rw [hke] at hpos hlt
  have hk : (a : ZMod (p ^ 2)) ^ k = 1 := hke ▸ pow_orderOf_eq_one _
  have hd : p ^ 2 ∣ a ^ k - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow k a (by omega))).1
    ((ZMod.natCast_eq_natCast_iff 1 (a ^ k) (p ^ 2)).1 (by push_cast; exact hk.symm))
  have hsq : (a + 2) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 (hd4 : p ^ 2 ∣ a ^ 4 - 1) : False := by
    rw [show a ^ 4 - 1 = ((a - 1) * (a + 1)) * (a ^ 2 + 1) from Nat.sub_eq_of_eq_add (by zify [show 1 ≤ a by omega]; ring),
      ((cop (by omega) (by omega)).mul_right (cop (by omega) (by omega))).dvd_mul_left] at hd4
    nlinarith [Nat.le_of_dvd (by positivity) hd4]
  interval_cases k
  · rw [pow_one] at hd; exact h4 (hd.trans ⟨(a + 1) * (a ^ 2 + 1), Nat.sub_eq_of_eq_add (by zify [show 1 ≤ a by omega]; ring)⟩)
  · exact h4 (hd.trans ⟨a ^ 2 + 1, Nat.sub_eq_of_eq_add (by zify [show 1 ≤ a ^ 2 by nlinarith]; ring)⟩)
  · rw [show a ^ 3 - 1 = (a - 1) * (a ^ 2 + a + 1) from Nat.sub_eq_of_eq_add (by zify [show 1 ≤ a by omega]; ring),
      (cop (by omega) (by omega)).dvd_mul_left] at hd
    nlinarith [Nat.le_of_dvd (by positivity) hd]
  · exact h4 hd
