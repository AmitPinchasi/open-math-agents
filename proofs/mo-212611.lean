import OMAStatements.S_mo_212611
import Mathlib

open OMA.S_mo_212611 Finset

theorem OMA.solution : type_of% @OMA.S_mo_212611.main := by
  have blk (N a q c : ℕ) (hc : a ≤ c) :
      2 * ∑ k ∈ Ico a c, ((N : ℤ) - q * (k + 1)) = 2 * N * (c - a) - q * (c * (c + 1) - a * (a + 1)) := by
    induction c, hc using Nat.le_induction with
    | base => simp
    | succ c hc ih => rw [sum_Ico_succ_top hc, mul_add, ih]; push_cast; ring
  have key (N f : ℕ) : ∀ b ≤ f, twiceRemainders N f b = 2 * ∑ k ∈ range b, ((N % (k + 1) : ℕ) : ℤ) := by
    induction f with
    | zero => intro b hb; rw [Nat.le_zero.1 hb]; rfl
    | succ f ih =>
      intro b hb; rcases Nat.eq_zero_or_pos b with rfl | hbp
      · simp [twiceRemainders]
      · obtain ⟨q, hq⟩ : ∃ q, q = N / b := ⟨_, rfl⟩
        obtain ⟨a, ha⟩ : ∃ a, a = N / (q + 1) := ⟨_, rfl⟩
        have hab : a < b := by
          rw [ha, Nat.div_lt_iff_lt_mul (Nat.succ_pos q)]
          have h1 := Nat.lt_mul_div_succ N hbp; rw [← hq] at h1; linarith
        have hc : ∑ k ∈ Ico a b, ((N % (k + 1) : ℕ) : ℤ) = ∑ k ∈ Ico a b, ((N : ℤ) - q * (k + 1)) :=
          sum_congr rfl fun k hk => by
            rw [mem_Ico] at hk
            have hd : N / (k + 1) = q := Nat.div_eq_of_lt_le
              ((Nat.mul_le_mul_left q (by omega)).trans (hq ▸ Nat.div_mul_le_self N b))
              ((ha ▸ Nat.lt_mul_div_succ N (Nat.succ_pos q)).trans_le (Nat.mul_le_mul_left (q + 1) (by omega)))
            have hm := Nat.mod_add_div N (k + 1); rw [hd] at hm
            linarith [show ((N % (k + 1) : ℕ) : ℤ) + (k + 1) * q = N by exact_mod_cast hm]
        have hT : twiceRemainders N (f + 1) b =
            twiceRemainders N f a + 2 * N * ((b : ℤ) - a) - q * ((b : ℤ) * (b + 1) - (a : ℤ) * (a + 1)) := by
          simp only [twiceRemainders, hbp.ne', ↓reduceIte]; rw [← hq, ← ha]
        rw [hT, ih a (by omega), ← sum_range_add_sum_Ico _ hab.le, hc]
        linear_combination -blk N a q b hab.le
  exact fun N i _ _ => key N i i le_rfl
