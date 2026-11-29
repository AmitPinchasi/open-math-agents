import OMAStatements.S_mo_191824
import Mathlib

private noncomputable def PP (J : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 2 J, (1 - Polynomial.X ^ Nat.fib k : Polynomial ℤ)

theorem OMA.solution : type_of% @OMA.S_mo_191824.main := by
  have psm {J : ℕ} (hJ : J ≤ 1) : PP J = 1 := by unfold PP; rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  have psc {J : ℕ} (hJ : 1 ≤ J) : PP (J + 1) = PP J * (1 - Polynomial.X ^ Nat.fib (J + 1)) := by
    unfold PP; rw [Finset.prod_Icc_succ_top (by omega)]
  have deg (J : ℕ) (hJ : 1 ≤ J) : (PP J).natDegree + 2 ≤ Nat.fib (J + 2) := by
    induction J, hJ using Nat.le_induction with
    | base => rw [psm le_rfl]; simp [Nat.fib_add_two]
    | succ J hJ ih =>
      rw [psc hJ]
      have h0 : (1 - Polynomial.X ^ Nat.fib (J + 1) : Polynomial ℤ).natDegree ≤ Nat.fib (J + 1) :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      have h1 := (Polynomial.natDegree_mul_le (p := PP J) (q := 1 - Polynomial.X ^ Nat.fib (J + 1))).trans (Nat.add_le_add_left h0 _)
      have h2 : Nat.fib (J + 1 + 2) = Nat.fib (J + 1) + Nat.fib (J + 2) := Nat.fib_add_two
      omega
  have odd (J : ℕ) : ∀ n, 1 ≤ n → n ≤ J + 1 → Odd ((PP J).coeff (Nat.fib n - 1)) := by
    induction J with
    | zero =>
      intro n h1 h2
      obtain rfl : n = 1 := by omega
      rw [psm (by omega)]; simp
    | succ J ih =>
      intro n h1 h2
      rcases Nat.eq_zero_or_pos J with rfl | hJp
      · rw [psm le_rfl]; rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl <;> simp
      · rw [psc hJp, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow']
        rcases Nat.lt_or_ge n (J + 2) with hlt | hge
        · have hf := Nat.fib_mono (by omega : n ≤ J + 1); have hp := Nat.fib_pos.2 h1
          rw [if_neg (by omega), sub_zero]; exact ih n h1 (by omega)
        · obtain rfl : n = J + 2 := by omega
          have hd := deg J hJp; have hf : Nat.fib (J + 2) = Nat.fib J + Nat.fib (J + 1) := Nat.fib_add_two
          have hp := Nat.fib_pos.2 hJp
          rw [if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            show Nat.fib (J + 2) - 1 - Nat.fib (J + 1) = Nat.fib J - 1 by omega, zero_sub]
          exact (ih J hJp (by omega)).neg
  intro n hn
  have hl := Nat.le_fib_add_one n; have hp := Nat.fib_pos.2 hn
  exact odd (Nat.fib n - 1 + 2) n hn (by omega)
