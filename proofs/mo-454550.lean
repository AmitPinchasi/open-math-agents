import OMAStatements.S_mo_454550
import Mathlib

open OMA.S_mo_454550

theorem OMA.solution : type_of% @OMA.S_mo_454550.main := by
  intro F hF hpos n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let L x := Real.log (F x)
  simp only [a, b, Nat.add_sub_cancel]
  rw [show (fun x => x ^ k * Real.log (F x)) = (· ^ k) * L from rfl,
    iteratedDeriv_mul (show ContDiff ℝ (k + 1 : ℕ) (· ^ k) from contDiff_id.pow k).contDiffAt
      ((hF (k + 1)).log fun x => (hpos x).ne').contDiffAt,
    Finset.sum_range_succ]
  simp only [iteratedDeriv_pow, one_pow, mul_one, Nat.descFactorial_of_lt (Nat.lt_succ_self k),
    Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : ((k + 1).choose i : ℝ) * k.descFactorial i / k.factorial = (k + 1) * k.choose i / (k + 1 - i).factorial := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.2 k.factorial_pos.ne') (Nat.cast_ne_zero.2 (k + 1 - i).factorial_pos.ne')]
    exact_mod_cast mul_right_cancel₀ (mul_ne_zero i.factorial_pos.ne' (k - i).factorial_pos.ne') <| by
      calc (k + 1).choose i * k.descFactorial i * (k + 1 - i).factorial * (i.factorial * (k - i).factorial)
          = ((k + 1).choose i * i.factorial * (k + 1 - i).factorial) * (k.descFactorial i * (k - i).factorial) := by ring
        _ = (k + 1) * k.factorial * k.factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial (by omega), Nat.factorial_succ, mul_comm (k.descFactorial i), Nat.factorial_mul_descFactorial hi']
        _ = (k + 1) * (k.choose i * i.factorial * (k - i).factorial) * k.factorial := by rw [Nat.choose_mul_factorial_mul_factorial hi']
        _ = (k + 1) * k.choose i * k.factorial * (i.factorial * (k - i).factorial) := by ring
  push_cast
  calc 1 / (k.factorial : ℝ) * (((k + 1).choose i : ℝ) * k.descFactorial i * iteratedDeriv (k + 1 - i) L 1)
      = ((k + 1).choose i : ℝ) * k.descFactorial i / k.factorial * iteratedDeriv (k + 1 - i) L 1 := by ring
    _ = (k + 1) * (k.choose i * iteratedDeriv (k + 1 - i) L 1 / (k + 1 - i).factorial) := by rw [hc]; ring
