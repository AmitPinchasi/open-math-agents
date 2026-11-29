import OMAStatements.S_mo_310155
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_310155

theorem OMA.solution : type_of% @OMA.S_mo_310155.main := by
  intro j k hj hk
  have dn {n : ℕ} (hn : 0 < n) : (denom n : ℚ) ≠ 0 := by
    unfold denom; push_cast
    exact sub_ne_zero.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) hn.ne').ne'
  have da {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
      a r - a s = differenceNumerator r s / (denom r * denom s) := by
    unfold a differenceNumerator; rw [div_sub_div _ _ (dn hr) (dn hs)]; push_cast; ring
  have hd (x y : Fin 4 → ℚ) : (Matrix.of fun i => ![x i, y i, x i * y i, 1]).det =
      (x 0 - x 2) * (x 1 - x 3) * ((y 0 - y 1) * (y 2 - y 3)) -
      (x 0 - x 1) * (x 2 - x 3) * ((y 0 - y 2) * (y 1 - y 3)) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [Fin.succAbove, Fin.castSucc]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail]
    ring
  change (Matrix.of fun i => ![a (j i), a (k i), a (j i) * a (k i), 1]).det ≠ 0 ↔ _
  rw [hd, sub_ne_zero]
  simp only [da (hj _) (hj _), da (hk _) (hk _), div_mul_div_comm]
  have hj' (i : Fin 4) := dn (hj i)
  have hk' (i : Fin 4) := dn (hk i)
  rw [show (denom (j 0) : ℚ) * denom (j 2) * (denom (j 1) * denom (j 3)) *
        (denom (k 0) * denom (k 1) * (denom (k 2) * denom (k 3))) =
      denom (j 0) * denom (j 1) * (denom (j 2) * denom (j 3)) *
        (denom (k 0) * denom (k 2) * (denom (k 1) * denom (k 3))) by ring,
    ne_eq, div_left_inj' (mul_ne_zero (mul_ne_zero (mul_ne_zero (hj' 0) (hj' 1)) (mul_ne_zero (hj' 2) (hj' 3)))
      (mul_ne_zero (mul_ne_zero (hk' 0) (hk' 2)) (mul_ne_zero (hk' 1) (hk' 3))))]
  exact_mod_cast Iff.rfl
