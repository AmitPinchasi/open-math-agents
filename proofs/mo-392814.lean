import OMAStatements.S_mo_392814
import Mathlib

open Matrix OMA.S_mo_392814

theorem OMA.solution : type_of% @OMA.S_mo_392814.main := by
  have h1 (n d : ℕ) (P : Matrix (Fin n) (Fin d) ℝ) :
      (normalizeRows P)ᵀ * normalizeRows P = Pᵀ * diagonal (fun i => ((rowNorm P i)⁻¹) ^ 2) * P := by
    have hN : normalizeRows P = diagonal (fun i => (rowNorm P i)⁻¹) * P := by
      ext i j; simp [normalizeRows, diagonal_mul, div_eq_mul_inv, mul_comm]
    rw [hN, transpose_mul, diagonal_transpose, Matrix.mul_assoc Pᵀ, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal, ← Matrix.mul_assoc]; simp [sq]
  refine ⟨fun n d P _ => h1 n d P, ?_⟩
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 10]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![3, -8; 4, 6]
  refine ⟨P, Q, fun i => ⟨Real.sqrt_pos.2 (by fin_cases i <;> norm_num [P, Fin.sum_univ_two]),
      Real.sqrt_pos.2 (by fin_cases i <;> norm_num [Q, Fin.sum_univ_two])⟩,
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Q, mul_apply, Fin.sum_univ_two], ?_⟩
  have sqn (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) : ((rowNorm M i)⁻¹) ^ 2 = (∑ j, M i j ^ 2)⁻¹ := by
    rw [inv_pow, rowNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [h1, h1]
  simp only [det_mul, det_transpose, det_diagonal, Fin.prod_univ_two, sqn, det_fin_two_of, Fin.sum_univ_two, P, Q]
  norm_num
