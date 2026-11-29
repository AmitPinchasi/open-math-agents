import OMAStatements.S_arxiv_2209_07056

open OMA.S_arxiv_2209_07056 Finset PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_07056.main) := by
  intro h
  let fac (m : ℕ) : PowerSeries ℕ := (1 + X ^ m) * geom m * geom ((2 * 1 + 1) * m)
  have gz (m : ℕ) : constantCoeff (geom m) = 1 := by rw [← coeff_zero_eq_constantCoeff]; simp [geom]
  have fz {m : ℕ} (hm : m ≠ 0) : constantCoeff (fac m) = 1 := by simp [fac, gz, hm]
  have cg (Q : PowerSeries ℕ) (n : ℕ) : coeff n (geom 1 * Q) = ∑ i ∈ range (n + 1), coeff i Q := by
    rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [geom]
  obtain ⟨N, hN⟩ := h 1 le_rfl 1 le_rfl
  let n := max N 1
  have hn : 1 ≤ n := le_max_right _ _
  let Q : PowerSeries ℕ := (1 + X) * geom 3 * ∏ m ∈ Icc 2 n, fac m
  have hQ : (∏ m ∈ Icc 1 n, fac m) = geom 1 * Q := by
    rw [show Icc 1 n = insert 1 (Icc 2 n) by ext; simp; omega, prod_insert (by simp)]
    simp only [fac, pow_one, Q]; ring
  have hq : constantCoeff Q = 1 := by
    simp only [Q, map_mul, map_add, map_one, constantCoeff_X, add_zero, gz, mul_one, one_mul, map_prod]
    exact prod_eq_one fun m hm => fz (by have := (mem_Icc.1 hm).1; omega)
  have hd0 : 0 < Delta 1 n := by
    change 0 < coeff n (∏ m ∈ Icc 1 n, fac m); rw [hQ, cg]
    have hl := single_le_sum (f := fun i => coeff i Q) (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.zero_lt_succ n))
    rw [coeff_zero_eq_constantCoeff, hq] at hl; exact (by decide : 0 < 1).trans_le hl
  have hd1 : Delta 1 n ≤ Delta 1 (n + 1) := by
    change coeff n (∏ m ∈ Icc 1 n, fac m) ≤ coeff (n + 1) (∏ m ∈ Icc 1 (n + 1), fac m)
    rw [show Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) by ext; simp; omega, prod_insert (by simp), mul_comm (fac _), hQ]
    refine (show coeff n (geom 1 * Q) ≤ coeff (n + 1) (geom 1 * Q) by
      rw [cg, cg]; exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => Nat.zero_le _).trans ?_
    nth_rw 2 [coeff_mul]
    simpa [coeff_zero_eq_constantCoeff, fz (Nat.succ_ne_zero n)] using
      single_le_sum (f := fun ij : ℕ × ℕ => coeff ij.1 (geom 1 * Q) * coeff ij.2 (fac (n + 1))) (fun _ _ => Nat.zero_le _) (by simp : (n + 1, 0) ∈ antidiagonal (n + 1))
  have hneg := hN n (le_max_left _ _)
  simp [D] at hneg
  linarith [Real.log_le_log (by exact_mod_cast hd0 : (0 : ℝ) < Delta 1 n) (by exact_mod_cast hd1 : (Delta 1 n : ℝ) ≤ Delta 1 (n + 1))]
