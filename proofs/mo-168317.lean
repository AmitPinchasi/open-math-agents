import OMAStatements.S_mo_168317
import Mathlib

open Filter Set

private noncomputable def U (N : ℕ) : Set ℝ :=
  ⋃ (n : ℕ) (_ : N < n) (m : ℤ), Ioo ((m : ℝ) / n) ((m + 2⁻¹ ^ n) / n)

theorem OMA.solution : type_of% @OMA.S_mo_168317.main := by
  intro h
  let W : ℕ ⊕ ℚ → Set ℝ | .inl N => U N | .inr q => {(q : ℝ)}ᶜ
  have hd : Dense (⋂ i, W i) := dense_iInter_of_isOpen
    (by rintro (N | q); exacts [isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo, isOpen_compl_singleton])
    (by
      rintro (N | q)
      · rw [dense_iff_inter_open]
        rintro V hV ⟨y, hy⟩
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV y hy
        let n : ℕ := max (N + 1) (⌈2 / ε⌉₊ + 1)
        have hn : 0 < (n : ℝ) := by positivity
        have h2n : 2 / (n : ℝ) < ε := (div_lt_iff₀' hn).2 ((div_lt_iff₀ hε).1
          (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / ε⌉₊ < n by omega))))
        let m : ℤ := ⌊(n : ℝ) * y⌋ + 1
        let δ : ℝ := 2⁻¹ ^ (n + 1)
        have hδ0 : 0 < δ := by positivity
        have hδ1 : δ < 2⁻¹ ^ n := by dsimp [δ]; rw [pow_succ]; linarith [show (0 : ℝ) < 2⁻¹ ^ n by positivity]
        have hδlt : δ < 1 := lt_of_lt_of_le hδ1 (pow_le_one₀ (by norm_num) (by norm_num))
        have hm1 : (n : ℝ) * y < m := by exact_mod_cast Int.lt_floor_add_one ((n : ℝ) * y)
        have hm2 : (m : ℝ) ≤ (n : ℝ) * y + 1 := by push_cast [m]; linarith [Int.floor_le ((n : ℝ) * y)]
        let z : ℝ := (m + δ) / n
        have hzy : y < z := (lt_div_iff₀' hn).2 (by linarith)
        have hze : z < y + 2 / n := (div_lt_iff₀ hn).2 (by rw [add_mul, div_mul_cancel₀ _ hn.ne']; linarith [mul_comm y (n : ℝ)])
        refine ⟨z, hb (Metric.mem_ball.2 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)), ?_⟩
        simp only [W, U, mem_iUnion]
        exact ⟨n, by omega, m, div_lt_div_of_pos_right (by linarith) hn, div_lt_div_of_pos_right (by linarith) hn⟩
      · exact dense_compl_singleton (q : ℝ))
  obtain ⟨a, ha⟩ := hd.nonempty
  have hirr : Irrational a := by rintro ⟨q, rfl⟩; exact mem_iInter.1 ha (.inr q) rfl
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 (h a 2 hirr one_lt_two) 1)
  have haN := mem_iInter.1 ha (.inl N)
  simp only [W, U, mem_iUnion] at haN
  obtain ⟨n, hnN, m, hlo, hhi⟩ := haN
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 := (div_lt_iff₀' hn).1 hlo
  have h2 := (lt_div_iff₀' hn).1 hhi
  have hp : (2⁻¹ : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hf : Int.fract ((n : ℝ) * a) = (n : ℝ) * a - m := by
    rw [Int.fract, Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
  have hlt : (2 : ℝ) ^ n * Int.fract ((n : ℝ) * a) < 1 := calc
    (2 : ℝ) ^ n * Int.fract ((n : ℝ) * a) < (2 : ℝ) ^ n * 2⁻¹ ^ n :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num
  exact hlt.not_ge (hN n hnN.le)
