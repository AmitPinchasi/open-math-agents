import OMAStatements.S_mo_134017

open OMA.S_mo_134017

theorem OMA.solution : type_of% @OMA.S_mo_134017.main := by
  have step {N ε x : ℝ} (hN : 1 ≤ N) (he : 0 < ε) (he' : ε < 1) (hx : 1 ≤ x) (hx' : x ≤ N) :
      let y := x - ε ^ 2 / (2 * N) * x * (x - 1) + ε ^ 3 / (6 * N ^ 2) * x * (x - 1) * (x - 2)
      1 ≤ y ∧ y ≤ x ∧ x - 1 ≤ 3 / ε ^ 2 * N * (Real.log x - Real.log y) := by
    let y := x - ε ^ 2 / (2 * N) * x * (x - 1) + ε ^ 3 / (6 * N ^ 2) * x * (x - 1) * (x - 2)
    change 1 ≤ y ∧ y ≤ x ∧ x - 1 ≤ 3 / ε ^ 2 * N * (Real.log x - Real.log y)
    have hNp : 0 < N := by linarith
    have hxp : 0 < x := by linarith
    let t := ε * (x - 2) / N
    have ht : -1 ≤ t := (le_div_iff₀ hNp).2 (by nlinarith [mul_nonneg he.le (sub_nonneg.2 hx)])
    have ht' : t ≤ 1 := (div_le_iff₀ hNp).2 (by nlinarith [mul_nonneg (sub_nonneg.2 he'.le) hxp.le])
    let b := ε ^ 2 * (3 - t) / 6
    have hb : ε ^ 2 / 3 ≤ b := by dsimp [b]; nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.2 ht')]
    have hb' : b ≤ 1 := by dsimp [b]; nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ t + 1), mul_nonneg he.le (sub_nonneg.2 he'.le)]
    have hb0 : 0 ≤ b := le_trans (by positivity) hb
    have hbx : b * x ≤ N := (mul_le_mul_of_nonneg_right hb' hxp.le).trans (by linarith)
    have hy : y = x - b * x / N * (x - 1) := by dsimp [y, b, t]; field_simp; ring
    have hy1 : 1 ≤ y := by rw [hy]; nlinarith [mul_nonneg (sub_nonneg.2 ((div_le_one hNp).2 hbx)) (sub_nonneg.2 hx)]
    refine ⟨hy1, by rw [hy]; exact sub_le_self _ (by positivity), ?_⟩
    have hyp : 0 < y := by linarith
    have hl := Real.log_le_sub_one_of_pos (div_pos hyp hxp)
    rw [Real.log_div hyp.ne' hxp.ne', show y / x = 1 - b * (x - 1) / N by rw [hy]; field_simp] at hl
    have hlog : b * (x - 1) ≤ (Real.log x - Real.log y) * N := (div_le_iff₀ hNp).1 (by linarith)
    have h3 : (x - 1) * ε ^ 2 ≤ 3 * ((Real.log x - Real.log y) * N) :=
      by nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.2 hx)]
    exact ((le_div_iff₀ (sq_pos_of_pos he)).2 h3).trans_eq (by ring)
  intro ε he he'
  refine ⟨3 / ε ^ 2, by positivity, fun N hN => ?_⟩
  have hn : (1 : ℝ) ≤ N := mod_cast hN
  have bds (k : ℕ) : 1 ≤ term N ε k ∧ term N ε k ≤ N := by
    induction k with
    | zero => exact ⟨hn, le_rfl⟩
    | succ k ih => exact ⟨(step hn he he' ih.1 ih.2).1, (step hn he he' ih.1 ih.2).2.1.trans ih.2⟩
  let K := 3 / ε ^ 2 * (N : ℝ)
  have pb (k : ℕ) : ∑ j ∈ Finset.range k, (term N ε j - 1) ≤ K * (Real.log N - Real.log (term N ε k)) := by
    induction k with
    | zero => simp [term]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hs : term N ε k - 1 ≤ K * (Real.log (term N ε k) - Real.log (term N ε (k + 1))) :=
        (step hn he he' (bds k).1 (bds k).2).2.2
      linarith
  have tb (k : ℕ) : ∑ j ∈ Finset.range k, (term N ε j - 1) ≤ K * Real.log N :=
    (pb k).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg (bds k).1)) (by positivity))
  have nn (k : ℕ) := sub_nonneg.2 (bds k).1
  exact ⟨summable_of_sum_range_le nn tb, Real.tsum_le_of_sum_range_le nn tb⟩
