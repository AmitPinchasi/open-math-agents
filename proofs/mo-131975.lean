import OMAStatements.S_mo_131975
import Mathlib

open OMA.S_mo_131975

private lemma dz {g : ℕ → ℝ} (hg : ∀ j, g j = 0) (nd : ℕ → ℝ) : ∀ n i, dividedDifference g nd n i = 0
  | 0, i => hg i
  | n + 1, i => by simp [dividedDifference, dz hg nd n]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_131975.main) := by
  intro h
  let α := Real.sqrt 2 - 1
  let f (x : ℝ) : ℝ := if x = α then 1 else 0
  obtain ⟨p, hd, hp⟩ := h 0 f fun m _ => dz (fun j => ite_eq_right_iff.2 fun hj =>
    (irrational_sqrt_two ⟨(j : ℚ) / m + 1, by simp only [zero_add] at hj; push_cast; linarith⟩).elim) _ _ _
  have h0 := hp 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hp α ⟨sub_nonneg.2 (Real.one_le_sqrt.2 (by norm_num)),
    by linarith [Real.sqrt_le_iff.2 ⟨by norm_num, show (2 : ℝ) ≤ 2 ^ 2 by norm_num⟩]⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)] at h0 h1
  have ha : (0 : ℝ) ≠ α := ne_of_lt (sub_pos.2 (Real.lt_sqrt_of_sq_lt (by norm_num)))
  simp [f, ha] at h0 h1
  linarith
