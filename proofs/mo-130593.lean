import OMAStatements.S_mo_130593
import Mathlib

open OMA.S_mo_130593

theorem OMA.solution : type_of% @OMA.S_mo_130593.main := by
  classical
  have sc (m n : ℕ) : (Finset.univ.filter fun A : Finset (Fin m) => n = A.card).card = m.choose n := by
    rw [show (Finset.univ.filter fun A : Finset (Fin m) => n = A.card) = Finset.univ.powersetCard n by
      ext; simp [eq_comm]]; simp
  have bs (m t : ℕ) : (∑ A : Finset (Fin m), PowerSeries.monomial A.card (if A.card < t then 1 else 0 : ℕ)) = batch m t := by
    ext n; simp only [batch, map_sum, PowerSeries.coeff_monomial]
    trans ∑ A : Finset (Fin m), if n = A.card then (if n < t then 1 else 0) else 0
    · exact Finset.sum_congr rfl fun A _ => by by_cases h : n = A.card <;> simp [h]
    · by_cases h : n < t <;> simp [h, sc, Finset.sum_ite_eq]
  have lc (b m k t : ℕ) : layouts b m k t = PowerSeries.coeff k ((batch m t) ^ b) := by
    rw [← bs, Finset.sum_pow', Fintype.piFinset_univ]
    simp only [map_sum, PowerSeries.prod_monomial, PowerSeries.coeff_monomial, layouts]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : (∑ i, (x i).card) = k <;> by_cases h2 : ∀ i, (x i).card < t
    · simp [h1, h2]
    · obtain ⟨i, hi⟩ := not_forall.1 h2
      simp only [h1, ite_true, h2, and_false, ite_false]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    all_goals simp [h1, Ne.symm h1]
  have fb (m : ℕ) : batch m (m + 1) = (1 + PowerSeries.X) ^ m := by
    rw [add_comm (1 : PowerSeries ℕ), add_pow, batch]
    exact Finset.sum_congr rfl fun j _ => by simp [PowerSeries.monomial_eq_C_mul_X_pow, mul_comm]
  intro b m k t _ hk
  refine ⟨by rw [lc, lc, fb, ← pow_mul, mul_comm m b, ← fb]; unfold batch; simp [map_sum, PowerSeries.coeff_monomial, Finset.sum_ite_eq, Nat.lt_succ_of_le hk],
    fun z => ?_⟩
  have hw : (∑ A : Finset (Fin m), if A.card < t then z ^ A.card else 0) = ∑ j ∈ Finset.range t, m.choose j * z ^ j := by
    rw [show (∑ A : Finset (Fin m), if A.card < t then z ^ A.card else 0) =
      ∑ A : Finset (Fin m), ∑ j ∈ Finset.range t, if j = A.card then z ^ j else 0 by simp, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp [← Finset.sum_filter, sc]
  rw [← hw, Finset.sum_pow', Fintype.piFinset_univ, layouts, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with h
  · simp [h.2, ← Finset.prod_pow_eq_pow_sum, ← h.1]
  · simp
