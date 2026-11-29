import OMAStatements.S_oeis_a357198

open Finset OMA.S_oeis_a357198

theorem OMA.solution : type_of% @OMA.S_oeis_a357198.main := by
  intro n h
  have halt (i j : Fin 6) (k l : Fin n) (hkl : k < l) :
      alternating (i, k) (i + 1, k) (j, l) (j + 1, l) ↔ i = j ∨ i = j + 1 := by
    fin_cases i <;> fin_cases j <;> simp [alternating, between, before, hkl, hkl.le]
  have hcp : (crossPairs n).card = 12 * n.choose 2 := by
    have he : crossPairs n = ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1 = p.2 ∨ p.1 = p.2 + 1) ×ˢ
        ((univ : Finset (Fin n)) ×ˢ univ).filter fun p => p.1 < p.2 := by
      ext c; simp only [crossPairs, mem_filter, mem_univ, true_and, mem_product]
      by_cases hk : c.2.1 < c.2.2 <;> simp [hk, halt, and_comm]
    rw [he, card_product, card_product_filter_lt]
    have : ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1 = p.2 ∨ p.1 = p.2 + 1).card = 12 := by decide
    simp [this]
  have hcuts (e : Label n) : (cuts n e).card = ((crossPairs n).filter (incident e)).card :=
    card_image_iff.mpr (h.mono (filter_subset _ _))
  have hinc : ∑ e : Label n, ((crossPairs n).filter (incident e)).card = 2 * (crossPairs n).card := by
    have hd := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (univ : Finset (Label n))) (t := crossPairs n) (r := incident)
    change (∑ e : Label n, ((crossPairs n).filter (incident e)).card) =
      ∑ c ∈ crossPairs n, ((univ : Finset (Label n)).filter (fun e => incident e c)).card at hd
    rw [hd, show ∑ c ∈ crossPairs n, ((univ : Finset (Label n)).filter (fun e => incident e c)).card =
        ∑ _c ∈ crossPairs n, 2 from sum_congr rfl fun c hc => by
      have hk : c.2.1 < c.2.2 := (mem_filter.mp hc).2.1
      have hn : (c.1.1, c.2.1) ≠ (c.1.2, c.2.2) := fun hh => hk.ne (congrArg Prod.snd hh)
      rw [show (univ : Finset (Label n)).filter (fun e => incident e c) =
        {(c.1.1, c.2.1), (c.1.2, c.2.2)} by ext e; rw [Finset.mem_filter]; simp [incident]]
      simp [hn]]
    simp [mul_comm]
  simp only [a, hcuts, sum_add_distrib, hinc, hcp, sum_const, card_univ, smul_eq_mul, mul_one,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h2c : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at h2c
    have : 2 * (12 * (m + 1).choose 2) = 12 * ((m + 1) * m) := by linarith [h2c]
    ring_nf at this ⊢; omega
