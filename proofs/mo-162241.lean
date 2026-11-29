import OMAStatements.S_mo_162241
import Mathlib

open Finset OMA.S_mo_162241

theorem OMA.solution : type_of% @OMA.S_mo_162241.main := by
  classical
  intro m k B c
  have cert (w : Fin m → ℕ) (dom : ∀ j, c j ≤ ∑ i ∈ B j, w i) : IdentityOptimal B w c :=
    fun s x _ hx hf => by
      calc (∑ i, (w i : ℝ) * s i) + ∑ j, (c j : ℝ) * x j
        _ ≤ (∑ i, (w i : ℝ) * s i) + ∑ j, ∑ i, if i ∈ B j then (w i : ℝ) * x j else 0 :=
          add_le_add le_rfl <| sum_le_sum fun j _ => by
            simpa [sum_ite_mem, sum_mul] using mul_le_mul_of_nonneg_right (by exact_mod_cast dom j : (c j : ℝ) ≤ ∑ i ∈ B j, (w i : ℝ)) (hx j)
        _ = ∑ i, (w i : ℝ) := by
          rw [sum_comm (s := (univ : Finset (Fin k))), ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by simpa [mul_add, mul_sum, mul_ite] using congrArg ((w i : ℝ) * ·) (hf i)
  refine ⟨cert, fun M d _ hc hd => ?_⟩
  let ms (j : Fin k) := ((univ : Finset (Fin m)) \ B j).powerset
  have sub : failures B c M ⊆ univ.biUnion ms := fun H hH => by
    by_contra hn
    refine (mem_filter.1 hH).2 (cert _ fun j => ?_)
    obtain ⟨i, hi, hHi⟩ : ∃ i ∈ B j, i ∈ H := by
      by_contra! nh
      exact hn (mem_biUnion.2 ⟨j, mem_univ _, mem_powerset.2 fun i hi => mem_sdiff.2 ⟨mem_univ _, fun hb => nh i hb hi⟩⟩)
    exact (hc j).2.trans (by simpa [rowCost, hHi] using single_le_sum (f := rowCost M H) (fun _ _ => Nat.zero_le _) hi)
  exact (card_le_card sub).trans <| card_biUnion_le.trans <| (sum_le_sum fun j _ => by
    simpa [ms, card_sdiff_of_subset (subset_univ _)] using Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (hd j) _)).trans_eq (by simp)
