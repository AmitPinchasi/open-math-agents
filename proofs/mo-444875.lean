import OMAStatements.S_mo_444875
import Mathlib

open OMA.S_mo_444875

theorem OMA.solution : type_of% @OMA.S_mo_444875.main := by
  intro n W y x
  let bS (z : Fin n → Bool) (i : Fin n) := decide (0 < bit (y i) * W.mulVec (bit ∘ z) i)
  let bT (z : Fin n → Bool) (i : Fin n) := decide (0 ≤ bit (y i) * W.mulVec (bit ∘ z) i)
  have hf (z) : feasible W y z (bS z) (bT z) := fun _ => ⟨of_decide_eq_true, of_decide_eq_true⟩
  have hpt (b : Bool) (v : ℝ) :
      ((if decide (0 < bit b * v) = true then (1 : ℝ) else 0) +
        (if decide (0 ≤ bit b * v) = true then 3 else 0)) = 4 - (sign0 v - bit b) ^ 2 := by
    cases b <;> simp only [bit, sign0, Bool.false_eq_true, ite_true, ite_false, decide_eq_true_eq] <;>
      split_ifs <;> linarith
  have hsc (z) : score (bS z) (bT z) = 4 * n - loss W y z := by
    rw [score, loss, show (4 : ℝ) * n = ∑ _ : Fin n, 4 by simp [mul_comm], ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hpt (y i) _
  have hb (z U V) (h : feasible W y z U V) : score U V ≤ score (bS z) (bT z) := by
    refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
    · cases hU : U i <;> (simp [bS, (h i).1, hU]; try split_ifs <;> norm_num)
    · cases hV : V i <;> (simp [bT, (h i).2, hV]; try split_ifs <;> norm_num)
  exact ⟨fun hm => ⟨bS x, bT x, hf x, fun z U V h => by linarith [hb z U V h, hsc z, hsc x, hm z]⟩,
    fun ⟨S, T, h1, hm⟩ z => by linarith [hm z (bS z) (bT z) (hf z), hb x S T h1, hsc z, hsc x]⟩
