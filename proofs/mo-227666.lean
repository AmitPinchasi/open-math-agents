import OMAStatements.S_mo_227666
import Mathlib

open OMA.S_mo_227666

private def wk (s : Fin 8) (b : ℕ → Bool) : ℕ → Fin 8
  | 0 => s
  | k + 1 => ⟨(2 * (wk s b k).1 + if b k then 1 else 0) % 8, Nat.mod_lt _ (by decide)⟩

private def cand (p : Fin 8 × (Fin 5 → Bool)) (i : Fin 6) : Fin 8 :=
  wk p.1 (fun k => if h : k < 5 then p.2 ⟨k, h⟩ else false) i.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227666.main) := by
  intro h
  have hf : Finset.univ.filter (IsCycleWalk 3 6) =
      ((Finset.univ : Finset (Fin 8 × (Fin 5 → Bool))).image cand).filter (IsCycleWalk 3 6) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hc => ⟨⟨(c 0, fun i => decide ((c ⟨i.1 + 1, by omega⟩).1 = (2 * (c ⟨i.1, by omega⟩).1 + 1) % 8)), ?_⟩, hc⟩, And.right⟩
    have key (k : ℕ) : ∀ hk : k < 6, wk (c 0) (fun k => if h : k < 5 then
        decide ((c ⟨k + 1, by omega⟩).1 = (2 * (c ⟨k, by omega⟩).1 + 1) % 8) else false) k = c ⟨k, hk⟩ := by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have ha := hc.2 ⟨k, by omega⟩
        rw [show finRotate 6 ⟨k, by omega⟩ = ⟨k + 1, hk⟩ by
          ext; rw [coe_finRotate_of_ne_last]; simp [Fin.ext_iff, Fin.last]; omega] at ha
        have hk5 : k < 5 := by omega
        ext; simp only [wk, ih (by omega), dite_eq_left_iff.2 fun h => (h hk5).elim]
        by_cases h1 : (c ⟨k + 1, hk⟩).1 = (2 * (c ⟨k, by omega⟩).1 + 1) % 8
        · simp [h1]
        · simp only [h1, decide_false, Bool.false_eq_true, ite_false, add_zero]
          exact (ha.resolve_right h1).symm
    funext i; exact key i.1 i.2
  have hn : numCycles 3 6 = 3 := by
    unfold numCycles; rw [hf]; decide +kernel
  have h3 := h 3 (by decide)
  rw [show 2 ^ 3 - 2 = 6 from rfl, hn] at h3
  norm_num at h3
