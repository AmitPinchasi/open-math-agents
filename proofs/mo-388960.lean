import OMAStatements.S_mo_388960
import Mathlib

open OMA.S_mo_388960

private abbrev E := Fin 3 → ℝ
private def vert (b : Fin 3 → Bool) : E := fun j => if b j then 1 else -1
private noncomputable def sgn (v : E) : Fin 3 → Bool := fun j => decide (0 < v j)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388960.main) := by
  classical
  intro h
  obtain ⟨e, he⟩ := h E
  have nv (b : Fin 3 → Bool) : ‖vert b‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by unfold vert; split_ifs <;> simp)
    (le_trans (by unfold vert; split_ifs <;> simp) (norm_le_pi_norm (vert b) 0))
  let B : Finset (Fin 3 → Bool) :=
    Finset.univ.image (fun p : Fin (Module.finrank ℝ E) × Bool =>
      if p.2 then sgn (e p.1) else fun j => !(sgn (e p.1) j))
  have hB : B.card < (Finset.univ : Finset (Fin 3 → Bool)).card :=
    (Finset.card_image_le).trans_lt (by simp [Fintype.card_prod])
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine he ⟨vert b, nv b, fun i t ht => ht.lt_or_eq.resolve_left fun hlt => hb ?_⟩
  have hj (j : Fin 3) : |vert b j + t * e i j| < 1 := by
    simpa [Real.norm_eq_abs] using (pi_norm_lt_iff zero_lt_one).1 hlt j
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · refine Finset.mem_image.2 ⟨(i, true), Finset.mem_univ _, funext fun j => ?_⟩
    have := abs_lt.mp (hj j)
    simp only [ite_true, sgn]
    cases hb' : b j <;> simp [vert, hb'] at this <;> by_cases hv : 0 < e i j <;> simp [hv]
    · nlinarith [mul_neg_of_neg_of_pos ht0 hv]
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos ht0.le (not_lt.mp hv)]
  · simp [nv] at hlt
  · refine Finset.mem_image.2 ⟨(i, false), Finset.mem_univ _, funext fun j => ?_⟩
    have := abs_lt.mp (hj j)
    simp only [Bool.false_eq_true, ite_false, sgn]
    cases hb' : b j <;> simp [vert, hb'] at this <;> by_cases hv : 0 < e i j <;> simp [hv]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ht0.le (not_lt.mp hv)]
    · nlinarith [mul_pos ht0 hv]
