import OMAStatements.S_mo_90740
import Mathlib

open Matrix OMA.S_mo_90740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90740.main) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := of fun j _ => if j = 0 then 1 / 2 else 0
  let B : Matrix (Fin 3) (Fin 3) ℂ := R.map (↑)
  have hle : lambdaMax (B * Bᴴ) ≤ 3 / 4 := by
    have hA : B * Bᴴ = of fun i j => if i = 0 ∧ j = 0 then (3 / 4 : ℂ) else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> (simp [B, R, Matrix.mul_apply]; norm_num)
    rw [hA]; refine Real.sSup_le (fun μ ⟨v, hv, h⟩ => ?_) (by norm_num)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hi' := congrFun h i
    fin_cases i <;> (dsimp at hi; simp [mulVec, dotProduct, hi] at hi')
    · exact (Complex.ofReal_injective (by push_cast; exact hi'.symm)).le
    all_goals linarith
  have hsup : (3 / 2 : ℝ) ≤ ⨆ j : Fin 3, ∑ k : Fin 3, R j k :=
    le_trans (by simp [R]; norm_num) (le_ciSup (Set.finite_range _).bddAbove 0)
  have hinf : (⨅ k : Fin 3, ∑ j : Fin 3, R j k) = 1 / 2 := by
    rw [show (fun k : Fin 3 => ∑ j : Fin 3, R j k) = fun _ => 1 / 2 by funext k; simp [R], ciInf_const]
  have hnR : ∀ i j, ‖B i j‖ = R i j := fun i j => by fin_cases i <;> simp [B, R]
  rintro (h | h)
  · linarith [h 3 3 (by decide) (by decide) R]
  · have key := h 3 3 (by decide) (by decide) B
    simp only [hnR] at key; linarith
