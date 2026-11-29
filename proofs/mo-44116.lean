import OMAStatements.S_mo_44116
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_44116.main := by
  intro h
  obtain ⟨p, hp⟩ := h (ZMod 2)
  let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 1]
  let ε : FreeAlgebra (ZMod 2) (Fin 2) →ₐ[ZMod 2] ZMod 2 := FreeAlgebra.lift (ZMod 2) 0
  have h0 (q : FreeAlgebra (ZMod 2) (Fin 2)) :
      FreeAlgebra.lift (ZMod 2) ![(0 : Matrix (Fin 1) (Fin 1) (ZMod 2)), 0] q =
        algebraMap (ZMod 2) (Matrix (Fin 1) (Fin 1) (ZMod 2)) (ε q) := by
    induction q using FreeAlgebra.induction with
    | grade0 r => simp [ε]
    | grade1 i => fin_cases i <;> simp [ε]
    | mul _ _ ha hb => simp [ha, hb]
    | add _ _ ha hb => simp [ha, hb]
  have hw (q : FreeAlgebra (ZMod 2) (Fin 2)) :
      ![1, 1] ᵥ* FreeAlgebra.lift (ZMod 2) ![A, B] q = ε q • ![1, 1] := by
    induction q using FreeAlgebra.induction with
    | grade0 r => ext j; fin_cases j <;> simp [ε, Algebra.algebraMap_eq_smul_one, vecMul, dotProduct]
    | grade1 i => fin_cases i <;> simp [ε, A, B] <;> decide
    | mul a b ha hb => rw [map_mul, map_mul, ← vecMul_vecMul, ha, smul_vecMul, hb, smul_smul, mul_comm]
    | add a b ha hb => simp [vecMul_add, add_smul, ha, hb]
  have hc : ε p = 0 := by
    have := congrArg (· 0) ((hp 1 0 0 ![1]).2 ⟨by simp, by simp⟩)
    simpa [h0, Algebra.algebraMap_eq_smul_one, smul_mulVec] using this
  have hex : ∀ Q : Matrix (Fin 2) (Fin 2) (ZMod 2), ![1, 1] ᵥ* Q = 0 → ∃ v, v ≠ 0 ∧ Q.mulVec v = 0 := by decide
  obtain ⟨v, hv0, hvP⟩ := hex _ (by simpa [hc] using hw p)
  exact (by decide : ∀ u : Fin 2 → ZMod 2, u ≠ 0 → ¬ (A.mulVec u = 0 ∧ B.mulVec u = 0)) v hv0 ((hp 2 A B v).1 hvP)
