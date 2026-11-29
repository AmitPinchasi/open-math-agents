import OMAStatements.S_mo_133807
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open Matrix

private noncomputable def cf : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ where
  toFun t := !![0, t.1, t.2; t.1, 0, 0; t.2, 0, 0]
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp

private noncomputable def df : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun t := !![t.1, 0; 0, t.2]
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133807.main) := by
  intro h
  obtain ⟨C, hC⟩ := h 3 2 (LinearMap.range cf) (LinearMap.range df)
    (by rintro _ ⟨t, rfl⟩; ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by rintro _ ⟨t, rfl⟩; ext i j; fin_cases i <;> fin_cases j <;> rfl)
    ⟨!![1, 0, 0; 0, 0, 1], !![0, 1; 1, 0; 0, 0], by
      rintro _ ⟨t, rfl⟩; refine ⟨cf t, ⟨t, rfl⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [cf, df, Matrix.mul_apply, Fin.sum_univ_three]⟩
  let v (t : ℂ × ℂ) (i : Fin 2) := C i 1 * t.1 + C i 2 * t.2
  have ef (t : ℂ × ℂ) (i j : Fin 2) : (C * cf t * C.transpose) i j = C i 0 * v t j + v t i * C j 0 := by
    simp [cf, v, Matrix.mul_apply, Fin.sum_univ_three]; ring
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hC (df (1, 0)) ⟨(1, 0), rfl⟩
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := hC (df (0, 1)) ⟨(0, 1), rfl⟩
  have hb11 : C 1 0 * v b 1 + v b 1 * C 1 0 = 1 := (ef b 1 1).symm.trans (congrArg (· 1 1) hb)
  have hc : C 1 0 ≠ 0 := fun hz => by simp [hz] at hb11
  have ha11 : C 1 0 * v a 1 + v a 1 * C 1 0 = 0 := (ef a 1 1).symm.trans (by simpa [df] using congrArg (· 1 1) ha)
  have ha01 := (ef a 0 1).symm.trans (congrArg (· 0 1) ha)
  have ha00 : C 0 0 * v a 0 + v a 0 * C 0 0 = 1 := (ef a 0 0).symm.trans (congrArg (· 0 0) ha)
  have hv1 : v a 1 = 0 := (mul_eq_zero.1 (show C 1 0 * v a 1 = 0 by linear_combination (1 / 2 : ℂ) * ha11)).resolve_left hc
  have hv0 : v a 0 = 0 := (mul_eq_zero.1 (by simpa [df, hv1] using ha01)).resolve_right hc
  simp [hv0] at ha00
