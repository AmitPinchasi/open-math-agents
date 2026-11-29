import OMAStatements.S_mo_308307
import Mathlib

open OMA.S_mo_308307

theorem OMA.solution : type_of% @OMA.S_mo_308307.main := by
  intro h
  obtain ⟨v, -, -, -, hd⟩ := h 5 (by decide)
  have z0 : (0 : ZMod 5) + 1 = 1 := rfl
  have z1 : (1 : ZMod 5) + 1 = 2 := rfl
  have z2 : (2 : ZMod 5) + 1 = 3 := rfl
  have z3 : (3 : ZMod 5) + 1 = 4 := rfl
  have z4 : (4 : ZMod 5) + 1 = 0 := rfl
  have h01 : det2 (edge v 0) (edge v 1) = 1 := hd 0
  have h12 : det2 (edge v 1) (edge v 2) = 1 := hd 1
  have h23 : det2 (edge v 2) (edge v 3) = 1 := hd 2
  have h34 : det2 (edge v 3) (edge v 4) = 1 := hd 3
  have h40 : det2 (edge v 4) (edge v 0) = 1 := hd 4
  have hs1 : (edge v 3).1 = -((edge v 0).1 + (edge v 1).1 + (edge v 2).1 + (edge v 4).1) := by
    simp only [edge, z0, z1, z2, z3, z4, Prod.fst_sub]; ring
  have hs2 : (edge v 3).2 = -((edge v 0).2 + (edge v 1).2 + (edge v 2).2 + (edge v 4).2) := by
    simp only [edge, z0, z1, z2, z3, z4, Prod.snd_sub]; ring
  let a := det2 (edge v 0) (edge v 2)
  let b := det2 (edge v 4) (edge v 1)
  have pl (u w : ℤ × ℤ) : det2 (edge v 0) (edge v 1) * det2 u w =
      det2 u (edge v 1) * det2 (edge v 0) w - det2 w (edge v 1) * det2 (edge v 0) u := by simp [det2]; ring
  have h03 : det2 (edge v 0) (edge v 3) = -a := by
    have : det2 (edge v 0) (edge v 3) + det2 (edge v 0) (edge v 1) + a - det2 (edge v 4) (edge v 0) = 0 := by
      simp only [a, det2, hs1, hs2]; ring
    linarith
  have h31 : det2 (edge v 3) (edge v 1) = -b := by
    have : det2 (edge v 3) (edge v 1) + det2 (edge v 0) (edge v 1) - det2 (edge v 1) (edge v 2) + b = 0 := by
      simp only [b, det2, hs1, hs2]; ring
    linarith
  have hp1 := pl (edge v 2) (edge v 3)
  have hp2 := pl (edge v 3) (edge v 4)
  rw [h01, h23, h03, h31, show det2 (edge v 2) (edge v 1) = -1 by simp [det2] at h12 ⊢; linarith] at hp1
  rw [h01, h34, h31, h03, show det2 (edge v 0) (edge v 4) = -1 by simp [det2] at h40 ⊢; linarith] at hp2
  have hab : a = b := by nlinarith
  have hq : a + a * a = 1 := by nlinarith
  have : a < 1 := by by_contra!; nlinarith
  have : -2 < a := by by_contra!; nlinarith [sq_nonneg (a + 2)]
  have : a = 0 ∨ a = -1 := by omega
  rcases this with h0 | h0 <;> simp [h0] at hq
