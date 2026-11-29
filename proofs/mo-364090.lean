import OMAStatements.S_mo_364090
import Mathlib

open Polynomial OMA.S_mo_364090

theorem OMA.solution : type_of% @OMA.S_mo_364090.main := by
  classical
  intro p _
  obtain ⟨z, hz, -⟩ := hensels_lemma (show ‖(X ^ 2 - X + (C (p : ℤ) + C (p : ℤ)) : ℤ[X]).aeval (0 : ℤ_[p])‖ <
      ‖(X ^ 2 - X + (C (p : ℤ) + C (p : ℤ)) : ℤ[X]).derivative.aeval (0 : ℤ_[p])‖ ^ 2 by
    simp; rw [PadicInt.norm_lt_one_iff_dvd]; exact ⟨2, by ring⟩)
  have hzq : (z : ℚ_[p]) ^ 2 - z + 2 * p = 0 := by
    have h0 : ((z ^ 2 - z + ((p : ℤ_[p]) + p) : ℤ_[p]) : ℚ_[p]) = 0 := by rw [show z ^ 2 - z + ((p : ℤ_[p]) + p) = 0 by simpa using hz]; simp
    push_cast at h0; linear_combination h0
  have hw (q : ℚ) : (z : ℚ_[p]) ≠ q := fun h => by
    rw [h] at hzq
    have hq : q ^ 2 - q + 2 * p = 0 := Rat.cast_injective (α := ℚ_[p]) (by push_cast; exact hzq)
    have hp : (2 : ℚ) ≤ p := mod_cast (Fact.out : p.Prime).two_le
    nlinarith [sq_nonneg (q - 1 / 2)]
  have hs : LinearIndepOn ℚ id ({1, (z : ℚ_[p])} : Set ℚ_[p]) :=
    linearIndepOn_id_pair one_ne_zero fun a ha => hw a (by rw [← ha, Rat.smul_def, mul_one])
  let b := Module.Basis.extend hs
  let i1 : hs.extend (Set.subset_univ _) := ⟨1, hs.subset_extend _ (by simp)⟩
  let i2 : hs.extend (Set.subset_univ _) := ⟨z, hs.subset_extend _ (by simp)⟩
  let σ : ℚ_[p] ≃ₗ[ℚ] ℚ_[p] := b.equiv b (Equiv.swap i1 i2)
  have h1 : σ 1 = z := by simpa [σ, b, i1, i2] using b.equiv_apply i1 b (Equiv.swap i1 i2)
  have h2 : σ z = 1 := by simpa [σ, b, i1, i2] using b.equiv_apply i2 b (Equiv.swap i1 i2)
  refine ⟨ℚ_[p], inferInstance, fun a m => a * m, fun a m => σ (a * σ.symm m),
    ⟨fun a b m => by push_cast; ring, fun a m n => by ring, fun a b m => by push_cast; ring, fun m => by simp⟩,
    ⟨fun a b m => by push_cast; rw [add_mul, map_add], fun a m n => by rw [map_add, mul_add, map_add],
      fun a b m => by simp only [LinearEquiv.symm_apply_apply]; push_cast; rw [mul_assoc], fun m => by simp⟩,
    fun he => ?_⟩
  have hsq : (z : ℚ_[p]) * z = 1 := by
    have := congrFun (congrFun he z) z
    rwa [show σ.symm (z : ℚ_[p]) = 1 by rw [← h1]; simp, mul_one, h2] at this
  rcases mul_eq_zero.1 (by linear_combination hsq : ((z : ℚ_[p]) - 1) * (z + 1) = 0) with h | h
  · exact hw 1 (by push_cast; linear_combination h)
  · exact hw (-1) (by push_cast; linear_combination h)
