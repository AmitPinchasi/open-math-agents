import OMAStatements.S_mo_350570
import Mathlib

open Matrix OMA.S_mo_350570

theorem OMA.solution : type_of% @OMA.S_mo_350570.main := by
  intro m n A b c D hD xs hxs hmin x hx
  let g := c + xs ᵥ* D
  let d := x - xs
  let q := d ⬝ᵥ (D *ᵥ d)
  have key {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 ≤ g ⬝ᵥ d + t / 2 * q := by
    have hf : Feasible A b (xs + t • d) :=
      ⟨fun i => by
        have : (A *ᵥ (xs + t • d)) i = (1 - t) * (A *ᵥ xs) i + t * (A *ᵥ x) i := by
          simp [d, mulVec_add, mulVec_smul, mulVec_sub]; ring
        nlinarith [hxs.1 i, hx.1 i],
       fun j => by
        have : (xs + t • d) j = (1 - t) * xs j + t * x j := by simp [d]; ring
        nlinarith [hxs.2 j, hx.2 j]⟩
    have hq := hmin _ hf
    have h1 : d ⬝ᵥ (D *ᵥ xs) = (xs ᵥ* D) ⬝ᵥ d := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hD.eq, dotProduct_mulVec]
    have he : Q c D (xs + t • d) - Q c D xs = t * (g ⬝ᵥ d + t / 2 * q) := by
      simp only [Q, g, q, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [h1, dotProduct_mulVec xs D d]; ring
    exact (mul_nonneg_iff_of_pos_left ht0).1 (by linarith)
  by_contra! hneg
  have hgd : g ⬝ᵥ d < 0 := by dsimp [d]; rw [dotProduct_sub]; linarith
  let t := min (1 / 2) (-(g ⬝ᵥ d) / (|q| + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hk := key ht0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have ht2 : t * (|q| + 1) ≤ -(g ⬝ᵥ d) := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith [le_abs_self q, abs_nonneg q]
