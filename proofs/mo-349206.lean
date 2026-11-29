import OMAStatements.S_mo_349206
import Mathlib

open Matrix OMA.S_mo_349206
open scoped NNReal

private noncomputable def lyap {n : ℕ} (A : Sq n) : (Fin n → ℝ) →ₗ[ℝ] Sq n where
  toFun p := Aᵀ * diagonal p * A - diagonal p
  map_add' p q := by
    change _ * diagonal (fun i => p i + q i) * _ - diagonal (fun i => p i + q i) = _
    rw [← diagonal_add, mul_add, add_mul]; abel
  map_smul' _ _ := by simp [smul_sub]

theorem OMA.solution : type_of% @OMA.S_mo_349206.main := by
  classical
  intro n A b
  let V := generator A b
  have bal (w : Option (Fin n) → ℝ) : ∑ i, w i • V i = lyap A (w ∘ some) - w none • vecMulVec b b := by
    have hd : ∑ i : Fin n, w (some i) • Pi.single i (1 : ℝ) = w ∘ some := by
      ext r; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [Fintype.sum_option]
    simp only [V, generator, smul_neg]
    change -(w none • vecMulVec b b) + ∑ i, w (some i) • lyap A (Pi.single i 1) = _
    simp only [← map_smul, ← map_sum, hd]; abel
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨p, hp, h⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩
  · let w : Option (Fin n) → ℝ := fun i => i.elim 1 p
    have hw (i) : 0 < w i := by cases i <;> simp [w, hp]
    obtain ⟨j, hj⟩ := Finite.exists_min w
    have hz : ∑ i, w i • V i = 0 := by rw [bal]; simpa [lyap, w, Function.comp_def] using sub_eq_zero.2 h
    refine ⟨fun i => ⟨w i / w j - 1, sub_nonneg.2 ((one_le_div (hw j)).2 (hj i))⟩, ?_⟩
    change ∑ i, (w i / w j - 1) • V i = -∑ i, V i
    simp_rw [div_eq_inv_mul, sub_smul, mul_smul, one_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hz, smul_zero, zero_sub]
  · let w (i) : ℝ := (c i : ℝ) + 1
    have hw (i) : 0 < w i := by dsimp [w]; positivity
    have hz : ∑ i, w i • V i = 0 := by
      simp_rw [w, add_smul, one_smul, Finset.sum_add_distrib]
      exact (congrArg (· + ∑ x, V x) hc).trans (neg_add_cancel _)
    rw [bal, sub_eq_zero] at hz
    refine ⟨(w none)⁻¹ • (w ∘ some), fun i => mul_pos (inv_pos.2 (hw none)) (hw (some i)), ?_⟩
    change lyap A _ = _
    rw [map_smul, hz, smul_smul, inv_mul_cancel₀ (hw none).ne', one_smul]
