import OMAStatements.S_mo_122662
import Mathlib

open scoped Matrix

private lemma offd {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) {i j : Fin n} (hij : i ≠ j) :
    B i j < max (B i i) (B j j) := by
  let u : Fin n → ℝ := Pi.single i 1 - Pi.single j 1
  have hu : u ≠ 0 := fun h => by simpa [u, Pi.single_eq_of_ne hij] using congrFun h i
  have hf := hB.dotProduct_mulVec_pos hu
  have hs : B j i = B i j := by simpa using congrFun (congrFun hB.1.eq i) j
  simp only [star_trivial, u, Matrix.mulVec_sub, sub_dotProduct, single_dotProduct, one_mul,
    Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply] at hf
  linarith [le_max_left (B i i) (B j j), le_max_right (B i i) (B j j)]

theorem OMA.solution : type_of% @OMA.S_mo_122662.main := by
  intro n A hA _
  have hB := hA.inv
  refine ⟨fun _ _ => offd hB, fun k => ?_⟩
  let a (i : Fin n) : ℝ := if i = k then 2 else 1
  let w (i : Fin n) : ℝ := √(A⁻¹ i i) / a i
  let D := Matrix.diagonal w
  have ha (i) : 0 < a i := by dsimp [a]; split_ifs <;> norm_num
  have hw (i) : 0 < w i := div_pos (Real.sqrt_pos.2 hB.diag_pos) (ha i)
  have hU : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).2 <| isUnit_iff_ne_zero.2 <| by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => (hw i).ne'
  let A' := D * A * D
  have hA' : A'.PosDef := by
    simpa [D, A'] using hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU)
  have hDI : D⁻¹ = Matrix.diagonal fun i => (w i)⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [show D = Matrix.diagonal w from rfl, Matrix.diagonal_mul_diagonal]; simp [(hw _).ne'])
  have hdg (i) : A'⁻¹ i i = a i ^ 2 := by
    have hs : √(A⁻¹ i i) ≠ 0 := (Real.sqrt_pos.2 hB.diag_pos).ne'
    simp only [A', Matrix.mul_inv_rev, hDI, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [← Real.sq_sqrt hB.diag_pos.le]; dsimp [w]; field_simp [hs]
  have hdlt {i} (hi : i ≠ k) : A'⁻¹ i i < A'⁻¹ k k := by rw [hdg, hdg]; norm_num [a, hi]
  have hent (i j) : A' i j = w i * A i j * w j := by simp [A', D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine ⟨A', hA', fun i j => by rw [hent, mul_pos_iff_of_pos_right (hw j), mul_pos_iff_of_pos_left (hw i)],
    fun i j => by simpa only [not_le] using not_congr (by rw [hent, mul_nonneg_iff_of_pos_right (hw j), mul_nonneg_iff_of_pos_left (hw i)] : 0 ≤ A' i j ↔ 0 ≤ A i j),
    fun i j hne => ?_⟩
  by_cases hij : i = j
  · subst hij; exact hdlt fun hi => hne (by simp [hi])
  · exact (offd hA'.inv hij).trans_le (max_le
      (if hi : i = k then by simp [hi] else (hdlt hi).le)
      (if hj : j = k then by simp [hj] else (hdlt hj).le))
