import OMAStatements.S_mo_127077
import Mathlib

open OMA.S_mo_127077

theorem OMA.solution : type_of% @OMA.S_mo_127077.main := by
  intro n p v hp hsum
  have sgl (u : Fin n → ℝ) (a : Fin n) : p a * (u a - ∑ i, p i * u i) ^ 2 ≤ var p u := by
    let M := ∑ i, p i * u i
    have hh : (∑ i, p i * (u i - M) ^ 2) = var p u := by
      have he (i) : p i * (u i - M) ^ 2 = p i * u i ^ 2 - 2 * M * (p i * u i) + M ^ 2 * p i := by ring
      simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      unfold var; dsimp [M]; ring
    exact hh ▸ Finset.single_le_sum (f := fun i => p i * (u i - M) ^ 2)
      (fun i _ => mul_nonneg (hp i).le (sq_nonneg _)) (Finset.mem_univ a)
  refine ⟨fun ⟨i, j, hij⟩ B => ?_, fun h c _ => ?_⟩
  · obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ v ⟨i, Finset.mem_univ _⟩
    have hm (z) := ha z (Finset.mem_univ z)
    obtain ⟨b, hb⟩ : ∃ b, v b < v a := by
      by_contra! h; exact hij ((le_antisymm (hm i) (h i)).trans (le_antisymm (hm j) (h j)).symm)
    have hva : (1 : ℝ) ≤ v a := by exact_mod_cast (show 1 ≤ v a by omega)
    have hμ : 0 < mean p v := (mul_pos (hp a) (by linarith)).trans_le <|
      Finset.single_le_sum (f := fun k => p k * (v k : ℝ)) (fun k _ => mul_nonneg (hp k).le (Nat.cast_nonneg _)) (Finset.mem_univ a)
    let w := min (p a) (p b)
    have hw : 0 < w := lt_min (hp a) (hp b)
    let T := max 2 (4 * B / w + 1)
    have hT : 2 ≤ T := le_max_left _ _
    have hpos : 0 < T := by linarith
    let c := (1 / T - v a) / mean p v
    have hcm : c * mean p v = 1 / T - v a := div_mul_cancel₀ _ hμ.ne'
    have hneg {z} (hz : v z < v a) : (v z : ℝ) + c * mean p v < 0 := by
      have : (v z : ℝ) + 1 ≤ v a := by exact_mod_cast hz
      rw [hcm]; linarith [(div_lt_one hpos).2 (by linarith : (1 : ℝ) < T)]
    refine ⟨c, fun z => (lt_or_eq_of_le (hm z)).elim (fun hz => (hneg hz).ne) (fun hz => by simp [hz, hcm, hpos.ne']), ?_⟩
    let u := transformed p v c
    let M := ∑ k, p k * u k
    have hua : u a = v a * T := by simp [u, transformed, hcm]
    have hub : u b ≤ 0 := div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hneg hb).le
    have hdf : T ≤ u a - u b := by linarith [mul_le_mul_of_nonneg_right hva hpos.le]
    have hsa : w * (u a - M) ^ 2 ≤ var p u := (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (sgl u a)
    have hsb : w * (u b - M) ^ 2 ≤ var p u := (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (sgl u b)
    have hlt : 4 * B < T * w := (div_lt_iff₀ hw).mp ((by linarith : 4 * B / w < 4 * B / w + 1).trans_le (le_max_right _ _))
    have hsq : T ≤ 2 * ((u a - M) ^ 2 + (u b - M) ^ 2) := by
      nlinarith [sq_nonneg (u a - M + (u b - M)), mul_nonneg (by linarith : 0 ≤ u a - u b) (by linarith : 0 ≤ u a - u b - 1)]
    nlinarith
  · rcases n with _ | n
    · simp at hsum
    · have hc (i) : transformed p v c i = transformed p v c 0 := by simp [transformed, h i 0]
      simp only [var, hc, ← Finset.sum_mul, hsum, one_mul, sub_self]
