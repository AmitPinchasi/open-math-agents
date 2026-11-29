import OMAStatements.S_mo_259127
import Mathlib

open OMA.S_mo_259127 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_259127.main := by
  have bin (n : ℕ) (x : ℝ) : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k) = (1 + x) ^ n := by
    rw [add_comm 1 x, add_pow]; simp [mul_comm]
  intro f a L ha hf
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf (ε / 2) (by positivity)
  let b := a / 2; have hb : 0 < b := by positivity
  let C := ∑ j ∈ Finset.range N, |f j - L * a ^ j| / b ^ j
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (pow_nonneg hb.le _)
  have bnd (k : ℕ) : |f k - L * a ^ k| ≤ ε / 2 * a ^ k + C * b ^ k := by
    by_cases hk : k < N
    · exact ((div_le_iff₀ (pow_pos hb k)).1 (Finset.single_le_sum (f := fun j => |f j - L * a ^ j| / b ^ j)
        (fun _ _ => div_nonneg (abs_nonneg _) (pow_nonneg hb.le _)) (Finset.mem_range.2 hk))).trans (le_add_of_nonneg_left (by positivity))
    · have he := hN k (by omega)
      rw [Real.dist_eq, div_sub' (pow_ne_zero k ha.ne'), abs_div, abs_of_pos (pow_pos ha k), mul_comm (a ^ k) L, div_lt_iff₀ (pow_pos ha k)] at he
      exact he.le.trans (le_add_of_nonneg_right (mul_nonneg hC (pow_nonneg hb.le _)))
  have den : 0 < 1 + a := by linarith
  let q := (1 + b) / (1 + a); have q0 : 0 ≤ q := div_nonneg (by linarith) den.le
  obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.1 (show Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 0) by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 ((div_lt_one den).2 (by dsimp [b]; linarith))).const_mul C) (ε / 2) (by positivity)
  refine ⟨N', fun n hn => ?_⟩
  have tl := hN' n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (pow_nonneg q0 _))] at tl
  rw [Real.dist_eq, div_sub' (pow_ne_zero n den.ne'), abs_div, abs_of_pos (pow_pos den n), div_lt_iff₀ (pow_pos den n), mul_comm ((1 + a) ^ n) L]
  have env : |transform f n - L * (1 + a) ^ n| ≤ ε / 2 * (1 + a) ^ n + C * (1 + b) ^ n := by
    rw [show transform f n - L * (1 + a) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (f k - L * a ^ k) by
      simp only [transform, ← bin, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun k => (n.choose k : ℝ) * (ε / 2 * a ^ k + C * b ^ k)) fun k _ => ?_).trans_eq ?_)
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; exact mul_le_mul_of_nonneg_left (bnd k) (Nat.cast_nonneg _)
    · simp only [← bin, Finset.mul_sum, mul_add, Finset.sum_add_distrib]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have ht : C * (1 + b) ^ n < ε / 2 * (1 + a) ^ n := (div_lt_iff₀ (pow_pos den n)).1 (by simpa [q, div_pow, mul_div_assoc] using tl)
  linarith
