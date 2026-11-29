import OMAStatements.S_mo_284481
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284481.main) := by
  intro h
  have nf (N : ℕ) : ‖((N.factorial : ℂ))⁻¹‖ = ((N.factorial : ℝ))⁻¹ := by simp
  obtain ⟨N₁, hN₁⟩ := h (fun N => ((N.factorial : ℂ))⁻¹) (fun N => N)
    (by
      simp only [nf]; rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (FloorSemiring.tendsto_pow_div_factorial_atTop (1 / ε)) 1 one_pos
      refine ⟨M + 1, fun N hN => ?_⟩
      have hNp : (0 : ℝ) < N := mod_cast (by omega : 0 < N)
      have hfp : (0 : ℝ) < N.factorial := mod_cast N.factorial_pos
      have key := hM N (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_pow, one_pow, div_div, div_lt_one (by positivity)] at key
      have h2 : ((N.factorial : ℝ))⁻¹ < ε ^ N := (inv_lt_comm₀ hfp (pow_pos hε N)).2 ((inv_lt_iff_one_lt_mul₀ (pow_pos hε N)).2 (by linarith))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact (Real.rpow_lt_rpow (by positivity) h2 (by positivity)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, mul_one_div_cancel hNp.ne', Real.rpow_one]))
    (fun ε hε => by
      filter_upwards [(tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with N hN
      simpa using hN.le)
    ⟨1, 2, two_pos, fun N hN => by
      have sm : Summable fun k : ℕ => ‖(((N + 1 + k).factorial : ℂ))⁻¹‖ := by
        simp only [nf]; exact ((summable_nat_add_iff (N + 1)).2 (by simpa using Real.summable_pow_div_factorial 1)).congr fun k => by simp [add_comm]
      have h1 := sm.le_tsum 0 fun _ _ => norm_nonneg _
      have h2 : ‖((N.factorial : ℂ))⁻¹‖ ≤ 2 * ‖(N : ℂ)‖ * ‖(((N + 1 + 0).factorial : ℂ))⁻¹‖ := by
        rw [nf, nf, Complex.norm_natCast, add_zero, Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc]
        have hN' : (1 : ℝ) ≤ N := mod_cast hN
        exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
          (by rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; push_cast; linarith) (by positivity))
      exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))⟩
  exact N₁.factorial_ne_zero (by simpa using hN₁ N₁ le_rfl)
