import OMAStatements.S_mo_369029
import Mathlib

open Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369029.main) := by
  rintro ⟨M, hM⟩
  let k : ℝ := M ^ 2 * π + 1
  have hk : 0 < k := by positivity
  let f : ℝ → ℝ := fun x => arctan (x * k)
  have hd (x : ℝ) : HasDerivAt f ((1 + (x * k) ^ 2)⁻¹ * k) x :=
    show HasDerivAt (arctan ∘ fun y => y * k) _ x from
      HasDerivAt.comp x ((hasDerivAt_arctan (x * k)).congr_deriv (one_div _)) (hasDerivAt_mul_const k)
  have hdeq : deriv f = fun x => (1 + (x * k) ^ 2)⁻¹ * k := funext fun x => (hd x).deriv
  have hdc : Continuous (deriv f) := by
    rw [hdeq]
    exact (continuous_const.add ((continuous_id.mul continuous_const).pow 2)).inv₀
      (fun x => (by positivity : (0 : ℝ) < 1 + (x * k) ^ 2).ne') |>.mul continuous_const
  have h := hM f (contDiff_arctan.comp (contDiff_id.mul contDiff_const))
  have h0 : |deriv f 0| = k := by simp [hdeq, abs_of_pos hk]
  have hb : (∫ x in (-1 : ℝ)..1, (deriv f x) ^ 2) ≤ k * (f 1 - f (-1)) := by
    calc (∫ x in (-1 : ℝ)..1, (deriv f x) ^ 2)
        ≤ ∫ x in (-1 : ℝ)..1, k * deriv f x :=
          intervalIntegral.integral_mono_on (by norm_num)
            ((hdc.pow 2).intervalIntegrable _ _)
            ((continuous_const.mul hdc).intervalIntegrable _ _) fun x _ => by
              rw [hdeq]; dsimp only
              have hle : (1 + (x * k) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
              have hnn : 0 ≤ (1 + (x * k) ^ 2)⁻¹ := by positivity
              nlinarith [mul_nonneg (sub_nonneg.2 hle) (mul_nonneg hnn (sq_nonneg k))]
      _ = k * (f 1 - f (-1)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_deriv_eq_sub (fun x _ => (hd x).differentiableAt)
              (hdc.intervalIntegrable _ _)]
  set I := ∫ x in (-1 : ℝ)..1, (deriv f x) ^ 2
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun x _ => sq_nonneg _
  have hle : k ≤ |M| * Real.sqrt I :=
    (h0 ▸ h).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg I))
  have hsq : k ^ 2 ≤ M ^ 2 * I := by
    have := mul_self_le_mul_self hk.le hle
    rwa [← sq, ← sq, mul_pow, sq_abs, Real.sq_sqrt hI0] at this
  have hpi : f 1 - f (-1) < π := by
    linarith [arctan_lt_pi_div_two (1 * k), neg_pi_div_two_lt_arctan ((-1) * k)]
  nlinarith [mul_lt_mul_of_pos_left hpi hk, mul_nonneg (sq_nonneg M) hk.le]
