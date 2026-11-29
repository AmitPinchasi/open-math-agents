import OMAStatements.S_mo_257946
import Mathlib

open scoped BigOperators
open OMA.S_mo_257946

theorem OMA.solution : type_of% @OMA.S_mo_257946.main := by
  intro m g s mod hs hOdd
  let bnd := 6 * (m.natAbs + 1) * 2 ^ g * s + 1
  let M := max mod bnd
  have hbnd : Odd bnd := ⟨3 * (m.natAbs + 1) * 2 ^ g * s, by dsimp [bnd]; ring⟩
  have hO : Odd M := by
    dsimp [M]; rcases le_total mod bnd with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> assumption
  refine ⟨M, hO, le_max_left _ _, le_rfl, ?_⟩
  have hM : 0 < (M : ℝ) := mod_cast hO.pos
  have hlg : 6 * (|(m : ℝ)| + 1) * (2 : ℝ) ^ g * s < M := by
    rw [show |(m : ℝ)| = (m.natAbs : ℝ) by rw [Nat.cast_natAbs, Int.cast_abs]]
    exact_mod_cast (Nat.lt_succ_self _).trans_le (le_max_right mod bnd)
  have hc (k : ℕ) (hk : k ∈ Finset.Icc 1 s) : 1 / 2 < Real.cos (2 * Real.pi * ((m : ℝ) * (2 : ℝ) ^ g * k / M)) := by
    let x : ℝ := 2 * Real.pi * ((m : ℝ) * (2 : ℝ) ^ g * k / M)
    have hks : (k : ℝ) ≤ s := mod_cast (Finset.mem_Icc.1 hk).2
    have hb : 6 * |(m : ℝ)| * (2 : ℝ) ^ g * k < M :=
      (by gcongr; linarith : _ ≤ 6 * (|(m : ℝ)| + 1) * (2 : ℝ) ^ g * s).trans_lt hlg
    have hx : |x| < Real.pi / 3 := by
      have hd : |(m : ℝ)| * (2 : ℝ) ^ g * k / M < 1 / 6 := (div_lt_iff₀ hM).2 (by linarith)
      dsimp [x]
      simp only [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ g), abs_of_nonneg (by positivity : (0 : ℝ) ≤ k), abs_of_pos hM]
      linarith [mul_lt_mul_of_pos_left hd Real.pi_pos]
    have h1 := Real.strictAntiOn_cos ⟨abs_nonneg _, hx.le.trans (by linarith [Real.pi_pos])⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hx
    rwa [Real.cos_pi_div_three, Real.cos_abs] at h1
  have hre : (coefficient m g s M).re = ∑ k ∈ Finset.Icc 1 s, Real.cos (2 * Real.pi * ((m : ℝ) * (2 : ℝ) ^ g * k / M)) := by
    rw [coefficient, ← Complex.reCLM_apply, map_sum]
    simp only [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
  calc (s : ℝ) / 2 = ∑ _ ∈ Finset.Icc 1 s, (1 / 2 : ℝ) := by simp [Nat.card_Icc, div_eq_mul_inv]
    _ < (coefficient m g s M).re := hre ▸ Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hs⟩⟩ hc
    _ ≤ ‖coefficient m g s M‖ := Complex.re_le_norm _
