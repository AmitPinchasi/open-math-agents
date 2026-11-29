import OMAStatements.S_mo_191310
import Mathlib

open OMA.S_mo_191310

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191310.main) := by
  intro hm
  have sol (G : ℝ → ℝ) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (hb : ∀ y, |G y| ≤ 1) :
      IsBoundedWaveSolution fun x t => G (x + t) :=
    ⟨by change ContDiff ℝ _ (fun p : ℝ × ℝ => G (p.1 + p.2)); exact hG.comp (contDiff_fst.add contDiff_snd),
      ⟨1, fun _ _ => hb _⟩, fun x t => by
        have h1 : (fun t' => deriv (fun t'' => G (x + t'')) t') = fun t' => deriv G (x + t') := funext (deriv_comp_const_add (f := G) x)
        have h2 : (fun x' => deriv (fun x'' => G (x'' + t)) x') = fun x' => deriv G (x' + t) := funext (deriv_comp_add_const (f := G) t)
        rw [h1, h2, deriv_comp_const_add (f := deriv G) x t, deriv_comp_add_const (f := deriv G) t x]⟩
  obtain ⟨C₁, C₂, k, φ₁, φ₂, s, -, hf⟩ := hm _ _
    (sol (fun y => Real.sin (Real.arctan y)) (Real.contDiff_sin.comp Real.contDiff_arctan) fun _ => Real.abs_sin_le_one _)
    (sol (fun y => Real.cos (Real.arctan y)) (Real.contDiff_cos.comp Real.contDiff_arctan) fun _ => Real.abs_cos_le_one _)
    fun x t => by simp only [Real.sin_sq_add_cos_sq, deriv_const]
  have e0 := (hf 0 0).1
  simp only [mul_zero, zero_add, Real.sin_zero, Real.cos_zero, Real.arctan_zero] at e0
  let x := if k = 0 then 1 else 2 * Real.pi / |k|
  have hx : 0 < x := by dsimp [x]; split_ifs with hk; exact one_pos; have := abs_pos.2 hk; positivity
  have ex := (hf x 0).1
  have hsin : Real.sin (k * x) = 0 ∧ Real.cos (k * x) = 1 := by
    dsimp [x]; split_ifs with hk
    · simp [hk]
    · rcases lt_or_gt_of_ne hk with h | h
      · rw [abs_of_neg h, show k * (2 * Real.pi / -k) = -(2 * Real.pi) by field_simp]; simp
      · rw [abs_of_pos h, show k * (2 * Real.pi / k) = 2 * Real.pi by field_simp]; simp
  simp only [hsin.1, hsin.2, mul_zero, zero_add, add_zero] at ex e0
  linarith [Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.2 hx) ((Real.arctan_lt_pi_div_two x).trans (by linarith [Real.pi_pos]))]
