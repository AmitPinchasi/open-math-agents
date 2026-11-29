import OMAStatements.S_mo_301900
import Mathlib

open scoped ContDiff
open OMA.S_mo_301900

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301900.main) := by
  intro h
  let fl (a : ℂ) (t : ℝ) (z : ℂ) : ℂ := Complex.exp (a * t) * z
  let L (a : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℂ a
  have isF (a : ℂ) : IsFlow {z : ℂ | z ≠ 0} (L a) (fl a) :=
    ⟨fun p _ => by simp [fl], fun t p hp => mul_ne_zero (Complex.exp_ne_zero _) hp, fun t p _ =>
      ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a).cexp).mul_const p).congr_deriv (by simp [fl, L]; ring)⟩
  let b : ℂ := Complex.I - 1
  have hb := h ℂ {z : ℂ | z ≠ 0} (L 1) (L b) (fl 1) (fl b) (2 * Real.pi) isOpen_ne
    (L 1).contDiff.contDiffOn (L b).contDiff.contDiffOn
    (fun p hp => LinearIndependent.pair_iff.2 fun s t hst => by
      have h0 : ((s : ℂ) + t * b) * p = 0 := by simpa [L, Complex.real_smul, add_mul, mul_assoc] using hst
      have h1 := (mul_eq_zero.1 h0).resolve_right hp
      have hr := congrArg Complex.re h1; have hi := congrArg Complex.im h1
      simp [b] at hr hi; exact ⟨by linarith, hi⟩)
    (fun p _ => by simp [VectorField.lieBracket, ContinuousLinearMap.fderiv, L])
    (isF 1) (isF b) (by positivity) fun p _ => by
      dsimp [fl, b]; rw [← mul_assoc, ← Complex.exp_add, show 1 * ((2 * Real.pi : ℝ) : ℂ) + (Complex.I - 1) * (2 * Real.pi : ℝ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, one_mul]
  have h1 := congrArg (‖·‖) (hb.1 1 one_ne_zero)
  simp [fl, Complex.norm_exp, Real.pi_ne_zero] at h1
