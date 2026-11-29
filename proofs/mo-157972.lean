import OMAStatements.S_mo_157972
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_157972.main := by
  have mid (n : ℕ) (f g : MvPolynomial (Fin n) ℝ)
      (hf : ConvexOn ℝ Set.univ fun x => MvPolynomial.eval x f)
      (hg : ConvexOn ℝ Set.univ fun x => MvPolynomial.eval x g)
      (hfg : ∀ x, MvPolynomial.eval x f < MvPolynomial.eval x g) :
      ∃ h : MvPolynomial (Fin n) ℝ, ConvexOn ℝ Set.univ (fun x => MvPolynomial.eval x h) ∧
        ∀ x, MvPolynomial.eval x f < MvPolynomial.eval x h ∧ MvPolynomial.eval x h < MvPolynomial.eval x g :=
    ⟨.C (1 / 2) * (f + g), by simpa [Pi.add_apply, smul_eq_mul] using (hf.add hg).smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      fun x => by simp only [map_mul, MvPolynomial.eval_C, map_add]; constructor <;> linarith [hfg x]⟩
  refine ⟨mid, fun hall => ?_⟩
  obtain ⟨g, hg, hfg, hopt⟩ := hall 0 0 0 (by simp)
  obtain ⟨h, hh, hc⟩ := mid 0 0 g (by simpa using convexOn_const (0 : ℝ) convex_univ) hg hfg
  exact not_lt_of_ge (MeasureTheory.integral_nonpos fun x => sub_nonpos.2 (hc x).2.le)
    (hopt h (fun e => (hc 0).2.ne (congrArg (MvPolynomial.eval 0) e)) hh fun x => (hc x).1)
