import OMAStatements.S_mo_352752

open Metric

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352752.main) := by
  intro h
  obtain ⟨M, -, hM⟩ := h ℝ (closedBall 0 (2⁻¹)) isClosed_closedBall (convex_closedBall _ _)
    balanced_closedBall_zero (closedBall_subset_closedBall (by norm_num))
  rcases eq_bot_or_eq_top M with rfl | rfl
  · let M0 : Submodule ℝ ℝ := ⊥
    let f : StrongDual ℝ ℝ := .id ℝ ℝ
    let fb : StrongDual ℝ (ℝ ⧸ M0) := M0.liftQL f bot_le
    have hl (y : ℝ) : fb (M0.mkQL y) = y := rfl
    have hb : ‖fb‖ ≤ 1 := fb.opNorm_le_bound zero_le_one fun z => le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨y, hyz, hy⟩ := Submodule.Quotient.norm_mk_lt z hε
      calc ‖fb z‖ = ‖y‖ := by rw [← show M0.mkQL y = z from hyz, hl]
        _ ≤ 1 * ‖z‖ + ε := by linarith
    have hf : f ∈ closedBall (0 : StrongDual ℝ ℝ) (2⁻¹) := hM ▸ ⟨fb, hb, ContinuousLinearMap.ext hl⟩
    have := (f.le_opNorm 1).trans (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hf) (norm_nonneg (1 : ℝ)))
    norm_num [f] at this
  · let f : StrongDual ℝ ℝ := (2⁻¹ : ℝ) • .id ℝ ℝ
    have hf : f ∈ closedBall (0 : StrongDual ℝ ℝ) (2⁻¹) := by simp [f, norm_smul]
    obtain ⟨g, -, hg⟩ := hM ▸ hf
    have hz : (⊤ : Submodule ℝ ℝ).mkQL 1 = 0 := (Submodule.Quotient.mk_eq_zero _).2 trivial
    have hv := congrArg (· (1 : ℝ)) hg
    simp [f, hz] at hv
