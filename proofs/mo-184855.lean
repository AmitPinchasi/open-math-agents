import OMAStatements.S_mo_184855

open MeasureTheory Metric Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184855.main) := by
  intro H
  let A : Set (Fin 1 → ℝ) := ball 0 1 \ {0}
  have ho : IsOpen A := isOpen_ball.sdiff isClosed_singleton
  have h0 : (0 : Fin 1 → ℝ) ∈ closure A := mem_closure_iff.2 fun ε hε => by
    let δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨fun _ => δ, ⟨?_, fun h => hδ.ne' (congrFun h 0)⟩, ?_⟩
    · simp only [mem_ball, dist_zero_right, Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sup_singleton, Real.nnnorm_of_nonneg hδ.le, NNReal.coe_lt_one]
      linarith [min_le_right (ε / 2) (1 / 2)]
    · simp only [dist_zero_left, Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sup_singleton, Real.nnnorm_of_nonneg hδ.le, NNReal.coe_mk]
      linarith [min_le_left (ε / 2) (1 / 2)]
  have hball : ball (0 : Fin 1 → ℝ) 1 ⊆ closure A := fun x hx => by
    by_cases hx0 : x = 0
    · exact hx0 ▸ h0
    · exact subset_closure ⟨hx, hx0⟩
  have hsub : frontier A ⊆ {0, 1, -1} := by
    intro x ⟨hcl, hni⟩
    rw [ho.interior_eq] at hni
    have hcb : x ∈ closedBall (0 : Fin 1 → ℝ) 1 :=
      (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall) hcl
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · have hlt : ¬ x ∈ ball (0 : Fin 1 → ℝ) 1 := fun hb => hni ⟨hb, hx0⟩
      simp only [mem_closedBall, mem_ball, dist_zero_right, Pi.norm_def, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sup_singleton, ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
        NNReal.coe_one, coe_nnnorm, Real.norm_eq_abs, not_lt] at hcb hlt
      rcases eq_or_eq_neg_of_abs_eq (le_antisymm hcb hlt) with h1 | h1
      · exact Or.inr (Or.inl (funext fun i => by fin_cases i; exact h1))
      · exact Or.inr (Or.inr (funext fun i => by fin_cases i; exact h1))
  have hvol : volume (frontier A) = 0 :=
    ((toFinite ({0, 1, -1} : Set (Fin 1 → ℝ))).subset hsub).measure_zero _
  have heq := H 1 A (isBounded_ball.subset sdiff_subset) hvol
  have hmem : (0 : Fin 1 → ℝ) ∈ frontier (closure A) :=
    heq ▸ ⟨h0, by rw [ho.interior_eq]; simp [A]⟩
  exact hmem.2 (interior_mono hball (by rw [isOpen_ball.interior_eq]; simp))
