import OMAStatements.S_mo_315664

open Set MeasureTheory Metric OMA.S_mo_315664
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_315664.main := by
  classical
  have fl (F : Set ℝ → Prop) (two : ∀ x y r : ℝ, 0 < r → F (ball x r ∪ ball y r)) : ¬ Differentiates F := fun H => by
    obtain ⟨U, hQU, hU, hμ⟩ := (range ((↑) : ℚ → ℝ)).exists_isOpen_lt_of_lt (μ := volume) 1
      (by simp [(countable_range _).measure_zero _])
    have hUf : volume U < ∞ := hμ.trans_le le_top
    let f : ℝ → ℝ := U.indicator 1
    have hf : Integrable f := (integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hUf.ne)
    have hall : ∀ᵐ x ∂volume, x ∈ U := by
      filter_upwards [H f hf] with x hx
      by_contra hxU
      obtain ⟨δ, hδ, hcl⟩ := hx (1 / 2) (by norm_num)
      obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (by linarith : x < x + δ / 2)
      obtain ⟨t, ht, hb⟩ := isOpen_iff.1 hU q (hQU ⟨q, rfl⟩)
      let r := min t (δ / 2)
      have hr : 0 < r := lt_min ht (half_pos hδ)
      let A := ball x r; let B := ball (q : ℝ) r
      have hBU : B ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hb
      have hsub : A ∪ B ⊆ ball x δ := union_subset (ball_subset_ball ((min_le_right _ _).trans (half_le_self hδ.le)))
        (ball_subset_ball' (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [min_le_right t (δ / 2)]))
      have hpos : 0 < volume (A ∪ B) := (measure_ball_pos volume x hr).trans_le (measure_mono subset_union_left)
      have hden : 0 < volume.real (A ∪ B) := ENNReal.toReal_pos hpos.ne'
        ((isBounded_ball.union isBounded_ball : Bornology.IsBounded (A ∪ B)).measure_lt_top).ne
      have hint : (∫ y in B, f y) = 2 * r := (setIntegral_congr_fun measurableSet_ball fun y hy => indicator_of_mem (hBU hy) _).trans
        (by simp [Real.volume_real_ball hr.le])
      have hlow : (∫ y in B, f y) ≤ ∫ y in A ∪ B, f y :=
        setIntegral_mono_set hf.integrableOn (.of_forall fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) subset_union_right.eventuallyLE
      have hc := hcl (A ∪ B) (two x q r hr) (Or.inl (mem_ball_self hr)) hsub hpos
      rw [show f x = 0 from indicator_of_notMem hxU _, sub_zero] at hc
      linarith [(div_lt_iff₀ hden).1 ((le_abs_self _).trans_lt hc), measureReal_union_le (μ := volume) A B,
        Real.volume_real_ball (a := x) hr.le, Real.volume_real_ball (a := (q : ℝ)) hr.le]
    exact hUf.ne (by simpa using measure_congr (by filter_upwards [hall] with x hx; exact propext ⟨fun _ => trivial, fun _ => hx⟩ : U =ᵐ[volume] univ))
  exact ⟨fl _ fun x y r _ => ⟨{(x - r, x + r), (y - r, y + r)}, by simp [Real.ball_eq_Ioo]⟩,
    fl _ fun _ _ _ _ => ⟨isBounded_ball.union isBounded_ball, measurableSet_ball.union measurableSet_ball⟩,
    fl _ fun _ _ _ _ => ⟨isBounded_ball.union isBounded_ball, (measurableSet_ball.union measurableSet_ball).nullMeasurableSet⟩⟩
