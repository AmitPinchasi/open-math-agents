import OMAStatements.S_arxiv_2603_04369

open OMA.S_arxiv_2603_04369 MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2603_04369.main) := by
  intro h1
  let w (x : Fin 2 → ℝ) := Real.exp (Real.cos (2 * x 1))
  let Z := ∫ x in cube 2, w x
  let f (x : Fin 2 → ℝ) := w x / Z
  have hi : IntegrableOn w (cube 2) :=
    (by dsimp [w]; fun_prop : Continuous w).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  have hm : 0 < volume (cube 2) := lt_of_lt_of_le
    ((isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).measure_pos volume ⟨0, fun _ _ => ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩⟩)
    (measure_mono fun x hx i hi' => Ioo_subset_Icc_self (hx i hi'))
  have hz : 0 < Z := (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le) hi).2 <| by
    change 0 < volume (Function.support w ∩ cube 2)
    simpa [show Function.support w = univ from eq_univ_of_forall fun _ => (Real.exp_pos _).ne'] using hm
  have hper (x : Fin 2 → ℝ) (k : Fin 2 → ℤ) : f (fun i => x i + k i * (2 * Real.pi)) = f x := by
    dsimp [f, w]
    rw [show 2 * (x 1 + (k 1 : ℝ) * (2 * Real.pi)) = 2 * x 1 + ((2 * k 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hd : (fisher f).det = 0 := Matrix.det_eq_zero_of_row_eq_zero (.inl 0) fun j => by simp [fisher, score, f, w]
  obtain ⟨a, g, ha, h⟩ := (h1 2 (by decide) f hper (fun x => by simp [f, w]) (by dsimp [f, w]; fun_prop)
    (.of_forall fun _ => div_pos (Real.exp_pos _) hz) (by simpa only [f, integral_div] using div_self hz.ne')).1 hd
  let t := Real.pi / 2 / a 1
  have ht : t * a 1 = Real.pi / 2 := div_mul_cancel₀ _ (ha 1)
  have he (x : Fin 2 → ℝ) : Real.cos (2 * (x 1 + t * a 1)) + ∑ i, g i * Real.cos (x i + t * a i) =
      Real.cos (2 * x 1) + ∑ i, g i * Real.cos (x i) := by
    have e := h x t
    simp only [tilted, f, w, div_mul_eq_mul_div, ← Real.exp_add] at e
    exact Real.exp_injective ((div_left_inj' hz.ne').1 e)
  have h0 := he 0; have hp := he fun _ => Real.pi
  simp [Fin.sum_univ_two, ht, Real.cos_add, Real.cos_two_mul] at h0 hp
  linarith
