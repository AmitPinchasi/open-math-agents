import OMAStatements.S_mo_313194

open OMA.S_mo_313194
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_313194.main := by
  intro k; refine ⟨fun n p => ?_, fun hk => ?_⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_comm _ (2 * k ^ 2), mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
      let q := (step k)^[n] p
      change energy (step k q) ≤ 2 * k ^ 2 * energy q
      dsimp [energy, step]
      nlinarith [Real.sin_sq_le_sq (x := k * (q.2 + q.1)), Real.sin_sq_le_sq (x := k * (q.2 - q.1))]
  · let g (x : ℝ) := Real.sin (2 * k * Real.sin (k * x)) - x
    have hd : HasDerivAt g (2 * k ^ 2 - 1) 0 := by
      simpa [g, id_def, Pi.sub_def, sq, mul_assoc] using
        (((((hasDerivAt_id (0 : ℝ)).const_mul k).sin).const_mul (2 * k)).sin).sub (hasDerivAt_id 0)
    obtain ⟨a, ha, hsm, hpos⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t)
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)).and
        (hd.tendsto_slope_zero_right.eventually (lt_mem_nhds (by linarith : 0 < 2 * k ^ 2 - 1))))).exists
    simp only [g, mul_zero, Real.sin_zero, zero_add, sub_zero, smul_eq_mul] at hpos
    obtain ⟨x, hx, hrt⟩ := intermediate_value_Icc' hsm.le
      (by dsimp [g]; fun_prop : ContinuousOn g _)
      ⟨sub_nonpos.mpr (Real.sin_le_one _), (pos_of_mul_pos_right hpos (inv_nonneg.mpr ha.le)).le⟩
    have hx0 := ha.trans_le hx.1
    have hsx : Real.sin (2 * k * Real.sin (k * x)) = x := sub_eq_zero.mp hrt
    let s := Real.sin (k * x)
    have h4 : (step k)^[4] (x, 0) = (-x, 0) := by
      change step k (step k (step k (step k (x, 0)))) = _
      have h2 : step k (s, -s) = (0, -x) := by
        simp [step, show -s - s = -(2 * s) by ring, ← mul_assoc, s, mul_comm k 2, hsx]
      have h4' : step k (-s, -s) = (-x, 0) := by
        simp [step, show -s + -s = -(2 * s) by ring, ← mul_assoc, s, mul_comm k 2, hsx]
      rw [show step k (x, 0) = (s, -s) by simp [step, s], h2,
        show step k (0, -x) = (-s, -s) by simp [step, s], h4']
    have hn : Function.Commute (step k) Neg.neg := fun p => Prod.ext
      (by change Real.sin _ = -Real.sin _; rw [← Real.sin_neg]; congr 1; simp; ring)
      (by change Real.sin _ = -Real.sin _; rw [← Real.sin_neg]; congr 1; simp; ring)
    have h8 : Function.IsPeriodicPt (step k) 8 (x, 0) := by
      change (step k)^[4 + 4] (x, 0) = _
      rw [Function.iterate_add_apply, h4, show ((-x, 0) : ℝ × ℝ) = -(x, 0) by simp, hn.iterate_left 4, h4]; simp
    refine ⟨x, hx0, hx.2, ?_⟩
    have hdvd := h8.minimalPeriod_dvd
    have hnd : ¬ Function.minimalPeriod (step k) (x, 0) ∣ 4 := fun h => by
      have e := congrArg Prod.fst (h4 ▸ (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr h).eq)
      dsimp at e; linarith
    have hb := Nat.le_of_dvd (by decide) hdvd
    generalize Function.minimalPeriod (step k) (x, 0) = d at *
    interval_cases d <;> norm_num at *
