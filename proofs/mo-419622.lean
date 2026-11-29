import OMAStatements.S_mo_419622

open Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419622.main) := by
  intro H
  let Φ (ε : ℝ) (x : EuclideanSpace ℝ (Fin (2 * 1))) : ℝ := ε * Real.sin (x 0 / ε)
  let L (ε : ℝ) (x : EuclideanSpace ℝ (Fin (2 * 1))) :=
    ε • Real.cos (x 0 / ε) • ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 * 1))
  have hd (ε x) : HasFDerivAt (Φ ε) (L ε x) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (2 * 1)) => y 0 / ε)
        (ε⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 * 1))) x := by
      simpa [div_eq_mul_inv, mul_comm] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (2 * 1))).hasFDerivAt (x := x)).mul_const ε⁻¹
    exact ((Real.hasDerivAt_sin (x 0 / ε)).comp_hasFDerivAt x h1).const_mul ε
  have h := H 1 le_rfl Φ 0 (fun ε _ x => (hd ε x).differentiableAt) (differentiable_const 0)
    ⟨1, fun ε hε x => by
      dsimp [Φ]; rw [abs_mul, abs_of_pos hε.1]
      nlinarith [Real.abs_sin_le_one (x 0 / ε), hε.1, hε.2]⟩
    ⟨1, fun ε hε x => by
      rw [(hd ε x).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp only [L, ContinuousLinearMap.smul_apply, PiLp.proj_apply, smul_eq_mul, one_mul]
      rw [show ε * (Real.cos (x 0 / ε) * (ε⁻¹ * v 0)) = Real.cos (x 0 / ε) * v 0 by have := hε.1.ne'; field_simp, norm_mul]
      exact (mul_le_mul_of_nonneg_right (by simpa using Real.abs_cos_le_one _) (norm_nonneg _)).trans (by simpa using PiLp.norm_apply_le v 0)⟩
    (fun x => squeeze_zero_norm
      (fun ε => by simp only [Φ, Real.norm_eq_abs, abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (mul_one _))
      ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).norm.trans (by simp))) 0
  have hev := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin (2 * 1)) 1)).continuous.tendsto _).comp h
  have h1 : (fun ε => (fderiv ℝ (Φ ε) 0) (EuclideanSpace.single 0 1)) =ᶠ[𝓝[>] 0] fun _ => (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [(hd ε 0).fderiv]; simp [L, mul_inv_cancel₀ (Set.mem_Ioi.1 hε).ne']
  simpa using tendsto_nhds_unique ((tendsto_congr' h1).1 hev) tendsto_const_nhds
