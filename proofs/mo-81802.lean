import OMAStatements.S_mo_81802
import Mathlib

open OMA.S_mo_81802

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81802.main) := by
  rintro ⟨g, hg, h1, h2, C, hC, hb⟩
  set e0 : E3 := EuclideanSpace.single 0 1 with he0
  have hd (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (partialD (fun y => g y i) i) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg).fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply
      contDiff_const
  set v : ℝ → Fin 3 → ℝ := fun t i => partialD (fun y => g y i) i (t • e0) with hv
  set v' : ℝ → Fin 3 → ℝ := fun t i => fderiv ℝ (partialD (fun y => g y i) i) (t • e0) e0 with hv'
  have hder (t : ℝ) : HasDerivAt v (v' t) t :=
    hasDerivAt_pi.2 fun i =>
      (((hd i).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
        (by simpa using (hasDerivAt_id t).smul_const e0)
  have hbound (t : ℝ) : ‖v' t‖ ≤ (3 * C) * ‖v t‖ := by
    have hsum : ∑ k : Fin 3, |v' t k| ≤ C * ∑ i : Fin 3, |v t i| := by
      simpa [hv, hv', partialD, he0] using hb (t • e0) 0
    have hle : ∑ i : Fin 3, |v t i| ≤ 3 * ‖v t‖ := by
      calc ∑ i : Fin 3, |v t i| ≤ ∑ _i : Fin 3, ‖v t‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm (v t) i
        _ = 3 * ‖v t‖ := by simp
    have hn : ‖v' t‖ ≤ ∑ k : Fin 3, |v' t k| :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun k =>
        Finset.single_le_sum (f := fun k => |v' t k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    nlinarith
  have hv0 : v 0 = 0 := funext fun i => by
    have hev : (fun y => g y i) =ᶠ[nhds (0 : E3)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) one_pos] with y hy
      rw [h1 y (by simpa using (mem_ball_zero_iff.mp hy).le)]; rfl
    simp [hv, partialD, hev.fderiv_eq]
  have hzero : v 3 = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (a := 0) (b := 3)
    (continuous_pi fun i => (hd i).continuous.comp (continuous_id.smul continuous_const)).continuousOn
    (fun t _ => (hder t).hasDerivWithinAt) hv0 (fun t _ => hbound t) 3 (by norm_num)
  have hv3 : v 3 0 = 1 := by
    have hev : (fun y => g y 0) =ᶠ[nhds ((3 : ℝ) • e0)] fun y => y 0 := by
      filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_norm).mem_nhds
        (by simp [norm_smul, he0, PiLp.norm_single]; norm_num)] with y hy
      rw [h2 y hy.le]
    have hfd : fderiv ℝ (fun y : E3 => y 0) ((3 : ℝ) • e0) = EuclideanSpace.proj (𝕜 := ℝ) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).fderiv
    simp only [hv, partialD]
    rw [hev.fderiv_eq, hfd]; simp
  have := congrFun hzero 0
  rw [hv3] at this; simp at this
