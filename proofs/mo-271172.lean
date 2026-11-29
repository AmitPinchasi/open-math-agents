import OMAStatements.S_mo_271172
import Mathlib

open scoped ContDiff Topology in
theorem OMA.solution : type_of% @OMA.S_mo_271172.main := by
  intro gradient normSq δ hδ
  let f (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + (z.2 ^ 2 - 1) ^ 2
  let t (k : ℕ) : ℝ := if k = 0 then δ / 2 else 0
  let x (k : ℕ) : ℝ × ℝ := (t k, 0)
  have hg (u : ℝ) : gradient f (u, 0) = (2 * u, 0) :=
    Prod.ext (by change deriv (fun v : ℝ => v ^ 2 + ((0 : ℝ) ^ 2 - 1) ^ 2) u = 2 * u; simp)
      (by change deriv (fun v : ℝ => u ^ 2 + (v ^ 2 - 1) ^ 2) 0 = 0; simp)
  refine ⟨f, x, (0, 0), by dsimp [f]; fun_prop,
    ⟨(0, 1), fun q => by simpa [f] using add_nonneg (sq_nonneg q.1) (sq_nonneg (q.2 ^ 2 - 1))⟩,
    fun he => by have h := congrArg Prod.fst ((hg (t 0)).symm.trans he); norm_num [t] at h; linarith,
    fun k => ?_,
    tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with k hk; simp [x, t, show k ≠ 0 by omega]),
    fun hmin => ?_⟩
  · dsimp only [x]; rw [hg]; refine ⟨1 / 2, by norm_num, ?_, by ext <;> simp [t], fun b _ _ => by simp [f, t, sq_nonneg]⟩
    dsimp [normSq, t]; split_ifs <;> nlinarith [sq_nonneg δ]
  · obtain ⟨e, he0, hall⟩ := Metric.eventually_nhds_iff.1 hmin
    let y := min (e / 2) (1 / 2)
    have hy : 0 < y := lt_min (half_pos he0) (by norm_num)
    have hc := hall (y := (0, y)) (by rw [Prod.dist_eq]; simp [abs_of_pos hy, he0]; exact (min_le_left _ _).trans_lt (half_lt_self he0))
    dsimp [f] at hc
    have hy1 : y ≤ 1 / 2 := min_le_right _ _
    have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_pos_of_pos hy]
