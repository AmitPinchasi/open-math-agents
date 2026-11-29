import OMAStatements.S_mo_324095
import Mathlib

open Filter Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_324095.main := by
  intro g c s hg hc hs
  set e := c / 2 with he
  have he0 : 0 < e := by positivity
  have hu := Metric.tendstoUniformlyOn_iff.1 (hs e ⟨he0, by linarith⟩).1 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  have hb (k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (0 : ℝ) 1, |e ^ k * g k x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_const.mul (hg k).continuousOn : ContinuousOn (fun x => e ^ k * g k x) (Icc 0 1))
    exact ⟨max M 0, le_max_right _ _, fun x hx =>
      (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)⟩
  choose M hM0 hM using hb
  let U := 1 + ∑ k ∈ Finset.range (N + 1), M k
  have hs0 : 0 ≤ ∑ k ∈ Finset.range (N + 1), M k := Finset.sum_nonneg fun k _ => hM0 k
  have hU0 : 0 < U := by dsimp [U]; linarith
  have hU (k : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |e ^ k * g k x| ≤ U := by
    by_cases hk : k ≤ N
    · have := Finset.single_le_sum (fun k _ => hM0 k) (Finset.mem_range.2 (by omega : k < N + 1))
      have := hM k x hx; dsimp [U]; linarith
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h1 := hN (j + 1) (by omega) x hx
      have h2 := hN j (by omega) x hx
      rw [Finset.sum_range_succ, Real.dist_eq] at h1; rw [Real.dist_eq] at h2
      have := abs_sub_lt_iff.1 h1; have := abs_sub_lt_iff.1 h2
      rw [abs_le]; dsimp [U]; constructor <;> linarith
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity : 0 < e / 2) (by positivity : 0 < η * e / (4 * U)))]
    with d hd x hx
  have hd1 : d ≤ e / 2 := hd.2.le.trans (min_le_left _ _)
  have hd2 : d < η * e / (4 * U) := lt_of_lt_of_le hd.2 (min_le_right _ _)
  have hkey : |s d x - g 0 x| ≤ 2 * U * d / e := by
    refine le_of_tendsto' (continuous_abs.tendsto _ |>.comp
      (((hs d ⟨hd.1, by linarith⟩).1.tendsto_at hx).sub_const _)) fun i => ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ']; simp only [pow_zero, one_mul, add_sub_cancel_right]
    set r := d / e with hr
    have hr0 : 0 ≤ r := div_nonneg hd.1.le he0.le
    have hr1 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ he0]; linarith
    calc |∑ k ∈ Finset.range i, d ^ (k + 1) * g (k + 1) x|
        ≤ ∑ k ∈ Finset.range i, |d ^ (k + 1) * g (k + 1) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range i, r * (1 / 2) ^ k * U := Finset.sum_le_sum fun k _ => by
            rw [show d ^ (k + 1) = r ^ (k + 1) * e ^ (k + 1) by rw [← mul_pow, hr, div_mul_cancel₀ _ he0.ne'],
              mul_assoc, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
            calc r ^ (k + 1) * |e ^ (k + 1) * g (k + 1) x| ≤ r ^ (k + 1) * U :=
                  mul_le_mul_of_nonneg_left (hU _ x hx) (pow_nonneg hr0 _)
              _ ≤ r * (1 / 2) ^ k * U := mul_le_mul_of_nonneg_right
                  (by rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr1 k) hr0) hU0.le
      _ = r * U * ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ r * U * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le i) (by positivity)
      _ = 2 * U * d / e := by rw [hr]; ring
  rw [Real.dist_eq, abs_sub_comm]
  have h3 : 2 * U * d / e < η := by
    rw [div_lt_iff₀ he0]; rw [lt_div_iff₀ (by positivity)] at hd2; nlinarith
  linarith
