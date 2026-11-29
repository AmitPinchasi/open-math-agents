import OMAStatements.S_mo_160837
import Mathlib

open OMA.S_mo_160837 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_160837.main := by
  intro μ _ n a r cov
  have pos (x i) : 0 ≤ tent r x (a i) := le_max_left _ _
  have leS (x i) : tent r x (a i) ≤ ∑ j, tent r x (a j) := Finset.single_le_sum (fun j _ => pos x j) (Finset.mem_univ i)
  have hn (i x) : 0 ≤ shape a r i x := div_nonneg (pos _ _) (Finset.sum_nonneg fun _ _ => pos _ _)
  have hi (i) : Integrable (shape a r i) μ := Integrable.of_bound (C := 1)
    (by unfold shape tent; exact Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn _ _)]; unfold shape
      by_cases h : (∑ j, tent r x (a j)) = 0
      · simp [h]
      · exact (div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => pos _ _) (Ne.symm h))).2 (leS _ _))
  have pt : ∀ᵐ x ∂μ, ∑ i, shape a r i x = 1 := by
    filter_upwards [cov] with x ⟨i, hx⟩
    have hs := ((sub_pos.2 hx).trans_le (le_max_right 0 _)).trans_le (leS x i)
    simp [shape, ← Finset.sum_div, hs.ne']
  refine ⟨fun i => integral_nonneg (hn i), by unfold weight; rw [← integral_finsetSum _ fun i _ => hi i, integral_congr_ae pt, integral_const]; simp,
    fun g L hL hg sm => ?_⟩
  let q x := ∑ i, shape a r i x * g (a i)
  have hqi : Integrable q μ := integrable_finsetSum _ fun i _ => (hi i).mul_const _
  rw [show ∑ i, weight μ a r i * g (a i) = ∫ x, q x ∂μ by unfold q weight; rw [integral_finsetSum _ fun i _ => (hi i).mul_const _]; simp only [integral_mul_const],
    ← integral_sub hg hqi, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [pt, sm] with x hx hxg
  rw [Real.norm_eq_abs, show g x - q x = ∑ i, shape a r i x * (g x - g (a i)) by simp [q, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx]]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (by rw [← Finset.sum_mul, hx, one_mul]))
  rw [abs_mul, abs_of_nonneg (hn _ _)]
  by_cases h : dist x (a i) < r
  · exact mul_le_mul_of_nonneg_left ((hxg i).trans (mul_le_mul_of_nonneg_left h.le hL)) (hn _ _)
  · simp [shape, tent, max_eq_left (sub_nonpos.2 (le_of_not_gt h))]
