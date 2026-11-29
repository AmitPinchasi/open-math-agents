import OMAStatements.S_arxiv_2605_17996
import Mathlib

open OMA.S_arxiv_2605_17996 MeasureTheory NormedSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_17996.main := by
  intro n m H P R X Y u ε T _ hH _ _ h0X hX hY hR t ht
  let _ : NormedAlgebra ℚ (Space n →L[ℂ] Space n) := .restrictScalars ℚ ℂ _
  let A := Complex.I • H
  let U (s : ℝ) := exp (s • A)
  have dU (s : ℝ) : HasDerivAt U (U s * A) s := hasDerivAt_exp_smul_const A s
  have hn (s : ℝ) v : ‖U s v‖ = ‖v‖ := (U s).norm_map_of_mem_unitary
    (exp_mem_unitary_of_mem_skewAdjoint (by dsimp [A]; rw [← smul_assoc]; exact hH.smul_mem_skewAdjoint (skewAdjoint.smul_mem s Complex.conj_I))) v
  let f s := U s (X s - Y s)
  let g s := U s ((-Complex.I) • (H (Y s) - P (H (Y s))))
  have sI {s} (hs : s ∈ Set.uIcc 0 t) : s ∈ Set.Icc 0 T := by rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
  have hd s (hs : s ∈ Set.uIcc 0 t) : HasDerivAt f (g s) s :=
    (((ContinuousLinearMap.restrictScalarsL ℂ (Space n) (Space n) ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (dU s)).clm_apply
      ((hX s (sI hs)).sub (hY s (sI hs)))).congr_deriv <| by
        change (U s) (Complex.I • H (X s - Y s)) + U s ((-Complex.I) • H (X s) - (-Complex.I) • P (H (Y s))) = _
        simp [g, map_sub, smul_sub, neg_smul]; abel
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun s => (dU s).continuousAt
  have hYc : ContinuousOn Y (Set.uIcc 0 t) := fun s hs => (hY s (sI hs)).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Set.uIcc 0 t) := by unfold g; fun_prop
  have hb := intervalIntegral.norm_integral_le_integral_norm (f := g) (μ := volume) ht.1
  have hgn s : ‖g s‖ = ‖H (Y s) - P (H (Y s))‖ := by dsimp [g]; rw [hn, norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg.intervalIntegrable] at hb
  simp_rw [hgn] at hb
  have hf0 : f 0 = X 0 - P (X 0) := by dsimp [f, U]; rw [zero_smul ℝ A, exp_zero, h0X]; rfl
  have h1 : ‖X t - Y t‖ ≤ ‖X 0 - P (X 0)‖ + ∫ s in (0 : ℝ)..t, ‖H (Y s) - P (H (Y s))‖ := by
    rw [← hn t]; change ‖f t‖ ≤ _; rw [← sub_add_cancel (f t) (f 0)]
    exact (norm_add_le _ _).trans (by rw [← hf0, add_comm ‖f 0‖]; exact add_le_add hb le_rfl)
  exact ⟨h1, by
    rw [show u t - R (Y t) = u t - R (X t) + R (X t - Y t) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add (hR t ht) ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg R))))⟩
