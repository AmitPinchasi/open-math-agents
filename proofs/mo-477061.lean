import OMAStatements.S_mo_477061
import Mathlib

open Complex OMA.S_mo_477061
open scoped Matrix.Norms.L2Operator

private noncomputable def g (z : ℂ) : ℂ := ((toIcoMod Real.two_pi_pos 0 (arg z) : ℝ) : ℂ)

theorem OMA.solution : type_of% @OMA.S_mo_477061.main := by
  have gexp (r : ℝ) (hr : r ∈ Set.Ico 0 (2 * Real.pi)) : g (exp (I * r)) = r := by
    unfold g; rw [mul_comm I, arg_exp_mul_I, toIcoMod_toIocMod]; congr 1
    exact (toIcoMod_eq_self Real.two_pi_pos).2 (by simpa using hr)
  have expg (y : ℂ) (hy : ‖y‖ = 1) : exp (I * g y) = y := by
    have h := norm_mul_exp_arg_mul_I y; rw [hy, ofReal_one, one_mul] at h
    conv_rhs => rw [← h]
    unfold g; rw [show toIcoMod Real.two_pi_pos 0 (arg y) = arg y - toIcoDiv Real.two_pi_pos 0 (arg y) • (2 * Real.pi) from rfl,
      exp_eq_exp_iff_exists_int]
    exact ⟨-toIcoDiv Real.two_pi_pos 0 (arg y), by simp only [zsmul_eq_mul]; push_cast; ring⟩
  intro n
  refine ⟨fun H hH => (selfAdjoint.expUnitary ⟨H, hH.1⟩).2, fun U hU => ?_⟩
  have _ : IsStarNormal U := ⟨by rw [Commute, SemiconjBy, Unitary.star_mul_self_of_mem hU, Unitary.mul_star_self_of_mem hU]⟩
  have hgc : ContinuousOn g (spectrum ℂ U) := (Matrix.finite_spectrum U).continuousOn g
  have hsa : IsSelfAdjoint (cfc g U) := by rw [isSelfAdjoint_iff, ← cfc_star]; congr 1; ext z; simp [g]
  refine ⟨cfc g U, ⟨⟨hsa, fun r hr => ?_⟩, ?_⟩, fun K ⟨⟨hK, hKs⟩, hKU⟩ => ?_⟩
  · rw [← spectrum.preimage_algebraMap ℂ, Set.mem_preimage, cfc_map_spectrum g U (hf := hgc)] at hr
    obtain ⟨z, -, hz⟩ := hr; simp only [g, coe_algebraMap, ofReal_inj] at hz
    rw [← hz]; simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (arg z)
  · rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ U]
    exact cfc_congr fun y hy => by simpa [← exp_eq_exp_ℂ, smul_eq_mul] using expg y (spectrum.norm_eq_one_of_unitary hU hy)
  · have hKsa : IsSelfAdjoint K := hK
    have _ : IsStarNormal (I • K) := ⟨by simp [Commute, SemiconjBy, star_smul, hKsa.star_eq]⟩
    rw [← hKU, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul ..,
      ← cfc_comp' (hg := ((Matrix.finite_spectrum K).image _).continuousOn g) ..]
    conv_lhs => rw [← cfc_id' ℂ K]
    refine cfc_congr fun y hy => ?_
    rw [← hKsa.spectrumRestricts.algebraMap_image] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    simpa [← exp_eq_exp_ℂ, smul_eq_mul] using (gexp r (hKs hr)).symm
