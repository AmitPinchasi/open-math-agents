import OMAStatements.S_mo_500783
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_500783.main := by
  intro 𝕜 X _ _ _ _ Y _ l
  let f : Y →L[𝕜] 𝕜 := l.comp Y.subtypeL
  let s := (fun y => ‖l y‖) '' {y : X | y ∈ Y ∧ ‖y‖ = 1}
  have hsle : ∀ a ∈ s, a ≤ ‖f‖ := by
    rintro _ ⟨y, ⟨hy, h1⟩, rfl⟩; simpa [f, AddSubgroupClass.coe_norm, h1] using f.le_opNorm ⟨y, hy⟩
  have hL : sSup s = ‖f‖ := le_antisymm (Real.sSup_le hsle (norm_nonneg _)) <|
    f.opNorm_le_bound (Real.sSup_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _) fun y => by
      by_cases hy : (y : X) = 0
      · simp [show y = 0 from Subtype.ext hy]
      · have hp : 0 < ‖(y : X)‖ := norm_pos_iff.2 hy
        let u : X := ((‖(y : X)‖⁻¹ : ℝ) : 𝕜) • (y : X)
        have h1 := le_csSup ⟨‖f‖, hsle⟩ ⟨u, ⟨Y.smul_mem _ y.2, by
          rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hp.ne']⟩, rfl⟩
        dsimp at h1
        rw [show ‖l u‖ = ‖(y : X)‖⁻¹ * ‖l y‖ by rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm], inv_mul_le_iff₀ hp] at h1
        simpa [f, AddSubgroupClass.coe_norm, mul_comm] using h1
  obtain ⟨g, hg, hgn⟩ := exists_extension_norm_eq Y f
  have hR : IsLeast ((fun m : X →L[𝕜] 𝕜 => ‖l - m‖) '' {m | ∀ y ∈ Y, m y = 0}) ‖f‖ := by
    refine ⟨⟨l - g, fun y hy => by simpa [f] using sub_eq_zero.2 (hg ⟨y, hy⟩).symm, by simp [hgn]⟩, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    refine f.opNorm_le_bound (norm_nonneg _) fun y => ?_
    rw [show f y = (l - m) y by simp [f, hm y y.2], Submodule.coe_norm]
    exact (l - m).le_opNorm (y : X)
  dsimp [s] at hL
  rw [hL, hR.csInf_eq]
