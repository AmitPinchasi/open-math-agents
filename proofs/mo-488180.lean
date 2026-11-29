import OMAStatements.S_mo_488180
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488180.main := by
  intro 𝕜 X _ _ _ _ A x z _ _ hE P K δ hδ hrk hcm hK
  have st (n : ℕ) : ∃ c : 𝕜, Module.End.HasEigenvalue (A n).toLinearMap c ∧
      ‖c - z‖ ≤ (K / δ) * ‖A n x - z • x‖ := by
    obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp (hrk n)
    obtain ⟨y0, hy0⟩ := v.2
    obtain ⟨c, hc⟩ := hv ⟨A n v, A n y0, by show P n (A n y0) = A n v; rw [← hcm, ← hy0]; rfl⟩
    have hc' : c • (v : X) = A n v := congrArg Subtype.val hc
    refine ⟨c, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hc'.symm,
      fun h => hv0 (Subtype.ext h)⟩, ?_⟩
    obtain ⟨c', hc1⟩ := hv ⟨P n x, x, rfl⟩
    have hc1' : c' • (v : X) = P n x := congrArg Subtype.val hc1
    have hkey : P n (A n x - z • x) = (c - z) • P n x := by
      rw [map_sub, map_smul, ← hcm, ← hc1', map_smul, ← hc', smul_comm, sub_smul]
    have h1 : ‖c - z‖ * δ ≤ K * ‖A n x - z • x‖ :=
      (mul_le_mul_of_nonneg_left (hK n).2 (norm_nonneg _)).trans <|
        (norm_smul (c - z) (P n x)).symm ▸ hkey ▸ ((P n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hK n).1 (norm_nonneg _))
    rwa [div_mul_eq_mul_div, le_div_iff₀ hδ]
  choose η hη using st
  exact ⟨η, fun n => (hη n).1, fun n => (hη n).2, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (hη n).2) (by simpa using hE.const_mul (K / δ))⟩
