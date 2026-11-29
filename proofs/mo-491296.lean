import OMAStatements.S_mo_491296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491296.main := by
  intro K u v huv
  let Φu := Finsupp.linearCombination ℂ u
  let Φv := Finsupp.linearCombination ℂ v
  have hn (c : ℕ →₀ ℂ) : ‖Φv c‖ = ‖Φu c‖ := by
    have h : inner ℂ (Φu c) (Φu c) = inner ℂ (Φv c) (Φv c) := by
      simp only [Φu, Φv, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, huv]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h.symm)
  let T : LinearMap.range Φu →ₗ[ℂ] EuclideanSpace ℂ (Fin K) :=
    ((LinearMap.ker Φu).liftQ Φv fun c hc => norm_eq_zero.1 (by rw [hn, LinearMap.mem_ker.1 hc, norm_zero])).comp
      Φu.quotKerEquivRange.symm.toLinearMap
  have hT (c) : T ⟨Φu c, LinearMap.mem_range_self Φu c⟩ = Φv c := by
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.quotKerEquivRange_symm_apply_image]; rfl
  let L : LinearMap.range Φu →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K) := ⟨T, by rintro ⟨_, c, rfl⟩; exact (congrArg norm (hT c)).trans (hn c)⟩
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun k => ?_⟩
  have hk : Φu (Finsupp.single k 1) = u k := by simp [Φu]
  rw [LinearIsometry.toLinearIsometryEquiv_apply, ← hk, L.extend_apply ⟨Φu (Finsupp.single k 1), LinearMap.mem_range_self Φu _⟩]
  exact (hT _).trans (by simp [Φv])
