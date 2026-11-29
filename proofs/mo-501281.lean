import OMAStatements.S_mo_501281

theorem OMA.solution : type_of% @OMA.S_mo_501281.main := by
  rintro F ⟨e⟩ hF
  let φ : ℝ →+* ℂ := F.subtype.comp e.symm
  have hI : Complex.I ∉ F := fun hI => by
    have := congrArg e (Subtype.ext (by simp) : (⟨Complex.I, hI⟩ : F) * ⟨Complex.I, hI⟩ = -1)
    rw [map_mul, map_neg, map_one] at this; nlinarith [mul_self_nonneg (e ⟨Complex.I, hI⟩)]
  have : FiniteDimensional F ℂ := Module.finite_of_finrank_eq_succ hF
  let L : F × F →ₗ[F] ℂ := (LinearMap.fst F F F).smulRight 1 + (LinearMap.snd F F F).smulRight .I
  have hLs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_prod, Module.finrank_self, hF])).1 <|
      LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun ⟨u, v⟩ h => by
        simp only [L, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          Algebra.smul_def, mul_one] at h
        change (u : ℂ) + (v : ℂ) * .I = 0 at h
        by_cases hv : v = 0
        · subst hv; simp at h; ext <;> simp [h]
        · exact (hI <| (show Complex.I = -(u : ℂ) / v by have : (v : ℂ) ≠ 0 := mod_cast hv; field_simp; linear_combination h) ▸
            F.div_mem (F.neg_mem u.2) v.2).elim
  let h : ℂ →+* ℂ :=
    { toFun := fun z => φ z.re + φ z.im * .I
      map_one' := by simp
      map_mul' := fun z w => by simp only [Complex.mul_re, Complex.mul_im, map_sub, map_mul, map_add]; linear_combination -(φ z.im * φ w.im) * Complex.I_sq
      map_zero' := by simp
      map_add' := fun z w => by simp only [Complex.add_re, Complex.add_im, map_add]; ring }
  refine ⟨RingEquiv.ofBijective h ⟨h.injective, fun y => ?_⟩, ?_⟩
  · obtain ⟨⟨u, v⟩, rfl⟩ := hLs y
    exact ⟨⟨e u, e v⟩, by simp [h, φ, L, Algebra.smul_def]; rfl⟩
  · ext x; simp only [Subfield.mem_map, RingHom.mem_fieldRange, Complex.ofRealHom_eq_coe]
    exact ⟨fun hx => ⟨e ⟨x, hx⟩, ⟨e ⟨x, hx⟩, rfl⟩, by simp [h, φ]⟩,
      by rintro ⟨_, ⟨r, rfl⟩, rfl⟩; simp [h, φ]⟩
