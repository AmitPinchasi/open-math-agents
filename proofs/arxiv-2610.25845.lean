import OMAStatements.S_arxiv_2610_25845

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25845.main := by
  refine ⟨fun R A _ _ _ J hJ ⟨e⟩ => ?_, fun R _ => ?_⟩
  · obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    refine ⟨⟨(e.symm : A ⧸ J →ₐ[R] A).comp (Ideal.Quotient.mkₐ R J),
      fun y => let ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e y); ⟨x, by simp [hx]⟩,
      fun hi => hj0 (hi (by simp [Ideal.Quotient.eq_zero_iff_mem.2 hj]))⟩, ⟨fun l => hj0 <| l.injective ?_⟩⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (l 1)
    have h2 : j • l 1 = 0 := by
      rw [← hy, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact J.mul_mem_right y hj
    simpa [h2] using l.map_smul j (1 : A)
  · set I := Ideal.span {(X 0 : MvPolynomial ℕ R)}
    let F : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R ⧸ I := aeval fun i => Ideal.Quotient.mk I (X (i + 1))
    let g : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R := aeval fun i => Nat.casesOn i 0 X
    let G := Ideal.Quotient.liftₐ I g fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha; simp [g]
    have hG (a) : G (Ideal.Quotient.mk I a) = g a := rfl
    refine ⟨AlgEquiv.ofAlgHom F G ?_ (algHom_ext fun i => by simp [F, hG, g])⟩
    apply Ideal.Quotient.algHom_ext
    refine algHom_ext fun i => ?_
    cases i with
    | zero =>
      simp only [AlgHom.comp_apply, AlgHom.id_comp, Ideal.Quotient.mkₐ_eq_mk, hG, g, aeval_X, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)).symm
    | succ k => simp [F, hG, g, Ideal.Quotient.mkₐ_eq_mk]
