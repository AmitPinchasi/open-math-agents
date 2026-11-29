import OMAStatements.S_mo_82994

open scoped ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82994.main) := by
  intro H
  have ev (Q : MvPolynomial (Fin 1) ℝ) (t : ℝ) :
      (MvPolynomial.aeval (fun _ => Polynomial.X) Q).eval t = MvPolynomial.eval (fun _ => t) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p r hp hr => simp [hp, hr]
    | mul_X p i hp => simp [hp]
  let h (y : Fin 1 → ℝ) : ℝ := Real.cos (2 * Real.pi * y 0)
  obtain ⟨P, hP, happ⟩ := H 1 1 (fun _ => MvPolynomial.X 0) (fun _ => MvPolynomial.X 0 + 1) h
    (by dsimp [h]; fun_prop)
    (fun x => by simp [h, show 2 * Real.pi * (x 0 + 1) = 2 * Real.pi * x 0 + 2 * Real.pi by ring])
    {0, fun _ => 1 / 2} ((Set.toFinite _).isCompact) 1 one_pos
  let q : Polynomial ℝ := MvPolynomial.aeval (fun _ => Polynomial.X) P
  have hq (t : ℝ) : q.eval t = MvPolynomial.eval (fun _ => t) P := ev P t
  have hnat (n : ℕ) : q.eval (n : ℝ) = q.eval 0 := by
    induction n with
    | zero => simp
    | succ k ih =>
      have := hP (fun _ => k)
      simp only [MvPolynomial.eval_X, map_add, map_one, ← hq] at this
      rw [Nat.cast_succ, ← this, ih]
  have hz : q - Polynomial.C (q.eval 0) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot (q - Polynomial.C (q.eval 0))
      (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ)) Nat.cast_injective
        fun n => by simp [Polynomial.IsRoot, hnat n])
  have hc (t : ℝ) : MvPolynomial.eval (fun _ => t) P = q.eval 0 := by
    rw [← hq]; simpa [sub_eq_zero] using congrArg (Polynomial.eval t) hz
  have e0 := happ (fun _ => 0) (Or.inl rfl)
  have e1 := happ (fun _ => 1 / 2) (Or.inr rfl)
  rw [hc 0] at e0; rw [hc (1 / 2)] at e1
  have h0 : h (fun _ => 0) = 1 := by simp [h]
  have h1 : h (fun _ => 1 / 2) = -1 := by
    dsimp [h]; rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  rw [h0, abs_lt] at e0; rw [h1, abs_lt] at e1
  linarith
