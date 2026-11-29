import OMAStatements.S_mo_30610
import Mathlib

open Matrix

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
private abbrev M4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ

private def phi (p : M2 × M2) : M4 :=
  fromBlocks (diagonal ![p.1 0 0, p.2 0 0]) (diagonal ![p.1 0 1, p.2 0 1])
    (diagonal ![p.1 1 0, p.2 1 0]) (diagonal ![p.1 1 1, p.2 1 1])

private def psi (X : M4) : M2 × M2 :=
  (of ![![X (.inl 0) (.inl 0), X (.inl 0) (.inr 0)], ![X (.inr 0) (.inl 0), X (.inr 0) (.inr 0)]],
   of ![![X (.inl 1) (.inl 1), X (.inl 1) (.inr 1)], ![X (.inr 1) (.inl 1), X (.inr 1) (.inr 1)]])

private lemma phi_mul (p q : M2 × M2) : phi (p * q) = phi p * phi q := by
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [phi, Matrix.mul_apply, Fin.sum_univ_two, fromBlocks, diagonal]

private lemma phi_mem (A B : M2) (hA : A.det = 1) (hB : B.det = 1) : phi (A, B) ∈ symplecticGroup (Fin 2) ℝ := by
  rw [SymplecticGroup.mem_iff]; rw [det_fin_two] at hA hB
  ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;>
    simp [phi, J, Matrix.mul_apply, fromBlocks, diagonal] <;> linarith

private def emb : SpecialLinearGroup (Fin 2) ℝ × SpecialLinearGroup (Fin 2) ℝ →* symplecticGroup (Fin 2) ℝ where
  toFun p := ⟨phi (p.1.1, p.2.1), phi_mem _ _ p.1.2 p.2.2⟩
  map_one' := Subtype.ext <| by ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [phi, fromBlocks, diagonal]
  map_mul' p q := Subtype.ext (by simpa [SpecialLinearGroup.coe_mul] using phi_mul (p.1.1, p.2.1) (q.1.1, q.2.1))

theorem OMA.solution : type_of% @OMA.S_mo_30610.main := by
  have hcl : Topology.IsClosedEmbedding (fun p => ((emb p : symplecticGroup (Fin 2) ℝ) : M4)) :=
    (Function.LeftInverse.isClosedEmbedding
      (fun ⟨A, B⟩ => Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [psi, phi])
        (by ext i j; fin_cases i <;> fin_cases j <;> simp [psi, phi]) : Function.LeftInverse psi phi)
      (by unfold psi; fun_prop) (by unfold phi; fun_prop)).comp
      (SpecialLinearGroup.isClosedEmbedding_val.prodMap SpecialLinearGroup.isClosedEmbedding_val)
  exact ⟨emb, fun _ _ h => hcl.injective (congrArg Subtype.val h), hcl⟩
