import OMAStatements.S_arxiv_2609_35923

open Matrix OMA.S_arxiv_2609_35923

private lemma trace_inv (B : Matrix (Fin 3) (Fin 3) ℝ) :
    deltaSix B = -(B * Bᵀ - Bᵀ * B).det := by
  let X := B * Bᵀ
  let Y := Bᵀ * B
  have htr : trace (X - Y) = 0 := by rw [trace_sub, trace_mul_comm B Bᵀ, sub_self]
  have hcube : trace ((X - Y) * (X - Y) * (X - Y)) = 3 * (X - Y).det := by
    have hdiag : (X - Y) 2 2 = -(X - Y) 0 0 - (X - Y) 1 1 := by
      simp only [Matrix.trace, diag_apply, Fin.sum_univ_three] at htr; linarith
    simp only [Matrix.trace, diag_apply, mul_apply, Fin.sum_univ_three, det_fin_three, hdiag]; ring
  rw [show (X - Y) * (X - Y) * (X - Y) = X * X * X - X * X * Y - X * Y * X + X * Y * Y -
      Y * X * X + Y * X * Y + Y * Y * X - Y * Y * Y by noncomm_ring] at hcube
  simp only [trace_add, trace_sub] at hcube
  have h1 : trace (B * B * Bᵀ * B * Bᵀ * Bᵀ) = trace (Y * X * X) := by
    rw [trace_mul_comm]; congr 1; dsimp [X, Y]; noncomm_ring
  have h2 : trace (Bᵀ * Bᵀ * B * Bᵀ * B * B) = trace (X * Y * Y) := by
    rw [trace_mul_comm]; congr 1; dsimp [X, Y]; noncomm_ring
  have h3 : trace (X * X * X) = trace (Y * Y * Y) := by
    rw [show X * X * X = B * (Bᵀ * B * Bᵀ * B * Bᵀ) by dsimp [X]; noncomm_ring, trace_mul_comm]
    congr 1; dsimp [Y]; noncomm_ring
  unfold deltaSix; rw [h1, h2]
  linarith [trace_mul_cycle X X Y, trace_mul_cycle X Y X,
    trace_mul_cycle Y X Y, trace_mul_cycle Y Y X]

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_35923.main := by
  refine ⟨fun S v hS => ?_, fun s v => by simp [krylov, det_fin_three, mulVec_diagonal]; ring⟩
  dsimp only
  rw [trace_inv]
  refine ⟨rfl, ?_⟩
  have h10 : S 1 0 = S 0 1 := congrFun (congrFun hS 0) 1
  have h20 : S 2 0 = S 0 2 := congrFun (congrFun hS 0) 2
  have h21 : S 2 1 = S 1 2 := congrFun (congrFun hS 1) 2
  simp [det_fin_three, krylov, crossMatrix, mul_apply, mulVec, dotProduct,
    Fin.sum_univ_three, h10, h20, h21]; ring
