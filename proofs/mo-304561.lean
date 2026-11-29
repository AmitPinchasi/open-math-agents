import OMAStatements.S_mo_304561

open Finset SimpleGraph OMA.S_mo_304561

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304561.main) := by
  classical
  intro h
  let G : SimpleGraph (Fin 1) := ⊥
  obtain ⟨F, -, hp, hi⟩ := h 1 G
  have h1 : inertia G 1 = 1 := by
    have hz : (G.isHermitian_adjMatrix ℝ).eigenvalues = 0 :=
      (G.isHermitian_adjMatrix ℝ).eigenvalues_eq_zero_iff.2 (by ext i j; simp [G])
    unfold inertia; simp [hz]
  have h0 : ∑ H ∈ F, subInertia H 1 = 0 := sum_eq_zero fun H hH => by
    have hemp : IsEmpty H.verts := ⟨fun ⟨x, hx⟩ => hp H hH <| le_antisymm le_top
      ⟨fun i _ => by rwa [Subsingleton.elim i x], fun _ _ ha => ha.elim⟩⟩
    unfold subInertia inertia; simp
  linarith [hi 1]
