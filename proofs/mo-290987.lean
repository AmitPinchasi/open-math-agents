import OMAStatements.S_mo_290987
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290987.main := by
  classical
  have rbd {n : ℕ} (Q : Finset ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (ent : ∀ i j, A i j ∈ Q) :
      (Set.range A.row).ncard ≤ Q.card ^ A.rank := by
    obtain ⟨T, hT, card, sp, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range A.col)
    let code (w : Set.range A.row) (c : T) : Q := ⟨c.1 w.2.choose, by obtain ⟨j, hj⟩ := hT c.2; rw [← hj]; exact ent _ _⟩
    have inj : Function.Injective code := fun u v he => Subtype.ext <| by
      rw [← u.2.choose_spec, ← v.2.choose_spec]; ext j
      refine Submodule.span_induction (p := fun c _ => c u.2.choose = c v.2.choose)
        (fun w hw => congrArg Subtype.val (congrFun he ⟨w, hw⟩)) rfl
        (fun _ _ _ _ hx hy => by simp [hx, hy]) (fun _ _ _ hx => by simp [hx])
        (sp ▸ Submodule.subset_span ⟨j, rfl⟩ : A.col j ∈ Submodule.span ℝ (T : Set (Fin n → ℝ)))
    have h := Nat.card_le_card_of_injective code inj
    rw [Nat.card_coe_set_eq] at h
    simpa [Nat.card_fun, card, A.rank_eq_finrank_span_cols] using h
  intro Q ⟨c, hc⟩
  refine ⟨fun n A ent => ⟨rbd Q A ent, by simpa [Matrix.row_transpose, Matrix.rank_transpose] using rbd Q A.transpose fun i j => ent j i⟩, fun s => ?_⟩
  let I := (Fin s → Q) ⊕ Fin s
  let A : Matrix I I ℝ := fun i j => match i, j with | .inl w, .inr k | .inr k, .inl w => w k | _, _ => c
  have sym : A.IsSymm := Matrix.ext fun i j => by cases i <;> cases j <;> rfl
  let vc : I → Fin s → ℝ := Sum.elim (fun w k => (w k : ℝ) - c) fun _ _ => 0
  let pr : I → Fin s → ℝ := Sum.elim (fun _ _ => 0) fun j k => if k = j then 1 else 0
  let X : Matrix I (Unit ⊕ (Fin s ⊕ Fin s)) ℝ := fun i => Sum.elim (fun _ => 1) (Sum.elim (vc i) (pr i))
  let Y : Matrix (Unit ⊕ (Fin s ⊕ Fin s)) I ℝ := fun k j => Sum.elim (fun _ => c) (Sum.elim (pr j) (vc j)) k
  have fac : A = X * Y := Matrix.ext fun i j => by
    rw [Matrix.mul_apply]; cases i <;> cases j <;> simp [A, X, Y, pr, vc, Fintype.sum_sum_type, mul_ite, ite_mul]
  have sz : Q.card ^ s ≤ (Set.range A.row).ncard := by
    have ct := Nat.card_le_card_of_injective (fun w : Fin s → Q => (⟨A.row (.inl w), .inl w, rfl⟩ : Set.range A.row))
      fun v w he => funext fun k => Subtype.ext (congrFun (congrArg Subtype.val he) (.inr k))
    rw [Nat.card_coe_set_eq] at ct; simpa [Nat.card_fun] using ct
  exact ⟨A, sym, fun i j => by cases i <;> cases j <;> first | exact hc | exact Subtype.prop _,
    by rw [fac]; simpa [two_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using (Matrix.rank_mul_le_left X Y).trans X.rank_le_card_width,
    sz, (show A.col = A.row by rw [← Matrix.row_transpose, sym]) ▸ sz⟩
