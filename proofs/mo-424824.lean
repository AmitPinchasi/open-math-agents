import OMAStatements.S_mo_424824
import Mathlib

open OMA.S_mo_424824

theorem OMA.solution : type_of% @OMA.S_mo_424824.main := by
  have rr {n : ℕ} (U : Submodule ℂ (V n × V n)) (h : Function.Bijective (first U)) (v : U) :
      readRoot U h v.1.1 = v.1.2 := by
    change ((LinearEquiv.ofBijective (first U) h).symm (LinearEquiv.ofBijective (first U) h v)).1.2 = _
    rw [LinearEquiv.symm_apply_apply]
  intro n _ x T; refine ⟨fun hT => ?_, fun ⟨W, h, he⟩ => ?_⟩
  · have inv : T.graph.map (block x) ≤ T.graph := by
      rintro _ ⟨v, hv, rfl⟩; change convolution x v.1 = T v.2; rw [show v.2 = T v.1 from hv, ← hT]; rfl
    have fix (k : ℕ) : grow (block x) T.graph k = T.graph := by
      induction k with | zero => rfl | succ k ih => simp [grow, ih, sup_eq_left.2 inv]
    have bij : Function.Bijective (first T.graph) :=
      ⟨fun u v e => Subtype.ext (Prod.ext e ((T.mem_graph_iff _).1 u.2 |>.trans ((congrArg T e).trans ((T.mem_graph_iff _).1 v.2).symm))),
       fun v => ⟨⟨(v, T v), rfl⟩, rfl⟩⟩
    exact ⟨T.graph, by dsimp only; rw [fix]; exact ⟨bij, LinearMap.ext fun v => (rr T.graph bij ⟨(v, T v), rfl⟩).symm⟩⟩
  · let p := grow (block x) W
    have stb : (p (2 * n)).map (block x) ≤ p (2 * n) := by
      by_contra hn
      have neq : p (2 * n) ≠ p (2 * n + 1) := fun e => hn (le_sup_right.trans e.symm.le)
      have prp {i j : ℕ} (hi : p i = p (i + 1)) (hij : i ≤ j) : p j = p (j + 1) := by
        induction j, hij using Nat.le_induction with
        | base => exact hi
        | succ j _ ih => change p j ⊔ (p j).map _ = p (j + 1) ⊔ (p (j + 1)).map _; rw [ih]
      have dm (k : ℕ) (hk : k ≤ 2 * n + 1) : k ≤ Module.finrank ℂ (p k) := by
        induction k with
        | zero => omega
        | succ k ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
            (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun e => neq (prp e (by omega)))))
      have ub := (p (2 * n + 1)).finrank_le
      have hd : Module.finrank ℂ (V n × V n) = 2 * n := by simp [V, Module.finrank_prod, two_mul]
      have := dm (2 * n + 1) le_rfl; omega
    have eqOn (v : p (2 * n)) : T v.1.1 = v.1.2 := he ▸ rr (p (2 * n)) h v
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := h.surjective v
    change T (T w.1.1) = convolution x w.1.1
    rw [eqOn w]; exact eqOn ⟨block x w.1, stb ⟨w.1, w.2, rfl⟩⟩
