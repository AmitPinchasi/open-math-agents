import OMAStatements.S_mo_443716
import Mathlib

open Matrix OMA.S_mo_443716

theorem OMA.solution : type_of% @OMA.S_mo_443716.main := by
  have cz {m n} (A : Matrix (Fin m) (Fin (n + 1)) ℂ) (p : Params n) :
      cost A p = 0 ↔ A *ᵥ vector p = 0 ∧ ∀ i, ‖vector p i‖ = 1 := by
    unfold cost
    rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp only [Finset.mem_univ, forall_true_left, Complex.normSq_eq_zero, sq_eq_zero_iff, sub_eq_zero, funext_iff, Pi.zero_apply]
    refine ⟨fun ⟨ha, hb⟩ => ⟨ha, Fin.cases (by simp [vector]) fun j => ?_⟩, fun ⟨ha, hb⟩ => ⟨ha, fun j => ?_⟩⟩
    · have hh := Complex.norm_mul_self_eq_normSq (vector p j.succ)
      simp [vector, Complex.normSq_apply, sq] at hh hb ⊢; nlinarith [hb j, norm_nonneg (⟨p.1 j, p.2 j⟩ : ℂ)]
    · have hh := Complex.norm_mul_self_eq_normSq (vector p j.succ)
      rw [hb] at hh; simpa [vector, Complex.normSq_apply, sq] using hh.symm
  refine ⟨fun m A => ⟨0, by simp, fun i => i.elim0⟩, fun m n A => ?_⟩
  have hv : Continuous (vector (n := n)) := continuous_pi <| Fin.cases continuous_const fun k => by
    simp only [vector, Fin.cons_succ, show ∀ p : Params n, (⟨p.1 k, p.2 k⟩ : ℂ) = p.1 k + p.2 k * Complex.I from fun _ => by apply Complex.ext <;> simp]
    fun_prop
  have hc : Continuous (cost A) := by
    unfold cost mulVec dotProduct
    exact (continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp
      (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hv))).add (by fun_prop)
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc (a := (-1 : Params n)) (b := 1)).exists_isMinOn
    ⟨0, by simp [Set.mem_Icc]⟩ hc.continuousOn
  refine ⟨⟨_, ⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmin hq⟩, ⟨fun ⟨z, hz, hn⟩ => ?_, fun ⟨⟨q, _, hq⟩, _⟩ => ⟨vector q, (cz A q).1 hq⟩⟩,
    fun p _ => (cz A p).1⟩
  let w := (z 0)⁻¹ • z
  have hnz : z 0 ≠ 0 := fun h => by simpa [h] using hn 0
  have hw (i) : ‖w i‖ = 1 := by simp [w, hn]
  let q : Params n := (fun j => (w j.succ).re, fun j => (w j.succ).im)
  have hq : vector q = w := funext <| Fin.cases (by simp [vector, w, hnz]) fun j => by simp [vector, q]
  refine ⟨⟨q, ⟨⟨fun j => (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (hw _))).1, fun j => (abs_le.1 ((Complex.abs_im_le_norm _).trans_eq (hw _))).1⟩,
    ⟨fun j => (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (hw _))).2, fun j => (abs_le.1 ((Complex.abs_im_le_norm _).trans_eq (hw _))).2⟩⟩,
    (cz A q).2 (hq ▸ ⟨by simp [w, mulVec_smul, hz], hw⟩)⟩, ?_⟩
  rintro _ ⟨_, _, rfl⟩; exact add_nonneg (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
