import OMAStatements.S_mo_418670
import Mathlib

open DihedralGroup

theorem OMA.solution : type_of% @OMA.S_mo_418670.main := by
  let _ : TopologicalSpace (DihedralGroup 0) := ⊥
  let _ : DiscreteTopology (DihedralGroup 0) := ⟨rfl⟩
  let K : Subgroup (DihedralGroup 0) :=
    { carrier := {1, sr 0}, one_mem' := .inl rfl
      mul_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
      inv_mem' := by rintro _ (rfl | rfl) <;> simp }
  have oz (L : Subgroup (DihedralGroup 0)) (hc : IsCompact (L : Set (DihedralGroup 0))) {i : ZMod 0} (hi : r i ∈ L) : i = 0 := by
    let _ : Finite L := Set.finite_coe_iff.2 (isCompact_iff_finite.1 hc)
    obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.1 (L.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨r i, hi⟩ : L)))
    simp only [Subgroup.coe_subtype, r_pow, ← r_zero, r.injEq] at he
    exact (mul_eq_zero.1 he).resolve_right (Nat.cast_ne_zero.2 hk.ne')
  have ne1 (g : DihedralGroup 0) : g * sr 1 * g⁻¹ ≠ 1 := by
    intro h; cases g <;> simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr, ← r_zero] at h <;> cases h
  refine ⟨sr 1, K, orderOf_sr 1, ((Set.finite_singleton _).insert _).isCompact,
    fun L hKL hc => le_antisymm (fun y hy => ?_) hKL, fun g hg => ?_,
    fun T hc g hg => ne1 g (hc.isPreconnected.subsingleton hg T.one_mem)⟩
  · cases y with
    | r i => rw [oz L hc hy, r_zero]; exact .inl rfl
    | sr i => have hr : r i ∈ L := by simpa using L.mul_mem (hKL (.inr rfl)) hy
              rw [oz L hc hr]; exact .inr rfl
  · rcases Set.mem_insert_iff.1 hg with h | h
    · exact ne1 g h
    · rw [Set.mem_singleton_iff] at h
      cases g with
      | r i => simp only [inv_r, r_mul_sr, sr_mul_r, sr.injEq] at h; change (1 : ℤ) - i.valMinAbs + -i.valMinAbs = 0 at h; omega
      | sr i => simp only [inv_sr, sr_mul_sr, r_mul_sr, sr.injEq] at h; change i.valMinAbs - (1 - i.valMinAbs) = 0 at h; omega
