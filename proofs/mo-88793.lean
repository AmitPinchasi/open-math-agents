import OMAStatements.S_mo_88793
import Mathlib

open Polynomial OMA.S_mo_88793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88793.main) := by
  classical
  have cb (P : ℂ[X]) (h : ∀ b : ℂ, b ≠ 0 → 3 ∣ P.rootMultiplicity b) : ∃ S : ℂ[X], P.comp (X ^ 3) = S ^ 3 := by
    have hf := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
    rw [Finset.prod_multiset_map_count, Finset.prod_congr rfl fun b _ => show (X - C b) ^ P.roots.count b =
        X ^ (if b = 0 then P.rootMultiplicity b else 0) * ((X - C b) ^ (if b = 0 then 0 else P.rootMultiplicity b / 3)) ^ 3 by
      rw [count_roots]; by_cases h0 : b = 0; · subst h0; simp
      · simp [h0, ← pow_mul, Nat.div_mul_cancel (h b h0)],
      Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum, ← mul_assoc] at hf
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff (n := 3) (by decide)
    refine ⟨C γ * X ^ (∑ x ∈ P.roots.toFinset, if x = 0 then P.rootMultiplicity x else 0) *
      (∏ x ∈ P.roots.toFinset, (X - C x) ^ if x = 0 then 0 else P.rootMultiplicity x / 3).comp (X ^ 3), ?_⟩
    conv_lhs => rw [← hf]
    simp only [mul_comp, pow_comp, C_comp, X_comp, ← hγ, C_pow]; ring
  intro hm
  obtain ⟨f, h1, h2, h3⟩ := hm 3 3 (by decide) (by decide) ![0, 0, 1]
  let P := f 0 - f 1; let Q := f 2 - f 0
  have hP0 : P.eval 0 = 0 := by simp [P, h1]
  have hQ0 : Q.eval 0 ≠ 0 := by simp [Q, h1]
  obtain ⟨S, hS⟩ := cb P fun b => h2 0 1 (by decide) b
  obtain ⟨T, hT⟩ := cb Q fun b => h2 2 0 (by decide) b
  obtain ⟨U, hU⟩ := cb (P + Q) fun b hb => by rw [show P + Q = f 2 - f 1 by dsimp [P, Q]; ring]; exact h2 2 1 (by decide) b hb
  have e0 (F : ℂ[X]) : (F.comp (X ^ 3)).eval 0 = F.eval 0 := by simp [eval_comp]
  have hS0 : S.eval 0 = 0 := (pow_eq_zero_iff (n := 3) (by decide)).1 (by rw [← eval_pow, ← hS, e0, hP0])
  have hT0 : T.eval 0 ≠ 0 := fun h0 => hQ0 (by rw [← e0, hT, eval_pow, h0]; simp)
  have hSn : S ≠ 0 := by
    rintro rfl
    have hd : P.natDegree = 0 := by have := congrArg natDegree hS; simp [natDegree_comp] at this; omega
    exact sub_ne_zero.2 (h3 0 1 (by decide)) (show P = 0 by rw [eq_C_of_natDegree_eq_zero hd, coeff_zero_eq_eval_zero, hP0, C_0])
  have hUn : U ≠ 0 := by rintro rfl; exact hQ0 (by simpa [hP0] using (e0 (P + Q)).symm.trans (by rw [hU]; simp))
  obtain ⟨d, a', b', _, ⟨ha, hb, -⟩, ua, -⟩ := fermatLastTheoremWith'_polynomial (k := ℂ) (n := 3)
    (by decide) (by norm_num) S T U hSn (by rintro rfl; simp at hT0) hUn (by rw [← hS, ← hT, ← hU, add_comp])
  have hd0 : d.eval 0 = 0 := (mul_eq_zero.1 (by rwa [ha, eval_mul] at hS0)).resolve_left (ua.map (evalRingHom 0)).ne_zero
  exact hT0 (by rw [hb, eval_mul, hd0, mul_zero])
