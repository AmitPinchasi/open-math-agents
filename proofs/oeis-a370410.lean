import OMAStatements.S_oeis_a370410
import Mathlib

open OMA.S_oeis_a370410

private def pw (z : List Bool) (k : ℕ) : List Bool := (List.replicate k z).flatten

private lemma pw_add (z : List Bool) (i j : ℕ) : pw z (i + j) = pw z i ++ pw z j := by
  unfold pw; rw [List.replicate_add, List.flatten_append]

private lemma comm_pow : ∀ (m : ℕ) (u v : List Bool), u.length + v.length ≤ m → u ++ v = v ++ u →
    ∃ z i j, u = pw z i ∧ v = pw z j
  | 0, u, v, h, _ =>
    ⟨[], 0, 0, List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
  | m + 1, u, v, h, huv => by
    by_cases hu : u = []
    · exact ⟨v, 0, 1, by simp [hu, pw], by simp [pw]⟩
    by_cases hv : v = []
    · exact ⟨u, 1, 0, by simp [pw], by simp [hv, pw]⟩
    have := List.length_pos_iff.mpr hu
    have := List.length_pos_iff.mpr hv
    rcases List.append_eq_append_iff.mp huv with ⟨t, h1, h2⟩ | ⟨t, h1, h2⟩
    · have : v.length = u.length + t.length := by simp [h1]
      obtain ⟨z, i, j, hi, hj⟩ := comm_pow m u t (by omega) (h1.symm.trans h2)
      exact ⟨z, i, i + j, hi, by rw [pw_add, ← hi, ← hj]; exact h1⟩
    · have : u.length = v.length + t.length := by simp [h1]
      obtain ⟨z, i, j, hi, hj⟩ := comm_pow m v t (by omega) (h1.symm.trans h2)
      exact ⟨z, i + j, i, by rw [pw_add, ← hi, ← hj]; exact h1, hi⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a370410.main := by
  intro n hn
  suffices h : a n + A056458 n = A007055 n from ⟨h, by omega⟩
  unfold a A056458 A007055
  set A : Set (List Bool) := {w | w.length = n ∧
    ∃ u v, u ≠ [] ∧ v ≠ [] ∧ IsPal u ∧ IsPal v ∧ w = u ++ v}
  set B : Set (List Bool) := {w | w.length = n ∧ IsPal w ∧ IsPrimitive w}
  set C : Set (List Bool) := {w | w.length = n ∧ ∃ u v, IsPal u ∧ IsPal v ∧ w = u ++ v}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun w ⟨_, u, v, hu, hv, hup, hvp, hw⟩
      ⟨_, hwp, _, hprim⟩ => by
    subst hw
    unfold IsPal at hwp hup hvp
    rw [List.reverse_append, hup, hvp] at hwp
    obtain ⟨z, i, j, hi, hj⟩ := comm_pow _ u v le_rfl hwp.symm
    have hi0 : i ≠ 0 := fun h => hu (by simp [hi, h, pw])
    have hj0 : j ≠ 0 := fun h => hv (by simp [hj, h, pw])
    exact hprim ⟨z, i + j, by omega, by rw [← pw, pw_add, ← hi, ← hj]⟩
  have hunion : C = A ∪ B := by
    ext w
    refine ⟨?_, fun h => h.elim (fun ⟨hl, u, v, _, _, hup, hvp, hw⟩ => ⟨hl, u, v, hup, hvp, hw⟩)
      fun ⟨hl, hwp, _⟩ => ⟨hl, w, [], hwp, rfl, by simp⟩⟩
    rintro ⟨hl, u, v, hup, hvp, rfl⟩
    by_cases hmem : u ++ v ∈ A
    · exact Or.inl hmem
    refine Or.inr ⟨hl, ?_, fun h0 => by simp [h0] at hl; omega, ?_⟩
    · by_cases hu : u = []
      · simpa [hu] using hvp
      by_cases hv : v = []
      · simpa [hv] using hup
      exact absurd ⟨hl, u, v, hu, hv, hup, hvp, rfl⟩ hmem
    · rintro ⟨z, k, hk, hzk⟩
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      change u ++ v = pw z (k + 2) at hzk
      have hwne : pw z (k + 2) ≠ [] := fun h0 => by rw [← hzk] at h0; simp [h0] at hl; omega
      have hz : z ≠ [] := fun h0 => hwne (by simp [h0, pw])
      have hpal : IsPal (pw z (k + 2)) := by
        rw [← hzk]
        by_cases hu : u = []
        · simpa [hu] using hvp
        by_cases hv : v = []
        · simpa [hv] using hup
        exact absurd ⟨hl, u, v, hu, hv, hup, hvp, rfl⟩ hmem
      have hpr : ∀ m, (pw z m).reverse = pw z.reverse m := fun m => by
        simp [pw, List.reverse_flatten]
      have hzp : z.reverse = z := by
        unfold IsPal at hpal
        rw [hpr, show pw z.reverse (k + 2) = z.reverse ++ pw z.reverse (k + 1) by
          simp [pw, List.replicate_succ], show pw z (k + 2) = z ++ pw z (k + 1) by
          simp [pw, List.replicate_succ]] at hpal
        exact (List.append_inj hpal List.length_reverse).1
      exact hmem ⟨hl, z, pw z (k + 1), hz, by simp [pw, List.replicate_succ, hz], hzp,
        by unfold IsPal; rw [hpr, hzp], by rw [hzk]; simp [pw, List.replicate_succ]⟩
  have hfin := List.finite_length_eq Bool n
  rw [hunion, Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1)]
