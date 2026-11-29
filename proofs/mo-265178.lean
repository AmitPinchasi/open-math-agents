import OMAStatements.S_mo_265178
import Mathlib

private theorem red {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (s : Finset (Fin n)) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hz : ∀ j ∉ s, x j = 0) (he : A.mulVec x = b) :
    ∃ (t : Finset (Fin n)) (y : Fin n → ℝ), LinearIndepOn ℝ (fun j i => A i j) (t : Set _) ∧
      (∀ j, 0 ≤ y j) ∧ (∀ j ∉ t, y j = 0) ∧ A.mulVec y = b := by
  classical
  by_cases hi : LinearIndepOn ℝ (fun j i => A i j) (s : Set _)
  · exact ⟨s, x, hi, hx, hz, he⟩
  obtain ⟨f, hf, j, hj, hfj⟩ := not_linearIndepOn_finset_iff.1 hi
  let g i := if i ∈ s then (if 0 < f j then f i else -f i) else 0
  have hgj : 0 < g j := by
    simp only [g, hj, ↓reduceIte]; split_ifs with h; exact h; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) hfj)
  have hg0 : A.mulVec g = 0 := by
    ext r; have hr := congrFun hf r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
    have hs' : Finset.univ.filter (· ∈ s) = s := by ext; simp
    simp only [Matrix.mulVec, dotProduct, g, mul_ite, mul_zero, ← Finset.sum_filter, hs']
    split_ifs <;> simpa [mul_comm, mul_neg, Finset.sum_neg_distrib] using hr
  obtain ⟨k, hkp, hmin⟩ := (s.filter (0 < g ·)).exists_min_image (fun i => x i / g i) ⟨j, Finset.mem_filter.2 ⟨hj, hgj⟩⟩
  obtain ⟨hks, hgk⟩ := Finset.mem_filter.1 hkp
  let c := x k / g k
  have hc : 0 ≤ c := div_nonneg (hx k) hgk.le
  refine red A b (s.erase k) (fun i => x i - c * g i) (fun i => ?_) (fun i hi' => ?_)
    (by change A.mulVec (x - c • g) = b; simp [Matrix.mulVec_sub, Matrix.mulVec_smul, hg0, he])
  · by_cases hp : 0 < g i
    · have his : i ∈ s := by by_contra hns; simp [g, hns] at hp
      exact sub_nonneg.2 ((le_div_iff₀ hp).1 (hmin i (Finset.mem_filter.2 ⟨his, hp⟩)))
    · exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos hc (not_lt.1 hp)).trans (hx i))
  · by_cases hik : i = k
    · subst hik; simp [c, hgk.ne']
    · have hns : i ∉ s := fun hs => hi' (Finset.mem_erase.2 ⟨hik, hs⟩)
      simp [hz i hns, g, hns]
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hks

theorem OMA.solution : type_of% @OMA.S_mo_265178.main := by
  classical
  rintro m n A b _ ⟨x, hx, he⟩
  obtain ⟨s, y, hi, hy, hz, hyb⟩ := red A b Finset.univ x hx (by simp) he
  let hsub : (s : Set (Fin n)) ⊆ Set.univ := Set.subset_univ _
  exact ⟨hi.extend hsub, y, hi.linearIndepOn_extend hsub,
    by simpa [Set.image_univ] using hi.span_image_extend_eq_span_image hsub,
    hy, fun j hj => hz j fun hs => hj (hi.subset_extend hsub hs), hyb⟩
