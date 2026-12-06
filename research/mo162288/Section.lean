import Mathlib

/-!
# Positive sections of a finitely generated cone

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
These are geometric component lemmas for MO162288, not a full solution.
-/

open scoped BigOperators

namespace MO162288Section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def generated (x : ι → E) : Set E :=
  {v | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • x i}

noncomputable def normalized (x : ι → E) (u : E) (i : ι) : E :=
  (inner ℝ u (x i))⁻¹ • x i

theorem generated_convex (x : ι → E) : Convex ℝ (generated x) := by
  rintro v ⟨c, hc, rfl⟩ w ⟨d, hd, rfl⟩ a b ha hb _
  refine ⟨fun i => a * c i + b * d i,
    fun i => add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg hb (hd i)), ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, add_smul, mul_smul]

theorem normalized_inner (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (i : ι) :
    inner ℝ u (normalized x u i) = 1 := by
  simp [normalized, inner_smul_right, ne_of_gt (hp i)]

theorem normalized_mem (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (i : ι) :
    normalized x u i ∈ generated x := by
  classical
  refine ⟨fun j => if j = i then (inner ℝ u (x i))⁻¹ else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs
    · exact inv_nonneg.mpr (hp i).le
    · norm_num
  · simp [normalized]

/-- A strictly positive affine section is exactly the convex hull of the
normalized generators. This also works when the cone is not full-dimensional. -/
theorem section_eq_convexHull (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) :
    generated x ∩ {v | inner ℝ u v = 1} =
      convexHull ℝ (Set.range (normalized x u)) := by
  classical
  apply Set.Subset.antisymm
  · rintro v ⟨⟨c, hc, hv⟩, huv⟩
    apply mem_convexHull_of_exists_fintype
      (fun i => c i * inner ℝ u (x i)) (normalized x u)
    · exact fun i => mul_nonneg (hc i) (le_of_lt (hp i))
    · rw [hv] at huv
      change inner ℝ u (∑ i, c i • x i) = 1 at huv
      simpa only [inner_sum, inner_smul_right] using huv
    · intro i
      exact Set.mem_range_self i
    · rw [hv]
      apply Finset.sum_congr rfl
      intro i _
      simp [normalized, smul_smul, ne_of_gt (hp i)]
  · apply convexHull_min
    · rintro v ⟨i, rfl⟩
      exact ⟨normalized_mem x u hp i, normalized_inner x u hp i⟩
    · apply (generated_convex x).inter
      intro v hv w hw a b ha hb hab
      change inner ℝ u (a • v + b • w) = 1
      change inner ℝ u v = 1 at hv
      change inner ℝ u w = 1 at hw
      simpa [inner_add_right, inner_smul_right, hv, hw] using hab

theorem normalized_gram_nonneg (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i))
    (hg : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) (i j : ι) :
    0 ≤ inner ℝ (normalized x u i) (normalized x u j) := by
  simp only [normalized, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt (hp j)))
    (mul_nonneg (inv_nonneg.mpr (le_of_lt (hp i))) (hg i j))

theorem original_orthogonal_of_normalized (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (i j : ι)
    (hz : inner ℝ (normalized x u i) (normalized x u j) = 0) :
    inner ℝ (x i) (x j) = 0 := by
  simp only [normalized, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (inv_ne_zero (ne_of_gt (hp j))))).resolve_left (inv_ne_zero (ne_of_gt (hp i)))

end MO162288Section

#print axioms MO162288Section.section_eq_convexHull
#print axioms MO162288Section.normalized_gram_nonneg
#print axioms MO162288Section.original_orthogonal_of_normalized
