import InteriorSection
import PlanarCoordinates

/-!
# Choosing a genuine planar section through two normalized rays

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open Set
open MO162288Boundary MO162288Interior MO162288Coordinates

namespace MO162288Plane

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_section_plane (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i))
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hdim : 3 ≤ Module.finrank ℝ E)
    (p q : E) (hpq : p ≠ q)
    (hup : inner ℝ u p = 1) (huq : inner ℝ u q = 1) :
    ∃ (A : AffineSubspace ℝ E) (φ : Plane →ᵃⁱ[ℝ] E),
      Set.range φ = A ∧ p ∈ A ∧ q ∈ A ∧
      (∀ v ∈ A, inner ℝ u v = 1) ∧
      φ 0 ∈ interior {v | Generated x v} := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range ![p, q])
  have hSrank : Module.finrank ℝ S ≤ 2 := by
    have h := finrank_range_le_card (R := ℝ) ![p, q]
    change Module.finrank ℝ S ≤ Fintype.card (Fin 2) at h
    simpa only [Fintype.card_fin] using h
  have hS : S ≠ ⊤ := by
    intro heq
    rw [heq, finrank_top] at hSrank
    omega
  obtain ⟨v, hvi, huv, hvS⟩ := exists_normalized_interior_outside x u hp hspan S hS
  have hpS : p ∈ S := Submodule.subset_span ⟨0, by simp⟩
  have hqS : q ∈ S := Submodule.subset_span ⟨1, by simp⟩
  have hAI : AffineIndependent ℝ ![p, q, v] :=
    affineIndependent_of_ne_of_mem_of_mem_of_notMem
      (s := S.toAffineSubspace) hpq hpS hqS hvS
  let A : AffineSubspace ℝ E := affineSpan ℝ (Set.range ![p, q, v])
  have hpA : p ∈ A := subset_affineSpan ℝ _ ⟨0, by simp⟩
  have hqA : q ∈ A := subset_affineSpan ℝ _ ⟨1, by simp⟩
  have hvA : v ∈ A := subset_affineSpan ℝ _ ⟨2, by simp⟩
  have hAdim : Module.finrank ℝ A.direction = 2 := by
    have h := hAI.finrank_vectorSpan
    simp only [Fintype.card_fin] at h
    change Module.finrank ℝ (affineSpan ℝ (Set.range ![p, q, v])).direction = 2
    rw [AffineSubspace.direction_affineSpan]
    omega
  let f : E →ₗ[ℝ] ℝ := innerₗ E u
  let H : AffineSubspace ℝ E := AffineSubspace.mk' p (LinearMap.ker f)
  have hH (z : E) : z ∈ H ↔ inner ℝ u z = 1 := by
    change z ∈ AffineSubspace.mk' p (LinearMap.ker f) ↔ _
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    change inner ℝ u (z - p) = 0 ↔ inner ℝ u z = 1
    rw [inner_sub_right, hup]
    exact sub_eq_zero
  have hAH : A ≤ H := by
    apply affineSpan_le.mpr
    rintro z ⟨i, rfl⟩
    apply (hH _).mpr
    fin_cases i <;> simp [hup, huq, huv]
  obtain ⟨φ, hrange, hzero⟩ := exists_plane_coordinates A v hvA hAdim
  refine ⟨A, φ, hrange, hpA, hqA, ?_, ?_⟩
  · intro z hz
    exact (hH z).mp (hAH hz)
  · rw [hzero]
    exact hvi

end MO162288Plane

#print axioms MO162288Plane.exists_section_plane
