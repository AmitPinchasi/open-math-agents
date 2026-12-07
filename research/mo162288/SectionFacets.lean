import BoundarySupport
import HullEnumeration

/-!
# A supporting edge of a planar section lies in an ambient cone facet

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open Set
open MO162288Boundary MO162288Facet MO162288Support

namespace MO162288SectionFacets

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem edge_midpoint_not_interior {n : ℕ} (Q : Polygon Plane n)
    (hn : 3 ≤ n) (hQi : Function.Injective Q.vertices)
    (hs : ∀ i r : Fin n, 0 ≤ MO162288Hull.PlanarArea.det2
      (MO162288Hull.edgeVec Q i) (Q r - Q i)) (i : Fin n) :
    midpoint ℝ (Q i) (Q (finRotate n i)) ∉
      interior (convexHull ℝ (Set.range Q.vertices)) := by
  intro hm
  have h := MO162288Hull.strictRadial_of_support_of_interior Q
    (midpoint ℝ (Q i) (Q (finRotate n i))) hn hQi hm hs i
  have hz : MO162288Hull.PlanarArea.det2
      (Q i - midpoint ℝ (Q i) (Q (finRotate n i)))
      (Q (finRotate n i) - midpoint ℝ (Q i) (Q (finRotate n i))) = 0 := by
    simp only [midpoint_eq_smul_add, MO162288Hull.PlanarArea.det2,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    norm_num [invOf_eq_inv] <;> ring
  rw [hz] at h
  exact (lt_irrefl 0) h

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- This is the exact facet bridge for a two-dimensional affine slice:
both endpoints of every supporting section edge lie on one ambient facet. -/
theorem section_edge_facet (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (φ : Plane →ᵃⁱ[ℝ] E) {n : ℕ} (Q : Polygon Plane n)
    (hn : 3 ≤ n) (hQi : Function.Injective Q.vertices)
    (hHull : φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range Q.vertices))
    (hs : ∀ i r : Fin n, 0 ≤ MO162288Hull.PlanarArea.det2
      (MO162288Hull.edgeVec Q i) (Q r - Q i)) (i : Fin n) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧
      g (φ (Q i)) = 0 ∧ g (φ (Q (finRotate n i))) = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ (faceSet x g)) + 1 =
        Module.finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  have hgen : ∀ j : Fin n, Generated x (φ (Q j)) := by
    intro j
    change Q j ∈ φ ⁻¹' {v | Generated x v}
    rw [hHull]
    exact subset_convexHull ℝ _ ⟨j, rfl⟩
  let m : Plane := midpoint ℝ (Q i) (Q (finRotate n i))
  have hm : Generated x (φ m) := by
    change m ∈ φ ⁻¹' {v | Generated x v}
    rw [hHull]
    apply Convex.midpoint_mem (convex_convexHull ℝ _)
    · exact subset_convexHull ℝ _ ⟨i, rfl⟩
    · exact subset_convexHull ℝ _ ⟨finRotate n i, rfl⟩
  have hmi : φ m ∉ interior {v | Generated x v} := by
    intro hin
    have hop : IsOpen (φ ⁻¹' interior {v | Generated x v}) :=
      isOpen_interior.preimage φ.continuous
    have hsub : φ ⁻¹' interior {v | Generated x v} ⊆
        convexHull ℝ (Set.range Q.vertices) := by
      rw [← hHull]
      exact Set.preimage_mono interior_subset
    have hmopen : m ∈ interior (φ ⁻¹' interior {v | Generated x v}) := by
      rw [hop.interior_eq]
      exact hin
    exact edge_midpoint_not_interior Q hn hQi hs i (interior_mono hsub hmopen)
  obtain ⟨g, hg, hgp, hgm, hdim⟩ := boundary_facet x hspan hm hmi
  have ha : 0 ≤ g (φ (Q i)) := functional_nonneg_on_generated x g hg (hgen i)
  have hb : 0 ≤ g (φ (Q (finRotate n i))) :=
    functional_nonneg_on_generated x g hg (hgen (finRotate n i))
  have hmid : φ m = midpoint ℝ (φ (Q i)) (φ (Q (finRotate n i))) :=
    φ.toAffineMap.map_midpoint _ _
  rw [hmid, midpoint_eq_smul_add, map_smul, map_add] at hgm
  norm_num [smul_eq_mul] at hgm
  rw [← finRotate_apply i] at hgm
  exact ⟨g, hg, hgp, by linarith, by linarith, hdim⟩

end MO162288SectionFacets

#print axioms MO162288SectionFacets.edge_midpoint_not_interior
#print axioms MO162288SectionFacets.section_edge_facet
