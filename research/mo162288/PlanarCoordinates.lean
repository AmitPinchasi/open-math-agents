import Mathlib

/-!
# Isometric coordinates for two-dimensional affine sections

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open Set
namespace MO162288Coordinates

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every affine plane has ordinary Euclidean planar coordinates. -/
theorem exists_plane_coordinates (A : AffineSubspace ℝ E)
    (o : E) (ho : o ∈ A) (hdim : Module.finrank ℝ A.direction = 2) :
    ∃ φ : Plane →ᵃⁱ[ℝ] E, Set.range φ = A ∧ φ 0 = o := by
  letI : Nonempty A := ⟨⟨o, ho⟩⟩
  let b : OrthonormalBasis (Fin 2) ℝ A.direction :=
    (stdOrthonormalBasis ℝ A.direction).reindex (finCongr hdim)
  let e : Plane ≃ᵃⁱ[ℝ] A := b.repr.symm.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (⟨o, ho⟩ : A))
  let φ : Plane →ᵃⁱ[ℝ] E := A.subtypeₐᵢ.comp e.toAffineIsometry
  refine ⟨φ, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨p, rfl⟩
      exact (e p).property
    · intro hv
      refine ⟨e.symm ⟨v, hv⟩, ?_⟩
      change ((e (e.symm ⟨v, hv⟩) : A) : E) = v
      rw [e.apply_symm_apply]
  · change ((e 0 : A) : E) = o
    simp [e]

/-- A finite hull contained in an affine isometric plane pulls back to a
finite planar hull, without choosing an ambient inverse map. -/
theorem finite_hull_preimage {ι : Type*} [Fintype ι]
    (φ : Plane →ᵃⁱ[ℝ] E) (q : ι → E) (hq : ∀ i, q i ∈ Set.range φ) :
    ∃ p : ι → Plane, (∀ i, φ (p i) = q i) ∧
      φ ⁻¹' convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) := by
  choose p hp using hq
  refine ⟨p, hp, ?_⟩
  have hr : φ '' Set.range p = Set.range q := by
    ext v
    constructor
    · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hp i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, ⟨i, rfl⟩, hp i⟩
  have hh := φ.toAffineMap.image_convexHull (Set.range p)
  change φ '' convexHull ℝ (Set.range p) = convexHull ℝ (φ '' Set.range p) at hh
  rw [hr] at hh
  rw [← hh]
  exact Set.preimage_image_eq _ φ.injective

/-- An ambient interior point on the coordinate plane gives a nonempty
interior in the planar preimage. -/
theorem interior_preimage_nonempty (φ : Plane →ᵃⁱ[ℝ] E) (K : Set E)
    (ho : φ 0 ∈ interior K) : (interior (φ ⁻¹' K)).Nonempty := by
  have hopen : IsOpen (φ ⁻¹' interior K) := isOpen_interior.preimage φ.continuous
  have hz : (0 : Plane) ∈ interior (φ ⁻¹' interior K) := by
    rw [hopen.interior_eq]
    exact ho
  exact ⟨0, interior_mono (Set.preimage_mono interior_subset) hz⟩

end MO162288Coordinates

#print axioms MO162288Coordinates.exists_plane_coordinates
#print axioms MO162288Coordinates.finite_hull_preimage
