import AffineIntersection
import ExtremeGenerators
import PlaneChoice
import HullEnumeration

/-!
# A finite supporting polygon through two original extreme rays

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
This integrates positive cone sections, affine-plane coordinates and finite
convex-hull boundary ordering. The imported polygon support theorem carries
the Math Lab attribution recorded in HullSupport and EdgeOrder.
-/

open Set
open MO162288Boundary MO162288Section MO162288Extreme
open MO162288Coordinates MO162288Plane MO162288AffineIntersection

namespace MO162288FiniteSection

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem extreme_preimage (φ : Plane →ᵃⁱ[ℝ] E) (K : Set E) (v : Plane)
    (hv : φ v ∈ extremePoints ℝ K) : v ∈ extremePoints ℝ (φ ⁻¹' K) := by
  refine ⟨hv.1, ?_⟩
  intro y hy z hz hseg
  apply φ.injective
  apply hv.2 hy hz
  change φ.toAffineMap v ∈ openSegment ℝ (φ.toAffineMap y) (φ.toAffineMap z)
  rw [← image_openSegment ℝ φ.toAffineMap y z]
  exact ⟨v, hseg, rfl⟩

/-- A full-dimensional acute-cone input admits a finite supporting planar
polygon whose lifted vertices include any two specified distinct rays. -/
theorem exists_finite_section (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i))
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hdim : 3 ≤ Module.finrank ℝ E) (hx : Irredundant x)
    (i j : ι) (hij : i ≠ j) :
    ∃ (φ : Plane →ᵃⁱ[ℝ] E) (n : ℕ) (Q : Polygon Plane n),
      3 ≤ n ∧ Function.Injective Q.vertices ∧
      φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range Q.vertices) ∧
      (∀ v, inner ℝ u (φ v) = 1) ∧
      φ 0 ∈ interior {v | Generated x v} ∧
      (∀ a b : Fin n, 0 ≤ MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec Q a) (Q b - Q a)) ∧
      (MO162288Hull.closedWalkOfPolygon Q).IsCyclicCCWEdgeSort
        (Equiv.refl (Fin n)) ∧
      ∃ a b : Fin n, φ (Q a) = normalized x u i ∧ φ (Q b) = normalized x u j := by
  classical
  let p := normalized x u
  have hpij : p i ≠ p j := fun h => hij ((normalized_injective x u hp hx) h)
  obtain ⟨A, φ, hrange, hpi, hpj, hheight, hzero⟩ :=
    exists_section_plane x u hp hspan hdim (p i) (p j) hpij
      (normalized_inner x u hp i) (normalized_inner x u hp j)
  have hφA (v : Plane) : φ v ∈ A := by
    change φ v ∈ (A : Set E)
    rw [← hrange]
    exact Set.mem_range_self v
  have hφheight (v : Plane) : inner ℝ u (φ v) = 1 := hheight _ (hφA v)
  have hbase := section_eq_convexHull x u hp
  have hprebase : φ ⁻¹' convexHull ℝ (Set.range p) = φ ⁻¹' {v | Generated x v} := by
    ext v
    constructor
    · intro hv
      have hm : φ v ∈ generated x ∩ {w | inner ℝ u w = 1} := by
        rw [hbase]
        exact hv
      exact hm.1
    · intro hv
      have hm : φ v ∈ generated x ∩ {w | inner ℝ u w = 1} := ⟨hv, hφheight v⟩
      rw [hbase] at hm
      exact hm
  obtain ⟨k, q, hq⟩ := exists_finite_affine_intersection p A
  have hqrange (a : Fin k) : q a ∈ Set.range φ := by
    rw [hrange]
    have hm := subset_convexHull ℝ (Set.range q) (Set.mem_range_self a)
    rw [hq] at hm
    exact hm.2
  obtain ⟨r, hr, hrhull⟩ := finite_hull_preimage φ q hqrange
  have hfinite : φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range r) := by
    rw [← hrhull, hq, Set.preimage_inter, hprebase]
    have hpreA : φ ⁻¹' (A : Set E) = Set.univ := Set.eq_univ_of_forall hφA
    rw [hpreA, Set.inter_univ]
  let s : Finset Plane := Finset.univ.image r
  have hs : (s : Set Plane) = Set.range r := by simp [s]
  have hint : (interior (convexHull ℝ (s : Set Plane))).Nonempty := by
    rw [hs, ← hfinite]
    exact interior_preimage_nonempty φ _ hzero
  obtain ⟨n, Q, hn, hQi, hQe, hQh, hQs, hQo⟩ :=
    MO162288Hull.finite_hull_ordered_boundary s hint
  have hpreQ : φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range Q.vertices) := by
    rw [hQh, hs]
    exact hfinite
  have hvertex (a : ι) (ha : p a ∈ A) : ∃ t : Fin n, φ (Q t) = p a := by
    have hm : p a ∈ Set.range φ := by rw [hrange]; exact ha
    obtain ⟨v, hv⟩ := hm
    have he : φ v ∈ extremePoints ℝ (convexHull ℝ (Set.range p)) := by
      rw [hv]
      exact normalized_mem_extremePoints x u hp hx a
    have hev := extreme_preimage φ (convexHull ℝ (Set.range p)) v he
    rw [hprebase, hfinite, ← hs] at hev
    rw [← hQe] at hev
    obtain ⟨t, ht⟩ := hev
    exact ⟨t, by rw [ht, hv]⟩
  obtain ⟨a, ha⟩ := hvertex i hpi
  obtain ⟨b, hb⟩ := hvertex j hpj
  exact ⟨φ, n, Q, hn, hQi, hpreQ, hφheight, hzero, hQs, hQo, a, b, ha, hb⟩

end MO162288FiniteSection

#print axioms MO162288FiniteSection.extreme_preimage
#print axioms MO162288FiniteSection.exists_finite_section
