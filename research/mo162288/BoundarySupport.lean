import Section
import FacetBridge

/-!
# Supporting facets at the boundary of a spanning finite cone

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
The main bridge uses geometric Hahn–Banach and the verified finite facet
extension, with no closedness assumption needed.
-/

open scoped BigOperators
open Set
namespace MO162288Support

open MO162288Boundary MO162288Facet

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem generated_zero (x : ι → E) : Generated x 0 := by
  exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩

theorem generated_smul (x : ι → E) {v : E} (hv : Generated x v)
    {a : ℝ} (ha : 0 ≤ a) : Generated x (a • v) := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact ⟨fun i => a * c i, fun i => mul_nonneg ha (hc i),
    by simp [Finset.smul_sum, mul_smul]⟩

theorem generated_interior_nonempty (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤) :
    (interior {v | Generated x v}).Nonempty := by
  have hA : affineSpan ℝ (insert 0 (Set.range x)) = ⊤ := by
    apply SetLike.coe_injective
    rw [affineSpan_insert_zero, hspan]
    rfl
  have hI : (interior (convexHull ℝ (insert 0 (Set.range x)))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hA
  apply hI.mono
  apply interior_mono
  apply convexHull_min
  · intro v hv
    rcases hv with rfl | ⟨i, rfl⟩
    · exact generated_zero x
    · exact generated_generator x i
  · exact MO162288Section.generated_convex x

/-- Every point of a spanning cone outside its interior admits a proper
nonnegative supporting functional that vanishes at that point. -/
theorem boundary_support (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    {z : E} (hz : Generated x z) (hzi : z ∉ interior {v | Generated x v}) :
    ∃ f : E →ₗ[ℝ] ℝ, Supporting x f ∧ Proper x f ∧ f z = 0 := by
  obtain ⟨f, hfne, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (MO162288Section.generated_convex x) hzi (generated_interior_nonempty x hspan)
  have hfz : f z = 0 := by
    have h0 := hf 0 (generated_zero x)
    have h2 := hf (2 • z) (generated_smul x hz (by norm_num : (0 : ℝ) ≤ 2))
    simp only [map_zero, map_smul, smul_eq_mul] at h0 h2
    linarith
  let g : E →ₗ[ℝ] ℝ := -f.toLinearMap
  have hg : Supporting x g := by
    intro i
    have hi := hf (x i) (generated_generator x i)
    change 0 ≤ -f (x i)
    rw [hfz] at hi
    linarith
  have hgp : Proper x g := by
    by_contra hn
    have hzero : ∀ i, g (x i) = 0 := by
      intro i
      exact le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩)) (hg i)
    have hker : Submodule.span ℝ (Set.range x) ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      rintro v ⟨i, rfl⟩
      exact hzero i
    have hgzero : g = 0 := LinearMap.ker_eq_top.mp (by
      apply top_unique
      simpa [hspan] using hker)
    apply hfne
    ext v
    have hv := LinearMap.congr_fun hgzero v
    change -f v = 0 at hv
    simpa using hv
  exact ⟨g, hg, hgp, by change -f z = 0; rw [hfz]; simp⟩

/-- The supporting functional can be enlarged to an actual codimension-one
facet, in the exact dimension convention of the pending problem statement. -/
theorem boundary_facet (x : ι → E)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    {z : E} (hz : Generated x z) (hzi : z ∉ interior {v | Generated x v}) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧ g z = 0 ∧
      Module.finrank ℝ (Submodule.span ℝ (faceSet x g)) + 1 =
        Module.finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  obtain ⟨f, hf, hfp, hfz⟩ := boundary_support x hspan hz hzi
  obtain ⟨g, hg, hgp, hsub, hdim⟩ := exists_facet_set x f hf hfp
  exact ⟨g, hg, hgp, (hsub ⟨hz, hfz⟩).2, hdim⟩

end MO162288Support

#print axioms MO162288Support.generated_interior_nonempty
#print axioms MO162288Support.boundary_support
#print axioms MO162288Support.boundary_facet
