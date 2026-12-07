import SectionFacets
import FacetCondition

/-!
# Reflection of the complete boundary of a planar cone section

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open Set
open MO162288Boundary MO162288Facet MO162288Condition MO162288SectionFacets

namespace MO162288SectionReflection

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem section_reflection_metric (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hgram : ∀ i j, 0 ≤ inner ℝ (x i) (x j))
    (horth : FacetOrthogonal x A)
    (φ : Plane →ᵃⁱ[ℝ] E) {n : ℕ} (Q : Polygon Plane n)
    (hn : 3 ≤ n) (hQi : Function.Injective Q.vertices)
    (hHull : φ ⁻¹' {v | Generated x v} = convexHull ℝ (Set.range Q.vertices))
    (hs : ∀ i r : Fin n, 0 ≤ MO162288Hull.PlanarArea.det2
      (MO162288Hull.edgeVec Q i) (Q r - Q i)) :
    ∃ p : Fin n → Point x,
      (∀ i, (p i).val = φ (Q i)) ∧
      (∀ i, Boundary x A (p i)) ∧
      (∀ i j, ‖Q i - Q j‖ ≤ ‖reflect x A (p i) - reflect x A (p j)‖) ∧
      (∀ i, ‖reflect x A (p i) - reflect x A (p (finRotate n i))‖ =
        ‖Q i - Q (finRotate n i)‖) := by
  have hgen : ∀ i, Generated x (φ (Q i)) := by
    intro i
    change Q i ∈ φ ⁻¹' {v | Generated x v}
    rw [hHull]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  let p : Fin n → Point x := fun i => ⟨φ (Q i), hgen i⟩
  have hsupport : ∀ i, ∃ h : E, OrthogonalSupport x A h ∧
      inner ℝ h (p i).val = 0 ∧ inner ℝ h (p (finRotate n i)).val = 0 := by
    intro i
    obtain ⟨f, hf, hfp, hfi, hfj, hdim⟩ := section_edge_facet x hspan φ Q hn hQi hHull hs i
    obtain ⟨h, hh, heq⟩ := orthogonalSupport_of_facet x A horth f hf hfp hdim
    exact ⟨h, hh, by rw [heq]; exact hfi, by rw [heq]; exact hfj⟩
  have hb : ∀ i, Boundary x A (p i) := by
    intro i
    obtain ⟨h, hh, hi, _⟩ := hsupport i
    exact ⟨h, hh, hi⟩
  have hdist : ∀ i j, ‖(p i).val - (p j).val‖ = ‖Q i - Q j‖ := by
    intro i j
    simpa only [dist_eq_norm] using φ.dist_map (Q i) (Q j)
  refine ⟨p, fun _ => rfl, hb, ?_, ?_⟩
  · intro i j
    rw [← hdist]
    exact reflect_distance_nondecreasing x A hgram (p i) (p j) (hb i) (hb j)
  · intro i
    obtain ⟨h, hh, hi, hj⟩ := hsupport i
    rw [reflect_distance_eq_on_support x A (p i) (p (finRotate n i)) h hh hi hj]
    exact hdist i (finRotate n i)

end MO162288SectionReflection

#print axioms MO162288SectionReflection.section_reflection_metric
