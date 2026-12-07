import FacetBridge

/-!
# Functional formulation of the facet orthogonality hypothesis

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open MO162288Boundary MO162288Facet
namespace MO162288Condition

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonality on each genuine supporting facet. Colors are complementary;
the source statement's disjoint exhaustive A/B sets give this predicate. -/
def FacetOrthogonal (x : ι → E) (A : ι → Prop) : Prop :=
  ∀ f : E →ₗ[ℝ] ℝ, Supporting x f → Proper x f →
    Module.finrank ℝ (Submodule.span ℝ (faceSet x f)) + 1 =
      Module.finrank ℝ (Submodule.span ℝ {v | Generated x v}) →
    ∀ i j, A i → ¬ A j → f (x i) = 0 → f (x j) = 0 →
      inner ℝ (x i) (x j) = 0

theorem orthogonalSupport_of_facet (x : ι → E) (A : ι → Prop)
    (horth : FacetOrthogonal x A) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) (hfp : Proper x f)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (faceSet x f)) + 1 =
      Module.finrank ℝ (Submodule.span ℝ {v | Generated x v})) :
    ∃ h : E, OrthogonalSupport x A h ∧ ∀ v, inner ℝ h v = f v := by
  let h : E := (InnerProductSpace.toDual ℝ E).symm f.toContinuousLinearMap
  have hh : ∀ v, inner ℝ h v = f v := by
    intro v
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨h, ⟨?_, ?_⟩, hh⟩
  · intro i
    rw [hh]
    exact hf i
  · intro i j hi hj hzi hzj
    rw [hh] at hzi hzj
    exact horth f hf hfp hdim i j hi hj hzi hzj

end MO162288Condition

#print axioms MO162288Condition.orthogonalSupport_of_facet
