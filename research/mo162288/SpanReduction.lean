import FacetCondition
import ExtremeGenerators

/-!
# Reduction to the intrinsic linear span of the cone

Generators, irredundance, inner products, and the exact facet dimension condition
are preserved on passing to the subspace spanned by the generators.
-/

open scoped BigOperators
open Module MO162288Boundary MO162288Facet MO162288Extreme MO162288Condition

namespace MO162288Span

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lifted (x : ι → E) (i : ι) : generatorSpan x := ⟨x i, generator_mem x i⟩

@[simp] theorem coe_lifted (x : ι → E) (i : ι) : (lifted x i : E) = x i := rfl

theorem lifted_spans (x : ι → E) :
    Submodule.span ℝ (Set.range (lifted x)) = ⊤ :=
  (Submodule.span_range_subtype_eq_top_iff (generatorSpan x) (generator_mem x)).mpr rfl

theorem generated_lifted_iff (x : ι → E) (v : generatorSpan x) :
    Generated (lifted x) v ↔ Generated x (v : E) := by
  constructor
  · rintro ⟨c, hc, hv⟩
    refine ⟨c, hc, ?_⟩
    simpa using congrArg (fun w : generatorSpan x => (w : E)) hv
  · rintro ⟨c, hc, hv⟩
    refine ⟨c, hc, Subtype.ext ?_⟩
    simpa using hv

theorem irredundant_lifted (x : ι → E) (hx : Irredundant x) :
    Irredundant (lifted x) := by
  intro i hi
  obtain ⟨c, hc, hci, heq⟩ := hi
  apply hx i
  refine ⟨c, hc, hci, ?_⟩
  simpa using congrArg (fun w : generatorSpan x => (w : E)) heq

@[simp] theorem inner_lifted (x : ι → E) (i j : ι) :
    inner ℝ (lifted x i) (lifted x j) = inner ℝ (x i) (x j) := rfl

theorem generated_finrank_lifted (x : ι → E) :
    finrank ℝ (Submodule.span ℝ {v | Generated (lifted x) v}) =
      finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  rw [generated_span_eq, generated_span_eq]
  change finrank ℝ (Submodule.span ℝ (Set.range (lifted x))) = finrank ℝ (generatorSpan x)
  rw [lifted_spans, finrank_top]

theorem intrinsic_finrank (x : ι → E) :
    finrank ℝ (generatorSpan x) = finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  rw [generated_span_eq]

theorem zeroSpan_map (x : ι → E)
    (f : generatorSpan x →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hrestrict : ∀ v : generatorSpan x, g (v : E) = f v) :
    (zeroSpan (lifted x) f).map (generatorSpan x).subtype = zeroSpan x g := by
  rw [zeroSpan, Submodule.map_span, zeroSpan]
  congr 1
  ext v
  constructor
  · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, (hrestrict (lifted x i)).trans hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨lifted x i, ⟨i, ?_, rfl⟩, rfl⟩
    exact (hrestrict (lifted x i)).symm.trans hi

theorem zeroSpan_finrank_lifted (x : ι → E)
    (f : generatorSpan x →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ)
    (hrestrict : ∀ v : generatorSpan x, g (v : E) = f v) :
    finrank ℝ (zeroSpan (lifted x) f) = finrank ℝ (zeroSpan x g) := by
  rw [← zeroSpan_map x f g hrestrict, Submodule.finrank_map_subtype_eq]

theorem extend_functional [FiniteDimensional ℝ E] (x : ι → E)
    (f : generatorSpan x →ₗ[ℝ] ℝ) :
    ∃ g : E →ₗ[ℝ] ℝ, ∀ v : generatorSpan x, g (v : E) = f v := by
  let h : generatorSpan x :=
    (InnerProductSpace.toDual ℝ (generatorSpan x)).symm f.toContinuousLinearMap
  refine ⟨innerₗ E (h : E), ?_⟩
  intro v
  change inner ℝ h v = f v
  exact InnerProductSpace.toDual_symm_apply

/-- The facet hypothesis transfers with its actual codimension-one condition. -/
theorem facetOrthogonal_lifted [FiniteDimensional ℝ E]
    (x : ι → E) (A : ι → Prop) (horth : FacetOrthogonal x A) :
    FacetOrthogonal (lifted x) A := by
  intro f hf hfp hdim i j hi hj hzi hzj
  obtain ⟨g, hg⟩ := extend_functional x f
  have hsupport : Supporting x g := by
    intro k
    rw [show g (x k) = f (lifted x k) from hg (lifted x k)]
    exact hf k
  have hproper : Proper x g := by
    obtain ⟨k, hk⟩ := hfp
    refine ⟨k, ?_⟩
    rw [show g (x k) = f (lifted x k) from hg (lifted x k)]
    exact hk
  have hdim' : finrank ℝ (Submodule.span ℝ (faceSet x g)) + 1 =
      finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
    rw [face_span_eq x g hsupport, ← zeroSpan_finrank_lifted x f g hg,
      ← face_span_eq (lifted x) f hf, ← generated_finrank_lifted x]
    exact hdim
  change inner ℝ (x i) (x j) = 0
  exact horth g hsupport hproper hdim' i j hi hj
    ((hg (lifted x i)).trans hzi) ((hg (lifted x j)).trans hzj)

end MO162288Span

#print axioms MO162288Span.lifted_spans
#print axioms MO162288Span.irredundant_lifted
#print axioms MO162288Span.generated_finrank_lifted
#print axioms MO162288Span.facetOrthogonal_lifted
