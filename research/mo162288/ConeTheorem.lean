import FiniteSection
import SectionReflection
import IndexedRigidity
import SpanReduction
import SignFlipCore

/-!
# The acute cone facet-decomposition theorem

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
This assembles the elementary polygonal proof. The geometric background
extracted in HullSupport/EdgeOrder retains the Math Lab attribution and license.
-/

open scoped BigOperators
open MO162288Boundary MO162288Section MO162288Extreme MO162288Condition
open MO162288FiniteSection MO162288SectionReflection MO162288Indexed

namespace MO162288

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def sectionReflect (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (φ : MO162288Coordinates.Plane →ᵃⁱ[ℝ] E) (v : MO162288Coordinates.Plane) : E := by
  classical
  exact if h : Generated x (φ v) then reflect x A ⟨φ v, h⟩ else 0

theorem sectionReflect_at_point (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (φ : MO162288Coordinates.Plane →ᵃⁱ[ℝ] E) (v : MO162288Coordinates.Plane)
    (p : Point x) (hp : p.val = φ v) :
    sectionReflect x A φ v = reflect x A p := by
  classical
  have hg : Generated x (φ v) := hp ▸ p.property
  unfold sectionReflect
  rw [dif_pos hg]
  congr 1
  exact Subtype.ext hp.symm

theorem cross_orthogonal_full_span (x : ι → E) (A : ι → Prop)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤)
    (hdim : 3 ≤ Module.finrank ℝ E) (hx : Irredundant x)
    (hgram : ∀ i j, 0 ≤ inner ℝ (x i) (x j))
    (horth : FacetOrthogonal x A) :
    ∀ i j, A i → ¬ A j → inner ℝ (x i) (x j) = 0 := by
  classical
  have hxn : ∀ i, x i ≠ 0 := by
    intro i hi
    exact hx i ⟨fun _ => 0, fun _ => le_rfl, rfl, by simp [hi]⟩
  let u : E := ∑ i, x i
  have hp : ∀ i, 0 < inner ℝ u (x i) :=
    fun i => MO162288Research.sum_inner_pos x hgram i (hxn i)
  intro i j hi hj
  have hij : i ≠ j := by intro heq; exact hj (heq ▸ hi)
  obtain ⟨φ, n, Q, hn, hQi, hHull, hheight, hzero, hs, horder, a, b, ha, hb⟩ :=
    exists_finite_section x u hp hspan hdim hx i j hij
  obtain ⟨p, hpval, hpbound, hexp, hside⟩ :=
    section_reflection_metric x A hspan hgram horth φ Q hn hQi hHull hs
  let f := sectionReflect x A φ
  have hf : ∀ k : Fin n, f (Q k) = reflect x A (p k) :=
    fun k => sectionReflect_at_point x A φ (Q k) (p k) (hpval k)
  have hmetric := indexed_planar_rigidity Q hn hQi horder f
    (fun k => by
      rw [hf, hf, norm_sub_rev, norm_sub_rev (Q (finRotate n k)) (Q k)]
      exact hside k)
    (fun k l => by rw [hf, hf]; exact hexp l k)
  have hdist : ‖reflect x A (p b) - reflect x A (p a)‖ =
      ‖normalized x u j - normalized x u i‖ := by
    rw [← hf, ← hf, hmetric]
    have he := φ.dist_map (Q b) (Q a)
    simpa only [dist_eq_norm, ha, hb] using he.symm
  have hpa : (p a).val = (inner ℝ u (x i))⁻¹ • x i := by
    rw [hpval, ha]
    rfl
  have hpb : (p b).val = (inner ℝ u (x j))⁻¹ • x j := by
    rw [hpval, hb]
    rfl
  have hra := reflect_generator_multiple x A i (inner ℝ u (x i))⁻¹
    (inv_nonneg.mpr (hp i).le) (p a) (hpbound a) hpa
  have hrb := reflect_generator_multiple x A j (inner ℝ u (x j))⁻¹
    (inv_nonneg.mpr (hp j).le) (p b) (hpbound b) hpb
  have hflipA : reflect x A (p a) = normalized x u i := by simpa [hi, normalized] using hra
  have hflipB : reflect x A (p b) = -(normalized x u j) := by simpa [hj, normalized] using hrb
  rw [hflipA, hflipB] at hdist
  have hsq := congrArg (fun t : ℝ => t ^ 2) hdist
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  simp only [norm_neg, inner_neg_left] at hsq
  have hni : inner ℝ (normalized x u i) (normalized x u j) = 0 := by
    rw [real_inner_comm]
    linarith
  exact original_orthogonal_of_normalized x u hp i j hni

/-- The theorem in its intrinsic dimension: the ambient space can be larger
than the span of the cone. -/
theorem cross_orthogonal (x : ι → E) (A : ι → Prop)
    (hdim : 3 ≤ Module.finrank ℝ (Submodule.span ℝ {v | Generated x v}))
    (hx : Irredundant x) (hgram : ∀ i j, 0 ≤ inner ℝ (x i) (x j))
    (horth : FacetOrthogonal x A) :
    ∀ i j, A i → ¬ A j → inner ℝ (x i) (x j) = 0 := by
  have hd : 3 ≤ Module.finrank ℝ (MO162288Facet.generatorSpan x) := by
    rw [MO162288Span.intrinsic_finrank]
    exact hdim
  exact cross_orthogonal_full_span (MO162288Span.lifted x) A
    (MO162288Span.lifted_spans x) hd (MO162288Span.irredundant_lifted x hx)
    hgram (MO162288Span.facetOrthogonal_lifted x A horth)

end MO162288

#print axioms MO162288.cross_orthogonal_full_span
#print axioms MO162288.cross_orthogonal
