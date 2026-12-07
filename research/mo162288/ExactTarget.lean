import ConeTheorem

/-!
# Exact pending MO162288 statement, proved without assuming its conclusion

The three definitions and the theorem type below are copied exactly from
pending statement PR160628, commit80dc6f3421ffb375bae57b4c4eca2214d4d0e45a.
The pending admitted theorem itself is not imported.
-/

namespace OMA.S_mo_162288

def ConeGen {d k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • x i}

def AreExtremeRays {d k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin k, ¬ ∃ c : Fin k → ℝ,
    (∀ j, 0 ≤ c j) ∧ c i = 0 ∧ x i = ∑ j, c j • x j

def IsFacet {d k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ h : EuclideanSpace ℝ (Fin d),
    (∀ v ∈ ConeGen x, 0 ≤ @inner ℝ _ _ h v) ∧
    F = {v ∈ ConeGen x | @inner ℝ _ _ h v = 0} ∧
    Module.finrank ℝ (Submodule.span ℝ F) + 1 =
      Module.finrank ℝ (Submodule.span ℝ (ConeGen x))

end OMA.S_mo_162288

open OMA.S_mo_162288
open MO162288Boundary MO162288Facet MO162288Condition

theorem OMA.solution :
    ∀ (d k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin d))
      (A B : Set (Fin k)),
      3 ≤ Module.finrank ℝ (Submodule.span ℝ (ConeGen x)) →
      AreExtremeRays x →
      (∀ i j : Fin k, 0 ≤ @inner ℝ _ _ (x i) (x j)) →
      A ∪ B = Set.univ →
      Disjoint A B →
      (∀ F : Set (EuclideanSpace ℝ (Fin d)), IsFacet x F →
        ∀ i ∈ A, ∀ j ∈ B, x i ∈ F → x j ∈ F → @inner ℝ _ _ (x i) (x j) = 0) →
      ∀ i ∈ A, ∀ j ∈ B, @inner ℝ _ _ (x i) (x j) = 0 := by
  intro d k x A B hdim hx hgram hcover hdisjoint hfacet
  have horth : FacetOrthogonal x (fun i => i ∈ A) := by
    intro f hf hfp hfdim i j hi hj hfi hfj
    let h : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f.toContinuousLinearMap
    have heq : ∀ v, inner ℝ h v = f v := by
      intro v
      exact InnerProductSpace.toDual_symm_apply
    let F := faceSet x f
    have hF : IsFacet x F := by
      refine ⟨h, ?_, ?_, hfdim⟩
      · intro v hv
        rw [heq]
        exact functional_nonneg_on_generated x f hf hv
      · ext v
        change (Generated x v ∧ f v = 0) ↔
          (Generated x v ∧ inner ℝ h v = 0)
        rw [heq]
    have hjB : j ∈ B := by
      have hjU : j ∈ A ∪ B := hcover.symm ▸ Set.mem_univ j
      exact hjU.resolve_left hj
    exact hfacet F hF i hi j hjB
      ⟨generated_generator x i, hfi⟩ ⟨generated_generator x j, hfj⟩
  have hresult := MO162288.cross_orthogonal x (fun i => i ∈ A) hdim hx hgram horth
  intro i hi j hj
  exact hresult i j hi (fun hjA => Set.disjoint_left.mp hdisjoint hjA hj)

#print axioms OMA.solution
