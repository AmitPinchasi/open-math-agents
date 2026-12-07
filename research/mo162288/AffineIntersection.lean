import ConeIntersection
import Section
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Finite generators for affine sections of finite convex hulls

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
Homogenization turns an affine section into a linear section of a finite cone.
-/

open scoped BigOperators
open scoped Classical

namespace MO162288AffineIntersection

open MO162288Boundary MO162288Intersection MO162288Section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Lifted (E : Type*) := WithLp 2 (ℝ × E)

noncomputable def liftPoint (v : E) : Lifted E := WithLp.toLp 2 (1, v)

noncomputable def first : Lifted E →ₗ[ℝ] ℝ := WithLp.fstₗ 2 ℝ ℝ E
noncomputable def second : Lifted E →ₗ[ℝ] E := WithLp.sndₗ 2 ℝ ℝ E

@[simp] theorem first_liftPoint (v : E) : first (liftPoint v) = 1 := rfl
@[simp] theorem second_liftPoint (v : E) : second (liftPoint v) = v := rfl

theorem liftPoint_convex_combination (v w : E) (a b : ℝ) (hab : a + b = 1) :
    liftPoint (a • v + b • w) = a • liftPoint v + b • liftPoint w := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [liftPoint, hab]

theorem liftPoint_eq_of_first_one {v : Lifted E} (hv : first v = 1) :
    liftPoint (second v) = v := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact hv.symm
  · rfl

theorem generated_lift_iff (p : ι → E) (v : E) :
    Generated (fun i => liftPoint (p i)) (liftPoint v) ↔
      v ∈ convexHull ℝ (Set.range p) := by
  constructor
  · rintro ⟨c, hc, heq⟩
    have hs : ∑ i, c i = 1 := by
      have h := congrArg (fun z => first z) heq
      simpa only [first_liftPoint, map_sum, map_smul, smul_eq_mul, mul_one] using h.symm
    have hv : ∑ i, c i • p i = v := by
      have h := congrArg (fun z => second z) heq
      simpa only [second_liftPoint, map_sum, map_smul] using h.symm
    exact mem_convexHull_of_exists_fintype c p hc hs (fun i => Set.mem_range_self i) hv
  · apply convexHull_min
    · rintro v ⟨i, rfl⟩
      exact generated_self (fun j => liftPoint (p j)) i
    · intro v hv w hw a b ha hb hab
      change Generated (fun i => liftPoint (p i)) (liftPoint (a • v + b • w))
      rw [liftPoint_convex_combination v w a b hab]
      exact generated_add _ (generated_smul _ hv ha) (generated_smul _ hw hb)

theorem generated_lift_first_nonneg (p : ι → E) {v : Lifted E}
    (hv : Generated (fun i => liftPoint (p i)) v) : 0 ≤ first v := by
  obtain ⟨c, hc, rfl⟩ := hv
  simp only [map_sum, map_smul, first_liftPoint, smul_eq_mul, mul_one]
  exact Finset.sum_nonneg (fun i _ => hc i)

theorem generated_lift_first_zero (p : ι → E) {v : Lifted E}
    (hv : Generated (fun i => liftPoint (p i)) v) (hz : first v = 0) : v = 0 := by
  obtain ⟨c, hc, heq⟩ := hv
  have hs : ∑ i, c i = 0 := by
    rw [heq] at hz
    simpa only [map_sum, map_smul, first_liftPoint, smul_eq_mul, mul_one] using hz
  have hc0 : ∀ i, c i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hc j)).mp hs i (Finset.mem_univ i)
  simp [heq, hc0]

noncomputable def sectionNormal : Lifted E := liftPoint (0 : E)

@[simp] theorem inner_sectionNormal (v : Lifted E) :
    inner ℝ (sectionNormal : Lifted E) v = first v := by
  change inner ℝ (1 : ℝ) (WithLp.fst v) + inner ℝ (0 : E) (WithLp.snd v) = WithLp.fst v
  simp

/-- Removing zero generators does not alter a cone with a nonnegative
height function whose zero set in that cone consists only of the origin. -/
theorem generated_positive_restriction (y : ι → E) (u : E)
    (hn : ∀ i, 0 ≤ inner ℝ u (y i))
    (hz : ∀ i, inner ℝ u (y i) = 0 → y i = 0) (v : E) :
    Generated (fun i : {j // 0 < inner ℝ u (y j)} => y i.val) v ↔ Generated y v := by
  classical
  constructor
  · exact generated_trans _ _
      (fun i : {j // 0 < inner ℝ u (y j)} => generated_self y i.val)
  · intro hv
    apply generated_trans y _ _ hv
    intro i
    by_cases hi : 0 < inner ℝ u (y i)
    · exact generated_self (fun j : {k // 0 < inner ℝ u (y k)} => y j.val) ⟨i, hi⟩
    · have hy0 : y i = 0 := hz i (le_antisymm (not_lt.mp hi) (hn i))
      rw [hy0]
      exact generated_zero _

noncomputable def homogenizedSubspace (A : AffineSubspace ℝ E) (a : E) :
    Submodule ℝ (Lifted E) :=
  A.direction.comap (second - first.smulRight a)

theorem liftPoint_mem_homogenized (A : AffineSubspace ℝ E) {a : E} (ha : a ∈ A)
    (v : E) : liftPoint v ∈ homogenizedSubspace A a ↔ v ∈ A := by
  simp only [homogenizedSubspace, Submodule.mem_comap, LinearMap.sub_apply,
    LinearMap.smulRight_apply, first_liftPoint, second_liftPoint, one_smul]
  constructor
  · intro h
    have hm := AffineSubspace.vadd_mem_of_mem_direction h ha
    simpa using hm
  · intro h
    exact AffineSubspace.vsub_mem_direction h ha

/-- Every affine section of a finite convex hull is itself a finite convex hull. -/
theorem exists_finite_affine_intersection [FiniteDimensional ℝ E]
    (p : ι → E) (A : AffineSubspace ℝ E) :
    ∃ n : ℕ, ∃ q : Fin n → E,
      convexHull ℝ (Set.range q) = convexHull ℝ (Set.range p) ∩ (A : Set E) := by
  classical
  by_cases hA : (A : Set E).Nonempty
  · obtain ⟨a, ha⟩ := hA
    let X : ι → Lifted E := fun i => liftPoint (p i)
    let S := homogenizedSubspace A a
    obtain ⟨n, y, hy⟩ := exists_generators_subspace X S
    have hymem (i : Fin n) : Generated X (y i) ∧ y i ∈ S :=
      (hy (y i)).mp (generated_self y i)
    let u : Lifted E := sectionNormal
    have hn : ∀ i, 0 ≤ inner ℝ u (y i) := by
      intro i
      change 0 ≤ inner ℝ (sectionNormal : Lifted E) (y i)
      rw [inner_sectionNormal]
      exact generated_lift_first_nonneg p (hymem i).1
    have hz : ∀ i, inner ℝ u (y i) = 0 → y i = 0 := by
      intro i hi
      apply generated_lift_first_zero p (hymem i).1
      change inner ℝ (sectionNormal : Lifted E) (y i) = 0 at hi
      rw [inner_sectionNormal] at hi
      exact hi
    let J := {i : Fin n // 0 < inner ℝ u (y i)}
    let z : J → Lifted E := fun i => y i.val
    have hp : ∀ i, 0 < inner ℝ u (z i) := fun i => i.property
    let r : J → Lifted E := normalized z u
    let q : J → E := fun i => second (r i)
    have hcone : generated z = {v | Generated y v} := by
      ext v
      exact generated_positive_restriction y u hn hz v
    have hbase : convexHull ℝ (Set.range r) =
        {v : Lifted E | Generated y v ∧ first v = 1} := by
      rw [← section_eq_convexHull z u hp, hcone]
      ext v
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, u, inner_sectionNormal]
    have hproject : (second : Lifted E →ₗ[ℝ] E) '' convexHull ℝ (Set.range r) =
        convexHull ℝ (Set.range q) := by
      rw [LinearMap.image_convexHull, ← Set.range_comp]
      rfl
    have hresult : convexHull ℝ (Set.range q) =
        convexHull ℝ (Set.range p) ∩ (A : Set E) := by
      rw [← hproject, hbase]
      ext v
      constructor
      · rintro ⟨w, ⟨hw, hfirst⟩, rfl⟩
        obtain ⟨hwX, hwS⟩ := (hy w).mp hw
        have hwl : liftPoint (second w) = w := liftPoint_eq_of_first_one hfirst
        refine ⟨(generated_lift_iff p (second w)).mp ?_, ?_⟩
        · rw [hwl]
          exact hwX
        · apply (liftPoint_mem_homogenized A ha (second w)).mp
          rw [hwl]
          exact hwS
      · rintro ⟨hvp, hvA⟩
        refine ⟨liftPoint v, ⟨?_, first_liftPoint v⟩, second_liftPoint v⟩
        apply (hy (liftPoint v)).mpr
        exact ⟨(generated_lift_iff p v).mpr hvp,
          (liftPoint_mem_homogenized A ha v).mpr hvA⟩
    let e := (Fintype.equivFin J).symm
    refine ⟨Fintype.card J, fun i => q (e i), ?_⟩
    have hrange : Set.range (fun i => q (e i)) = Set.range q := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm i, by simp⟩
    rw [hrange]
    exact hresult
  · refine ⟨0, Fin.elim0, ?_⟩
    have he : (A : Set E) = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    simp [he]

end MO162288AffineIntersection

#print axioms MO162288AffineIntersection.exists_finite_affine_intersection
