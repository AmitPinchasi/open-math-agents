import BoundaryReflection
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Preorder.Finite

/-!
# Extending a proper exposed face to a facet of a finite cone

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
The construction maximizes the finite set of zero generators and perturbs a
supporting functional when its zero generators do not span its relative kernel.
No external polyhedral library is imported.
-/

open scoped BigOperators
open Module

namespace MO162288Facet

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def generatorSpan (x : ι → E) : Submodule ℝ E := Submodule.span ℝ (Set.range x)

def zeroSpan (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Submodule ℝ E :=
  Submodule.span ℝ (x '' {i | f (x i) = 0})

noncomputable def zeroIndices (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Finset ι :=
  Finset.univ.filter (fun i => f (x i) = 0)

def Supporting (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Prop := ∀ i, 0 ≤ f (x i)

def Proper (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Prop := ∃ i, 0 < f (x i)

theorem generator_mem (x : ι → E) (i : ι) : x i ∈ generatorSpan x :=
  Submodule.subset_span ⟨i, rfl⟩

theorem zeroSpan_le (x : ι → E) (f : E →ₗ[ℝ] ℝ) :
    zeroSpan x f ≤ LinearMap.ker f ⊓ generatorSpan x := by
  apply Submodule.span_le.mpr
  rintro v ⟨i, hi, rfl⟩
  exact ⟨hi, generator_mem x i⟩

theorem exists_generator_ne_zero (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    {v : E} (hv : v ∈ generatorSpan x) (hn : f v ≠ 0) : ∃ i, f (x i) ≠ 0 := by
  by_contra! h
  have hs : generatorSpan x ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  exact hn (hs hv)

/-- Move in a zero-preserving direction until a new coordinate first reaches zero. -/
theorem finite_perturbation (f g : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hzero : ∀ i, f i = 0 → g i = 0)
    (hneg : ∃ i, g i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ f i + t * g i) ∧
      (∀ i, f i = 0 → f i + t * g i = 0) ∧
      ∃ j, 0 < f j ∧ f j + t * g j = 0 := by
  classical
  let S : Finset ι := Finset.univ.filter (fun i => g i < 0)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hneg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun i => f i / (-g i)) hS
  have hjg : g j < 0 := (Finset.mem_filter.mp hj).2
  have hjf : 0 < f j := by
    have hn : f j ≠ 0 := fun h => (ne_of_lt hjg) (hzero j h)
    exact lt_of_le_of_ne (hf j) (Ne.symm hn)
  let t := f j / (-g j)
  have ht : 0 < t := div_pos hjf (neg_pos.mpr hjg)
  refine ⟨t, ht, ?_, ?_, j, hjf, ?_⟩
  · intro i
    by_cases hi : g i < 0
    · have hle : t ≤ f i / (-g i) :=
        hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have hm := (le_div_iff₀ (neg_pos.mpr hi)).mp hle
      nlinarith
    · exact add_nonneg (hf i) (mul_nonneg ht.le (le_of_not_gt hi))
  · intro i hi
    simp [hi, hzero i hi]
  · have hmul : t * (-g j) = f j := div_mul_cancel₀ _ (neg_ne_zero.mpr (ne_of_lt hjg))
    nlinarith

theorem exists_maximal_zero_support (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) (hproper : Proper x f) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧
      zeroIndices x f ⊆ zeroIndices x g ∧
      ∀ h : E →ₗ[ℝ] ℝ, Supporting x h → Proper x h →
        zeroIndices x g ⊆ zeroIndices x h → zeroIndices x h ⊆ zeroIndices x g := by
  classical
  let T : Set (E →ₗ[ℝ] ℝ) :=
    {g | Supporting x g ∧ Proper x g ∧ zeroIndices x f ⊆ zeroIndices x g}
  have hT : T.Nonempty := ⟨f, hf, hproper, fun _ hi => hi⟩
  obtain ⟨g, hg, hmax⟩ := Set.Finite.exists_maximalFor'
    (zeroIndices x) T (Set.toFinite _) hT
  refine ⟨g, hg.1, hg.2.1, hg.2.2, ?_⟩
  intro h hhs hhp hsub
  exact hmax ⟨hhs, hhp, hg.2.2.trans hsub⟩ hsub

/-- A supporting functional with a maximal proper zero set has all of its
relative kernel spanned by the zero generators. -/
theorem maximal_zero_span_eq (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f)
    (hmax : ∀ h : E →ₗ[ℝ] ℝ, Supporting x h → Proper x h →
      zeroIndices x f ⊆ zeroIndices x h → zeroIndices x h ⊆ zeroIndices x f) :
    zeroSpan x f = LinearMap.ker f ⊓ generatorSpan x := by
  classical
  apply le_antisymm (zeroSpan_le x f)
  intro v hv
  by_contra hvz
  obtain ⟨g, hgv, hker⟩ := Submodule.exists_le_ker_of_notMem hvz
  obtain ⟨i, hi⟩ := exists_generator_ne_zero x g hv.2 hgv
  have hdir : ∃ g' : E →ₗ[ℝ] ℝ, g' v ≠ 0 ∧
      zeroSpan x f ≤ LinearMap.ker g' ∧ ∃ i, g' (x i) < 0 := by
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · exact ⟨g, hgv, hker, i, hneg⟩
    · refine ⟨-g, ?_, ?_, i, ?_⟩
      · simpa using hgv
      · intro z hz
        simpa using hker hz
      · simpa using neg_neg_of_pos hpos
  obtain ⟨g', hgv', hker', hnegative⟩ := hdir
  have hz : ∀ i, f (x i) = 0 → g' (x i) = 0 := by
    intro i hi
    exact hker' (Submodule.subset_span ⟨i, hi, rfl⟩)
  obtain ⟨t, ht, hnonneg, hzero, j, hjpos, hjzero⟩ :=
    finite_perturbation (fun i => f (x i)) (fun i => g' (x i)) hf hz hnegative
  let h : E →ₗ[ℝ] ℝ := f + t • g'
  have hh : Supporting x h := by
    intro i
    simpa [h] using hnonneg i
  have hhv : h v ≠ 0 := by
    have hfv : f v = 0 := hv.1
    simpa [h, hfv] using mul_ne_zero (ne_of_gt ht) hgv'
  obtain ⟨k, hk⟩ := exists_generator_ne_zero x h hv.2 hhv
  have hhp : Proper x h := ⟨k, lt_of_le_of_ne (hh k) (Ne.symm hk)⟩
  have hincl : zeroIndices x f ⊆ zeroIndices x h := by
    intro i hi
    simp only [zeroIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa [h] using hzero i hi
  have hjh : j ∈ zeroIndices x h := by
    simp only [zeroIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [h] using hjzero
  have hjf := hmax h hh hhp hincl hjh
  simp only [zeroIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hjf
  exact (ne_of_gt hjpos) hjf

theorem relative_kernel_finrank [FiniteDimensional ℝ E]
    (x : ι → E) (f : E →ₗ[ℝ] ℝ) (hp : Proper x f) :
    finrank ℝ (LinearMap.ker f ⊓ generatorSpan x : Submodule ℝ E) + 1 =
      finrank ℝ (generatorSpan x) := by
  let S := generatorSpan x
  let r : S →ₗ[ℝ] ℝ := f.comp S.subtype
  have hr : r ≠ 0 := by
    obtain ⟨i, hi⟩ := hp
    intro hz
    have hv := congrArg (fun g : S →ₗ[ℝ] ℝ => g ⟨x i, generator_mem x i⟩) hz
    have : f (x i) = 0 := by simpa [r] using hv
    exact (ne_of_gt hi) this
  have heq : (LinearMap.ker r).map S.subtype = LinearMap.ker f ⊓ S := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.property⟩
    · intro hv
      exact ⟨⟨v, hv.2⟩, hv.1, rfl⟩
  rw [← heq, Submodule.finrank_map_subtype_eq]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hr

/-- Every proper exposed generator face is contained in a proper exposed
generator face whose span has codimension one in the cone's span. -/
theorem exists_facet_functional [FiniteDimensional ℝ E]
    (x : ι → E) (f : E →ₗ[ℝ] ℝ) (hf : Supporting x f) (hp : Proper x f) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧
      (∀ i, f (x i) = 0 → g (x i) = 0) ∧
      finrank ℝ (zeroSpan x g) + 1 = finrank ℝ (generatorSpan x) := by
  classical
  obtain ⟨g, hg, hgp, hsub, hmax⟩ := exists_maximal_zero_support x f hf hp
  refine ⟨g, hg, hgp, ?_, ?_⟩
  · intro i hi
    have hm : i ∈ zeroIndices x f := by simp [zeroIndices, hi]
    simpa [zeroIndices] using hsub hm
  · rw [maximal_zero_span_eq x g hg hmax]
    exact relative_kernel_finrank x g hgp

open MO162288Boundary

def faceSet (x : ι → E) (f : E →ₗ[ℝ] ℝ) : Set E :=
  {v | Generated x v ∧ f v = 0}

theorem generated_generator (x : ι → E) (i : ι) : Generated x (x i) := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split_ifs <;> norm_num
  · simp

theorem generated_span_eq (x : ι → E) :
    Submodule.span ℝ {v | Generated x v} = generatorSpan x := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (generator_mem x i))
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact Submodule.subset_span (generated_generator x i)

theorem functional_nonneg_on_generated (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) {v : E} (hv : Generated x v) : 0 ≤ f v := by
  obtain ⟨c, hc, rfl⟩ := hv
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hf i)

theorem proper_of_exists_generated_nonzero (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) (hp : ∃ v, Generated x v ∧ f v ≠ 0) : Proper x f := by
  obtain ⟨v, hv, hfv⟩ := hp
  have hvspan : v ∈ generatorSpan x := by
    rw [← generated_span_eq]
    exact Submodule.subset_span hv
  obtain ⟨i, hi⟩ := exists_generator_ne_zero x f hvspan hfv
  exact ⟨i, lt_of_le_of_ne (hf i) (Ne.symm hi)⟩

theorem face_span_eq (x : ι → E) (f : E →ₗ[ℝ] ℝ) (hf : Supporting x f) :
    Submodule.span ℝ (faceSet x f) = zeroSpan x f := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨⟨c, hc, heq⟩, hv0⟩
    rw [heq] at hv0 ⊢
    simp only [map_sum, map_smul, smul_eq_mul] at hv0
    have hz : ∀ i, c i * f (x i) = 0 :=
      fun i => (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hc j) (hf j))).mp hv0 i (Finset.mem_univ i)
    apply Submodule.sum_mem
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    · have hfi : f (x i) = 0 := (mul_eq_zero.mp (hz i)).resolve_left hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hfi, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨i, hi, rfl⟩
    exact Submodule.subset_span ⟨generated_generator x i, hi⟩

theorem face_subset_of_zero_generators (x : ι → E) (f g : E →ₗ[ℝ] ℝ)
    (hf : Supporting x f) (hz : ∀ i, f (x i) = 0 → g (x i) = 0) :
    faceSet x f ⊆ faceSet x g := by
  intro v hv
  refine ⟨hv.1, ?_⟩
  have hspan : zeroSpan x f ≤ LinearMap.ker g := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, hi, rfl⟩
    exact hz i hi
  apply hspan
  rw [← face_span_eq x f hf]
  exact Submodule.subset_span hv

/-- Exact set-and-finrank form of the facet extension, with supporting
functionals. -/
theorem exists_facet_set [FiniteDimensional ℝ E]
    (x : ι → E) (f : E →ₗ[ℝ] ℝ) (hf : Supporting x f) (hp : Proper x f) :
    ∃ g : E →ₗ[ℝ] ℝ, Supporting x g ∧ Proper x g ∧
      faceSet x f ⊆ faceSet x g ∧
      finrank ℝ (Submodule.span ℝ (faceSet x g)) + 1 =
        finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  obtain ⟨g, hg, hgp, hz, hdim⟩ := exists_facet_functional x f hf hp
  refine ⟨g, hg, hgp, face_subset_of_zero_generators x f g hf hz, ?_⟩
  rw [face_span_eq x g hg, generated_span_eq]
  exact hdim

/-- Inner-product normal form matching the exposed-facet definition in
pending statement PR160628. -/
theorem exists_facet_normal [FiniteDimensional ℝ E]
    (x : ι → E) (h : E)
    (hn : ∀ i, 0 ≤ inner ℝ h (x i)) (hp : ∃ i, 0 < inner ℝ h (x i)) :
    ∃ k : E, (∀ v, Generated x v → 0 ≤ inner ℝ k v) ∧
      (∀ v, Generated x v → inner ℝ h v = 0 → inner ℝ k v = 0) ∧
      finrank ℝ (Submodule.span ℝ {v | Generated x v ∧ inner ℝ k v = 0}) + 1 =
        finrank ℝ (Submodule.span ℝ {v | Generated x v}) := by
  let f : E →ₗ[ℝ] ℝ := innerₗ E h
  have hf : Supporting x f := hn
  have hfp : Proper x f := hp
  obtain ⟨g, hg, hgp, hsub, hdim⟩ := exists_facet_set x f hf hfp
  let k : E := (InnerProductSpace.toDual ℝ E).symm g.toContinuousLinearMap
  have hk : ∀ v, inner ℝ k v = g v := by
    intro v
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨k, ?_, ?_, ?_⟩
  · intro v hv
    rw [hk]
    exact functional_nonneg_on_generated x g hg hv
  · intro v hv hvh
    rw [hk]
    exact (hsub ⟨hv, hvh⟩).2
  · have heq : {v | Generated x v ∧ inner ℝ k v = 0} = faceSet x g := by
      ext v
      simp only [Set.mem_setOf_eq, faceSet, hk]
    rw [heq]
    exact hdim

end MO162288Facet

#print axioms MO162288Facet.finite_perturbation
#print axioms MO162288Facet.exists_facet_functional
#print axioms MO162288Facet.exists_facet_normal
