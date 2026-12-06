import BoundaryReflection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite generators for a cone cut by one linear hyperplane

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
Zero-level generators are retained, and each positive/negative pair supplies
its nonnegative cancellation vector. This is a component of the planar-section
construction, not a complete `OMA.solution`.
-/

open scoped BigOperators

namespace MO162288Intersection

open MO162288Boundary

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem generated_zero (x : ι → E) : Generated x 0 := by
  exact ⟨0, fun _ => le_rfl, by simp⟩

theorem generated_self (x : ι → E) (i : ι) : Generated x (x i) :=
  (generatorPoint x i).property

theorem generated_smul (x : ι → E) {v : E} (hv : Generated x v)
    {t : ℝ} (ht : 0 ≤ t) : Generated x (t • v) := by
  obtain ⟨c, hc, rfl⟩ := hv
  refine ⟨fun i => t * c i, fun i => mul_nonneg ht (hc i), ?_⟩
  simp [Finset.smul_sum, smul_smul]

theorem generated_add (x : ι → E) {v w : E}
    (hv : Generated x v) (hw : Generated x w) : Generated x (v + w) := by
  obtain ⟨c, hc, rfl⟩ := hv
  obtain ⟨d, hd, rfl⟩ := hw
  refine ⟨fun i => c i + d i, fun i => add_nonneg (hc i) (hd i), ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

theorem generated_sum (x : ι → E) (v : κ → E)
    (hv : ∀ j, Generated x (v j)) : Generated x (∑ j, v j) := by
  classical
  choose c hc he using hv
  refine ⟨fun i => ∑ j, c j i,
    fun i => Finset.sum_nonneg (fun j _ => hc j i), ?_⟩
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => he j)

theorem generated_trans (x : ι → E) (y : κ → E)
    (hy : ∀ i, Generated y (x i)) {v : E} (hv : Generated x v) : Generated y v := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact generated_sum y _ (fun i => generated_smul y (hy i) (hc i))

noncomputable def cutGenerator (x : ι → E) (f : E →ₗ[ℝ] ℝ) : ι ⊕ (ι × ι) → E := by
  classical
  exact fun a => match a with
    | .inl i => if f (x i) = 0 then x i else 0
    | .inr (i,j) => if 0 < f (x i) ∧ f (x j) < 0 then
        (-f (x j)) • x i + f (x i) • x j else 0

theorem cut_generator_mem (x : ι → E) (f : E →ₗ[ℝ] ℝ) (a : ι ⊕ (ι × ι)) :
    Generated x (cutGenerator x f a) := by
  classical
  rcases a with i | ⟨i,j⟩
  · by_cases hi : f (x i) = 0
    · simpa [cutGenerator, hi] using generated_self x i
    · simpa [cutGenerator, hi] using generated_zero x
  · by_cases hij : 0 < f (x i) ∧ f (x j) < 0
    · simpa [cutGenerator, hij] using generated_add x
        (generated_smul x (generated_self x i) (neg_nonneg.mpr hij.2.le))
        (generated_smul x (generated_self x j) hij.1.le)
    · simpa [cutGenerator, hij] using generated_zero x

theorem cut_generator_kernel (x : ι → E) (f : E →ₗ[ℝ] ℝ) (a : ι ⊕ (ι × ι)) :
    f (cutGenerator x f a) = 0 := by
  classical
  rcases a with i | ⟨i,j⟩
  · by_cases hi : f (x i) = 0 <;> simp [cutGenerator, hi]
  · by_cases hij : 0 < f (x i) ∧ f (x j) < 0
    · simp [cutGenerator, hij, map_add, map_smul, smul_eq_mul]
      ring
    · simp [cutGenerator, hij]

/-- The algebraic transport identity for all positive/negative cancellation pairs. -/
theorem pair_sum_identity (x : ι → E) (r p n : ι → ℝ) :
    (∑ i, ∑ j, (p i * n j) • ((-r j) • x i + r i • x j)) =
      (∑ j, n j * (-r j)) • (∑ i, p i • x i) +
      (∑ i, p i * r i) • (∑ j, n j • x j) := by
  classical
  simp_rw [smul_add, smul_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem generated_cut_of_kernel (x : ι → E) (f : E →ₗ[ℝ] ℝ)
    {v : E} (hv : Generated x v) (hfv : f v = 0) :
    Generated (cutGenerator x f) v := by
  classical
  obtain ⟨c, hc, heq⟩ := hv
  let r : ι → ℝ := fun i => f (x i)
  let p : ι → ℝ := fun i => if 0 < r i then c i else 0
  let n : ι → ℝ := fun i => if r i < 0 then c i else 0
  let z : ι → ℝ := fun i => if r i = 0 then c i else 0
  let T : ℝ := ∑ i, p i * r i
  let U : ℝ := ∑ i, n i * (-r i)
  have hp : ∀ i, 0 ≤ p i := by intro i; dsimp [p]; split_ifs <;> simp_all
  have hn : ∀ i, 0 ≤ n i := by intro i; dsimp [n]; split_ifs <;> simp_all
  have hz : ∀ i, 0 ≤ z i := by intro i; dsimp [z]; split_ifs <;> simp_all
  have hpr : ∀ i, 0 ≤ p i * r i := by
    intro i
    by_cases hi : 0 < r i
    · exact mul_nonneg (hp i) hi.le
    · simp [p, hi]
  have hnr : ∀ i, 0 ≤ n i * (-r i) := by
    intro i
    by_cases hi : r i < 0
    · exact mul_nonneg (hn i) (neg_nonneg.mpr hi.le)
    · simp [n, hi]
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => hpr i)
  have hc_split : ∀ i, c i = p i + n i + z i := by
    intro i
    rcases lt_trichotomy (r i) 0 with hi | hi | hi
    · simp [p, n, z, hi, not_lt.mpr hi.le, ne_of_lt hi]
    · simp [p, n, z, hi]
    · simp [p, n, z, hi, not_lt.mpr hi.le, ne_of_gt hi]
  have scalar_split : ∀ i, c i * r i = p i * r i - n i * (-r i) := by
    intro i
    rcases lt_trichotomy (r i) 0 with hi | hi | hi
    · simp [p, n, hi, not_lt.mpr hi.le]
    · simp [p, n, hi]
    · simp [p, n, hi, not_lt.mpr hi.le]
  have hbalance : T = U := by
    have hs : (∑ i, c i * r i) = 0 := by
      simpa [heq, r, map_sum, map_smul, smul_eq_mul] using hfv
    have hs' : (∑ i, c i * r i) = T - U := by
      simp_rw [scalar_split]
      exact Finset.sum_sub_distrib (f := fun i => p i * r i)
        (g := fun i => n i * (-r i))
    linarith
  have hvsplit : v = (∑ i, z i • x i) + ((∑ i, p i • x i) + ∑ i, n i • x i) := by
    rw [heq]
    conv_lhs => arg 2; ext i; rw [hc_split i]
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  have hzmem : Generated (cutGenerator x f) (∑ i, z i • x i) := by
    apply generated_sum
    intro i
    by_cases hi : r i = 0
    · have hgen := generated_self (cutGenerator x f) (.inl i)
      have hgen' : Generated (cutGenerator x f) (x i) := by
        simpa [cutGenerator, r, hi] using hgen
      exact generated_smul _ hgen' (hz i)
    · simpa [z, hi] using generated_zero (cutGenerator x f)
  let Q : E := ∑ i, ∑ j, (p i * n j) • ((-r j) • x i + r i • x j)
  have hQmem : Generated (cutGenerator x f) Q := by
    apply generated_sum
    intro i
    apply generated_sum
    intro j
    by_cases hi : 0 < r i
    · by_cases hj : r j < 0
      · have hgen := generated_self (cutGenerator x f) (.inr (i,j))
        have hgen' : Generated (cutGenerator x f) ((-r j) • x i + r i • x j) := by
          simpa [cutGenerator, r, hi, hj] using hgen
        exact generated_smul _ hgen' (mul_nonneg (hp i) (hn j))
      · simpa [n, hj] using generated_zero (cutGenerator x f)
    · simpa [p, hi] using generated_zero (cutGenerator x f)
  have hQ : Q = T • ((∑ i, p i • x i) + ∑ i, n i • x i) := by
    change (∑ i, ∑ j, (p i * n j) • ((-r j) • x i + r i • x j)) = _
    rw [pair_sum_identity]
    change U • (∑ i, p i • x i) + T • (∑ i, n i • x i) = _
    rw [← hbalance, smul_add]
  by_cases hT0 : T = 0
  · have hp0 : ∀ i, p i = 0 := by
      intro i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpr j)).mp
        hT0 i (Finset.mem_univ i)
      by_cases hi : 0 < r i
      · exact (mul_eq_zero.mp hterm).resolve_right (ne_of_gt hi)
      · simp [p, hi]
    have hn0 : ∀ i, n i = 0 := by
      intro i
      have hU0 : U = 0 := hbalance.symm.trans hT0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnr j)).mp
        hU0 i (Finset.mem_univ i)
      by_cases hi : r i < 0
      · exact (mul_eq_zero.mp hterm).resolve_right (neg_ne_zero.mpr (ne_of_lt hi))
      · simp [n, hi]
    have : v = ∑ i, z i • x i := by simpa [hp0, hn0] using hvsplit
    rw [this]
    exact hzmem
  · have hinv : 0 ≤ T⁻¹ := inv_nonneg.mpr hT
    have hrecover : T⁻¹ • Q = (∑ i, p i • x i) + ∑ i, n i • x i := by
      rw [hQ]
      exact inv_smul_smul₀ hT0 _
    rw [hvsplit, ← hrecover]
    exact generated_add _ hzmem (generated_smul _ hQmem hinv)

theorem generated_cut_iff (x : ι → E) (f : E →ₗ[ℝ] ℝ) (v : E) :
    Generated (cutGenerator x f) v ↔ Generated x v ∧ f v = 0 := by
  constructor
  · intro hv
    refine ⟨generated_trans _ _ (cut_generator_mem x f) hv, ?_⟩
    obtain ⟨c, hc, rfl⟩ := hv
    simp [map_sum, map_smul, cut_generator_kernel]
  · rintro ⟨hv, hz⟩
    exact generated_cut_of_kernel x f hv hz

theorem generated_reindex (x : ι → E) (e : κ ≃ ι) (v : E) :
    Generated (fun j => x (e j)) v ↔ Generated x v := by
  constructor
  · exact generated_trans _ _ (fun j => generated_self x (e j))
  · intro hv
    apply generated_trans x (fun j => x (e j)) (v := v) _ hv
    intro i
    simpa using generated_self (fun j => x (e j)) (e.symm i)

/-- Any finite system of homogeneous linear equations preserves finite generation. -/
theorem exists_generators_finite_equations (x : ι → E)
    (s : Finset (E →ₗ[ℝ] ℝ)) :
    ∃ n : ℕ, ∃ y : Fin n → E,
      ∀ v, Generated y v ↔ Generated x v ∧ ∀ f ∈ s, f v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Fintype.card ι, fun j => x ((Fintype.equivFin ι).symm j), ?_⟩
    intro v
    simpa using generated_reindex x (Fintype.equivFin ι).symm v
  | @insert f s hfs ih =>
    obtain ⟨n, y, hy⟩ := ih
    let e := (Fintype.equivFin (Fin n ⊕ (Fin n × Fin n))).symm
    refine ⟨Fintype.card (Fin n ⊕ (Fin n × Fin n)),
      fun j => cutGenerator y f (e j), ?_⟩
    intro v
    rw [generated_reindex, generated_cut_iff, hy]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

/-- Intersecting a finitely generated cone with any subspace remains finitely generated. -/
theorem exists_generators_subspace [FiniteDimensional ℝ E]
    (x : ι → E) (S : Submodule ℝ E) :
    ∃ n : ℕ, ∃ y : Fin n → E,
      ∀ v, Generated y v ↔ Generated x v ∧ v ∈ S := by
  classical
  let b := Module.finBasis ℝ (E ⧸ S)
  let f : Fin (Module.finrank ℝ (E ⧸ S)) → E →ₗ[ℝ] ℝ :=
    fun i => (b.coord i).comp S.mkQ
  let s : Finset (E →ₗ[ℝ] ℝ) := Finset.univ.image f
  obtain ⟨n, y, hy⟩ := exists_generators_finite_equations x s
  refine ⟨n, y, fun v => (hy v).trans ?_⟩
  apply and_congr_right
  intro _
  have heq : (∀ g ∈ s, g v = 0) ↔ ∀ i, f i v = 0 := by
    simp [s]
  rw [heq]
  constructor
  · intro hv
    have hz : S.mkQ v = 0 := by
      apply b.ext_elem
      intro i
      simpa [f, Module.Basis.coord_apply] using hv i
    exact (Submodule.Quotient.mk_eq_zero S).mp hz
  · intro hv i
    have hz : S.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hv
    simp [f, hz]

end MO162288Intersection

#print axioms MO162288Intersection.generated_cut_iff
#print axioms MO162288Intersection.exists_generators_subspace
