import Section

/-!
# Extreme generators remain vertices of positive sections

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
The irredundance hypothesis is the generic form of `AreExtremeRays` in
pending statement PR160628.
-/

open scoped BigOperators
open Set

namespace MO162288Extreme

open MO162288Section

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Irredundant (x : ι → E) : Prop :=
  ∀ i, ¬ ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ c i = 0 ∧ x i = ∑ j, c j • x j

theorem normalized_irredundant (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (hx : Irredundant x) :
    Irredundant (normalized x u) := by
  intro i hi
  obtain ⟨c, hc, hci, heq⟩ := hi
  apply hx i
  refine ⟨fun j => inner ℝ u (x i) * c j * (inner ℝ u (x j))⁻¹,
    fun j => mul_nonneg (mul_nonneg (hp i).le (hc j)) (inv_nonneg.mpr (hp j).le),
    by simp [hci], ?_⟩
  calc
    x i = inner ℝ u (x i) • normalized x u i := by
      simp [normalized, smul_smul, ne_of_gt (hp i)]
    _ = inner ℝ u (x i) • ∑ j, c j • normalized x u j := congrArg _ heq
    _ = ∑ j, (inner ℝ u (x i) * c j * (inner ℝ u (x j))⁻¹) • x j := by
      simp only [Finset.smul_sum, normalized, smul_smul, mul_assoc]

theorem irredundant_injective (p : ι → E) (hp : Irredundant p) :
    Function.Injective p := by
  classical
  intro i j hij
  by_contra hne
  apply hp i
  refine ⟨fun k => if k = j then 1 else 0, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs <;> norm_num
  · simp [hne]
  · simpa using hij

theorem normalized_injective (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (hx : Irredundant x) :
    Function.Injective (normalized x u) :=
  irredundant_injective _ (normalized_irredundant x u hp hx)

/-- For an irredundant family on a unit-height hyperplane, a representation
of a generator has coefficient one at that generator. -/
theorem coefficient_self_eq_one (p : ι → E) (u : E)
    (hu : ∀ i, inner ℝ u (p i) = 1) (hp : Irredundant p)
    (i : ι) (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j)
    (heq : p i = ∑ j, c j • p j) : c i = 1 := by
  classical
  have hsum : ∑ j, c j = 1 := by
    have h := congrArg (fun v => inner ℝ u v) heq
    simpa [inner_sum, inner_smul_right, hu] using h.symm
  have hci : c i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
  by_contra hne
  have ht : 0 < 1 - c i := sub_pos.mpr (lt_of_le_of_ne hci hne)
  let r : ι → ℝ := fun j => if j = i then 0 else c j
  have hr : ∀ j, 0 ≤ r j := by
    intro j
    dsimp [r]
    split_ifs <;> simp_all
  have hsplit : c i • p i + (∑ j, r j • p j) = ∑ j, c j • p j := by
    calc
      c i • p i + (∑ j, r j • p j) =
          (∑ j, if j = i then c i • p i else 0) + (∑ j, r j • p j) := by simp
      _ = ∑ j, ((if j = i then c i • p i else 0) + r j • p j) :=
        (Finset.sum_add_distrib).symm
      _ = ∑ j, c j • p j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j = i <;> simp [r, hji]
  have hrem : (∑ j, r j • p j) = (1 - c i) • p i := by
    rw [sub_smul, one_smul]
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm, hsplit, ← heq]
  apply hp i
  refine ⟨fun j => (1 - c i)⁻¹ * r j,
    fun j => mul_nonneg (inv_nonneg.mpr ht.le) (hr j), by simp [r], ?_⟩
  symm
  calc
    (∑ j, ((1 - c i)⁻¹ * r j) • p j) =
        (1 - c i)⁻¹ • (∑ j, r j • p j) := by
      simp only [Finset.smul_sum, smul_smul]
    _ = p i := by rw [hrem, inv_smul_smul₀ (ne_of_gt ht)]

theorem sum_eq_point_of_coefficient_one (p : ι → E) (c : ι → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1) (i : ι) (hi : c i = 1) :
    (∑ j, c j • p j) = p i := by
  classical
  have he : ∑ j ∈ Finset.univ.erase i, c j = 0 := by
    have h := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
    rw [hs, hi] at h
    linarith
  have hz : ∀ j, j ≠ i → c j = 0 := by
    intro j hji
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hc k)).mp he j
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j _ hji
    simp [hz j hji]
  · intro hi'
    exact (hi' (Finset.mem_univ i)).elim

theorem hull_coefficients (p : ι → E) (u : E)
    (hu : ∀ i, inner ℝ u (p i) = 1) {v : E}
    (hv : v ∈ convexHull ℝ (Set.range p)) :
    ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ (∑ j, c j = 1) ∧ v = ∑ j, c j • p j := by
  have hp : ∀ i, 0 < inner ℝ u (p i) := by intro i; rw [hu]; norm_num
  have hn : normalized p u = p := by
    funext i
    simp [normalized, hu]
  have hsection : v ∈ generated p ∩ {w | inner ℝ u w = 1} := by
    rw [section_eq_convexHull p u hp, hn]
    exact hv
  obtain ⟨c, hc, heq⟩ := hsection.1
  refine ⟨c, hc, ?_, heq⟩
  have h := hsection.2
  rw [heq] at h
  simpa [inner_sum, inner_smul_right, hu] using h

theorem irredundant_mem_extremePoints (p : ι → E) (u : E)
    (hu : ∀ i, inner ℝ u (p i) = 1) (hp : Irredundant p) (i : ι) :
    p i ∈ extremePoints ℝ (convexHull ℝ (Set.range p)) := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨subset_convexHull ℝ _ (Set.mem_range_self i), ?_⟩
  intro y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
  obtain ⟨c, hc, hcs, hyc⟩ := hull_coefficients p u hu hy
  obtain ⟨d, hd, hds, hzd⟩ := hull_coefficients p u hu hz
  have hm : p i = ∑ j, (a * c j + b * d j) • p j := by
    rw [← heq, hyc, hzd]
    simp only [Finset.smul_sum, add_smul, smul_smul, Finset.sum_add_distrib]
  have hmix := coefficient_self_eq_one p u hu hp i (fun j => a * c j + b * d j)
    (fun j => add_nonneg (mul_nonneg ha.le (hc j)) (mul_nonneg hb.le (hd j))) hm
  have hci : c i ≤ 1 := by
    rw [← hcs]
    exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
  have hdi : d i ≤ 1 := by
    rw [← hds]
    exact Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
  have hbd : b * d i ≤ b := by simpa using mul_le_mul_of_nonneg_left hdi hb.le
  have hc1 : c i = 1 := by nlinarith
  rw [hyc]
  exact sum_eq_point_of_coefficient_one p c hc hcs i hc1

theorem normalized_mem_extremePoints (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (hx : Irredundant x) (i : ι) :
    normalized x u i ∈ extremePoints ℝ (convexHull ℝ (Set.range (normalized x u))) :=
  irredundant_mem_extremePoints _ u (normalized_inner x u hp)
    (normalized_irredundant x u hp hx) i

/-- An original normalized generator stays extreme in any section containing it.
No affine hypothesis on the intersecting set is needed. -/
theorem normalized_mem_extremePoints_inter (x : ι → E) (u : E)
    (hp : ∀ i, 0 < inner ℝ u (x i)) (hx : Irredundant x)
    (S : Set E) (i : ι) (hi : normalized x u i ∈ S) :
    normalized x u i ∈ extremePoints ℝ
      (convexHull ℝ (Set.range (normalized x u)) ∩ S) := by
  have he := normalized_mem_extremePoints x u hp hx i
  exact inter_extremePoints_subset_extremePoints_of_subset Set.inter_subset_left
    ⟨⟨he.1, hi⟩, he⟩

end MO162288Extreme

#print axioms MO162288Extreme.normalized_injective
#print axioms MO162288Extreme.normalized_mem_extremePoints
#print axioms MO162288Extreme.normalized_mem_extremePoints_inter
