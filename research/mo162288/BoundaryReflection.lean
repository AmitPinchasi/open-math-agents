import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Boundary reflection for the acute-cone problem MO162288

Prepared for AmitPinchasi using Codex (GPT-6), 7 December 2026.
These are component lemmas, not an `OMA.solution` declaration.

The finite coefficient description `Generated` is the description used by
`ConeGen` in pending statement PR160628. `OrthogonalSupport` records precisely
the generator facts needed from a supporting facet. Existence of a supporting
facet at every boundary point remains a separate geometric obligation.
-/

open scoped BigOperators

namespace MO162288Boundary

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Generated (x : ι → E) (v : E) : Prop :=
  ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ v = ∑ i, c i • x i

abbrev Point (x : ι → E) := {v : E // Generated x v}

noncomputable def coeff {x : ι → E} (v : Point x) : ι → ℝ :=
  Classical.choose v.property

theorem coeff_nonneg {x : ι → E} (v : Point x) (i : ι) :
    0 ≤ coeff v i := (Classical.choose_spec v.property).1 i

theorem point_eq_sum {x : ι → E} (v : Point x) :
    v.val = ∑ i, coeff v i • x i := (Classical.choose_spec v.property).2

def leftPart (x : ι → E) (A : ι → Prop) [DecidablePred A] (c : ι → ℝ) : E :=
  ∑ i, (if A i then c i else 0) • x i

def rightPart (x : ι → E) (A : ι → Prop) [DecidablePred A] (c : ι → ℝ) : E :=
  ∑ i, (if A i then 0 else c i) • x i

theorem parts_add (x : ι → E) (A : ι → Prop) [DecidablePred A] (c : ι → ℝ) :
    leftPart x A c + rightPart x A c = ∑ i, c i • x i := by
  classical
  unfold leftPart rightPart
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A i <;> simp [hi]

theorem point_eq_parts (x : ι → E) (A : ι → Prop) [DecidablePred A] (v : Point x) :
    v.val = leftPart x A (coeff v) + rightPart x A (coeff v) := by
  rw [parts_add]
  exact point_eq_sum v

def OrthogonalSupport (x : ι → E) (A : ι → Prop) (h : E) : Prop :=
  (∀ i, 0 ≤ inner ℝ h (x i)) ∧
  ∀ i j, A i → ¬ A j → inner ℝ h (x i) = 0 → inner ℝ h (x j) = 0 →
    inner ℝ (x i) (x j) = 0

theorem coefficient_support_zero (x : ι → E) (h : E) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hh : ∀ i, 0 ≤ inner ℝ h (x i))
    (hz : inner ℝ h (∑ i, c i • x i) = 0) (i : ι) (hi : c i ≠ 0) :
    inner ℝ h (x i) = 0 := by
  classical
  simp only [inner_sum, inner_smul_right] at hz
  have hterm : c i * inner ℝ h (x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hc j) (hh j))).mp hz i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hterm).resolve_left hi

/-- Any two color contributions supported on the same orthogonal face are orthogonal. -/
theorem left_right_orthogonal (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (h : E) (hs : OrthogonalSupport x A h) (c d : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hcz : inner ℝ h (∑ i, c i • x i) = 0)
    (hdz : inner ℝ h (∑ i, d i • x i) = 0) :
    inner ℝ (leftPart x A c) (rightPart x A d) = 0 := by
  classical
  unfold leftPart rightPart
  rw [sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hiA : A i
  · by_cases hjA : A j
    · simp [hjA]
    · by_cases hci : c i = 0
      · simp [hiA, hci]
      · by_cases hdj : d j = 0
        · simp [hjA, hdj]
        · have hi0 := coefficient_support_zero x h c hc hs.1 hcz i hci
          have hj0 := coefficient_support_zero x h d hd hs.1 hdz j hdj
          simp [hiA, hjA, real_inner_smul_left, inner_smul_right,
            hs.2 i j hiA hjA hi0 hj0]
  · simp [hiA]

theorem inner_combinations_nonneg (x : ι → E)
    (hg : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) (c d : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ inner ℝ (∑ i, c i • x i) (∑ i, d i • x i) := by
  classical
  simp only [sum_inner, inner_sum, real_inner_smul_left, inner_smul_right]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hd i)
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (hc j) (hg j i)

theorem left_right_nonneg (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (hg : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) (c d : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i) :
    0 ≤ inner ℝ (leftPart x A c) (rightPart x A d) := by
  apply inner_combinations_nonneg x hg
  · intro i
    split_ifs <;> simp_all
  · intro i
    split_ifs <;> simp_all

theorem orthogonal_split_unique (a b c d : E)
    (hsum : a + b = c + d)
    (hab : inner ℝ a b = 0) (had : inner ℝ a d = 0)
    (hcb : inner ℝ c b = 0) (hcd : inner ℝ c d = 0) :
    a = c ∧ b = d := by
  have heq : a - c = d - b := by
    calc
      a - c = (a + b) - (c + b) := by abel
      _ = (c + d) - (c + b) := by rw [hsum]
      _ = d - b := by abel
  have hac : a = c := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      inner ℝ (a - c) (a - c) = inner ℝ (a - c) (d - b) :=
        congrArg (fun z => inner ℝ (a - c) z) heq
      _ = 0 := by simp [inner_sub_left, inner_sub_right, hab, had, hcb, hcd]
  refine ⟨hac, ?_⟩
  subst c
  exact add_left_cancel hsum

/-- On an exposed orthogonal face, the color split is independent of the nonnegative coefficients. -/
theorem parts_unique_on_support (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (h : E) (hs : OrthogonalSupport x A h) (c d : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (heq : (∑ i, c i • x i) = ∑ i, d i • x i)
    (hcz : inner ℝ h (∑ i, c i • x i) = 0) :
    leftPart x A c = leftPart x A d ∧ rightPart x A c = rightPart x A d := by
  have hdz : inner ℝ h (∑ i, d i • x i) = 0 := by rw [← heq]; exact hcz
  apply orthogonal_split_unique
  · simpa only [parts_add] using heq
  · exact left_right_orthogonal x A h hs c c hc hc hcz hcz
  · exact left_right_orthogonal x A h hs c d hc hd hcz hdz
  · exact left_right_orthogonal x A h hs d c hd hc hdz hcz
  · exact left_right_orthogonal x A h hs d d hd hd hdz hdz

noncomputable def reflect (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (v : Point x) : E := leftPart x A (coeff v) - rightPart x A (coeff v)

def Boundary (x : ι → E) (A : ι → Prop) (v : Point x) : Prop :=
  ∃ h, OrthogonalSupport x A h ∧ inner ℝ h v.val = 0

theorem point_parts_orthogonal (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (v : Point x) (hv : Boundary x A v) :
    inner ℝ (leftPart x A (coeff v)) (rightPart x A (coeff v)) = 0 := by
  obtain ⟨h, hs, hz⟩ := hv
  have hz' : inner ℝ h (∑ i, coeff v i • x i) = 0 := by
    rw [← point_eq_sum v]
    exact hz
  exact left_right_orthogonal x A h hs (coeff v) (coeff v)
    (coeff_nonneg v) (coeff_nonneg v) hz' hz'

theorem reflected_difference_identity (a b c d : E) :
    ‖(a - b) - (c - d)‖ ^ 2 - ‖(a + b) - (c + d)‖ ^ 2 =
      4 * (inner ℝ a d + inner ℝ c b - inner ℝ a b - inner ℝ c d) := by
  have hsub : (a - b) - (c - d) = (a - c) - (b - d) := by abel
  have hadd : (a + b) - (c + d) = (a - c) + (b - d) := by abel
  rw [hsub, hadd, norm_sub_sq_real, norm_add_sq_real]
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- The boundary reflection never decreases an ambient distance. -/
theorem reflect_distance_nondecreasing (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (hg : ∀ i j, 0 ≤ inner ℝ (x i) (x j)) (v w : Point x)
    (hv : Boundary x A v) (hw : Boundary x A w) :
    ‖v.val - w.val‖ ≤ ‖reflect x A v - reflect x A w‖ := by
  have h1 := point_parts_orthogonal x A v hv
  have h2 := point_parts_orthogonal x A w hw
  have h3 := left_right_nonneg x A hg (coeff v) (coeff w)
    (coeff_nonneg v) (coeff_nonneg w)
  have h4 := left_right_nonneg x A hg (coeff w) (coeff v)
    (coeff_nonneg w) (coeff_nonneg v)
  have hid := reflected_difference_identity
    (leftPart x A (coeff v)) (rightPart x A (coeff v))
    (leftPart x A (coeff w)) (rightPart x A (coeff w))
  rw [← point_eq_parts x A v, ← point_eq_parts x A w] at hid
  change ‖reflect x A v - reflect x A w‖ ^ 2 - ‖v.val - w.val‖ ^ 2 = _ at hid
  nlinarith [norm_nonneg (v.val - w.val), norm_nonneg (reflect x A v - reflect x A w)]

/-- Points on one common supporting face have exactly the same reflected distance. -/
theorem reflect_distance_eq_on_support (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (v w : Point x) (h : E) (hs : OrthogonalSupport x A h)
    (hv : inner ℝ h v.val = 0) (hw : inner ℝ h w.val = 0) :
    ‖reflect x A v - reflect x A w‖ = ‖v.val - w.val‖ := by
  have hv' : inner ℝ h (∑ i, coeff v i • x i) = 0 := by rw [← point_eq_sum v]; exact hv
  have hw' : inner ℝ h (∑ i, coeff w i • x i) = 0 := by rw [← point_eq_sum w]; exact hw
  have h1 := left_right_orthogonal x A h hs (coeff v) (coeff v)
    (coeff_nonneg v) (coeff_nonneg v) hv' hv'
  have h2 := left_right_orthogonal x A h hs (coeff w) (coeff w)
    (coeff_nonneg w) (coeff_nonneg w) hw' hw'
  have h3 := left_right_orthogonal x A h hs (coeff v) (coeff w)
    (coeff_nonneg v) (coeff_nonneg w) hv' hw'
  have h4 := left_right_orthogonal x A h hs (coeff w) (coeff v)
    (coeff_nonneg w) (coeff_nonneg v) hw' hv'
  have hid := reflected_difference_identity
    (leftPart x A (coeff v)) (rightPart x A (coeff v))
    (leftPart x A (coeff w)) (rightPart x A (coeff w))
  rw [← point_eq_parts x A v, ← point_eq_parts x A w] at hid
  change ‖reflect x A v - reflect x A w‖ ^ 2 - ‖v.val - w.val‖ ^ 2 = _ at hid
  nlinarith [norm_nonneg (v.val - w.val), norm_nonneg (reflect x A v - reflect x A w)]

noncomputable def singleCoeff (i : ι) : ι → ℝ := by
  classical
  exact fun j => if j = i then 1 else 0

theorem singleCoeff_nonneg (i j : ι) : 0 ≤ singleCoeff i j := by
  classical
  unfold singleCoeff
  split_ifs <;> norm_num

theorem sum_singleCoeff (x : ι → E) (i : ι) :
    (∑ j, singleCoeff i j • x j) = x i := by
  classical
  simp [singleCoeff]

noncomputable def generatorPoint (x : ι → E) (i : ι) : Point x :=
  ⟨x i, singleCoeff i, singleCoeff_nonneg i, (sum_singleCoeff x i).symm⟩

theorem leftPart_singleCoeff (x : ι → E) (A : ι → Prop) [DecidablePred A] (i : ι) :
    leftPart x A (singleCoeff i) = if A i then x i else 0 := by
  classical
  unfold leftPart
  rw [Finset.sum_eq_single i]
  · by_cases hi : A i <;> simp [hi, singleCoeff]
  · intro j _ hji
    by_cases hj : A j <;> simp [hj, singleCoeff, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem rightPart_singleCoeff (x : ι → E) (A : ι → Prop) [DecidablePred A] (i : ι) :
    rightPart x A (singleCoeff i) = if A i then 0 else x i := by
  classical
  unfold rightPart
  rw [Finset.sum_eq_single i]
  · by_cases hi : A i <;> simp [hi, singleCoeff]
  · intro j _ hji
    by_cases hj : A j <;> simp [hj, singleCoeff, hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- On each supported generator, the boundary reflection agrees with the
original sign flip, independently of the chosen coefficient representation. -/
theorem reflect_generator (x : ι → E) (A : ι → Prop) [DecidablePred A] (i : ι)
    (hv : Boundary x A (generatorPoint x i)) :
    reflect x A (generatorPoint x i) = if A i then x i else -(x i) := by
  obtain ⟨h, hs, hz⟩ := hv
  have heq : (∑ j, coeff (generatorPoint x i) j • x j) =
      ∑ j, singleCoeff i j • x j := by
    rw [← point_eq_sum, sum_singleCoeff]
    rfl
  have hcz : inner ℝ h (∑ j, coeff (generatorPoint x i) j • x j) = 0 := by
    rw [← point_eq_sum]
    exact hz
  obtain ⟨hl, hr⟩ := parts_unique_on_support x A h hs
    (coeff (generatorPoint x i)) (singleCoeff i)
    (coeff_nonneg _) (singleCoeff_nonneg i) heq hcz
  unfold reflect
  rw [hl, hr, leftPart_singleCoeff, rightPart_singleCoeff]
  by_cases hi : A i <;> simp [hi]

theorem leftPart_mul (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (c : ι → ℝ) (t : ℝ) :
    leftPart x A (fun i => t * c i) = t • leftPart x A c := by
  unfold leftPart
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A i <;> simp [hi, smul_smul]

theorem rightPart_mul (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (c : ι → ℝ) (t : ℝ) :
    rightPart x A (fun i => t * c i) = t • rightPart x A c := by
  unfold rightPart
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : A i <;> simp [hi, smul_smul]

/-- The chosen reflection has the prescribed sign on every nonnegative
multiple of a supported generator, including normalized section vertices. -/
theorem reflect_generator_multiple (x : ι → E) (A : ι → Prop) [DecidablePred A]
    (i : ι) (t : ℝ) (ht : 0 ≤ t) (v : Point x)
    (hv : Boundary x A v) (he : v.val = t • x i) :
    reflect x A v = if A i then t • x i else -(t • x i) := by
  obtain ⟨h, hs, hz⟩ := hv
  have heq : (∑ j, coeff v j • x j) = ∑ j, (t * singleCoeff i j) • x j := by
    rw [← point_eq_sum v, he]
    simp only [← smul_smul, ← Finset.smul_sum, sum_singleCoeff]
  have hcz : inner ℝ h (∑ j, coeff v j • x j) = 0 := by
    rw [← point_eq_sum v]
    exact hz
  obtain ⟨hl, hr⟩ := parts_unique_on_support x A h hs
    (coeff v) (fun j => t * singleCoeff i j)
    (coeff_nonneg v) (fun j => mul_nonneg ht (singleCoeff_nonneg i j)) heq hcz
  unfold reflect
  rw [hl, hr, leftPart_mul, rightPart_mul, leftPart_singleCoeff, rightPart_singleCoeff]
  by_cases hi : A i <;> simp [hi]

end MO162288Boundary

#print axioms MO162288Boundary.parts_unique_on_support
#print axioms MO162288Boundary.reflect_distance_nondecreasing
#print axioms MO162288Boundary.reflect_distance_eq_on_support
#print axioms MO162288Boundary.reflect_generator
#print axioms MO162288Boundary.reflect_generator_multiple
