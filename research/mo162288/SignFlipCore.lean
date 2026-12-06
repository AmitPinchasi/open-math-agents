import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
# Research certificate: finite algebra behind MO162288

Credit: AmitPinchasi, with Codex assistance.

This is NOT a proof of the open problem and is NOT an OMA.solution submission.
The positive-weight expansion inequality is an explicit hypothesis. Establishing
that hypothesis for arbitrary polytope sections requires Winter's Theorem 3.2
(IMRN 2024, DOI 10.1093/imrn/rnad298), which is NOT formalized here.

The certificate proves the finite algebraic implication and a normalization
helper, without additional axioms, admitted goals, or native_decide.
-/

open scoped BigOperators

namespace MO162288Research

variable {ι : Type*} [Fintype ι]

/-- Positive weights detect equality when all summands weakly increase. -/
theorem pairwise_eq_of_weighted_sum_le
    (w : ι → ℝ) (s t : ι → ι → ℝ)
    (hw : ∀ i, 0 < w i)
    (hst : ∀ i j, s i j ≤ t i j)
    (hweighted : (∑ i, ∑ j, w i * w j * t i j) ≤
      ∑ i, ∑ j, w i * w j * s i j) :
    ∀ i j, s i j = t i j := by
  classical
  let d : ι → ι → ℝ := fun i j => w i * w j * (t i j - s i j)
  have hd : ∀ i j, 0 ≤ d i j := by
    intro i j
    exact mul_nonneg (le_of_lt (mul_pos (hw i) (hw j))) (sub_nonneg.mpr (hst i j))
  have hsplit : (∑ i, ∑ j, d i j) =
      (∑ i, ∑ j, w i * w j * t i j) -
      ∑ i, ∑ j, w i * w j * s i j := by
    simp only [d, mul_sub, Finset.sum_sub_distrib]
  have htotal : (∑ i, ∑ j, d i j) = 0 := by
    apply le_antisymm
    · rw [hsplit]
      exact sub_nonpos.mpr hweighted
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hd i j
  have hrow : ∀ i, (∑ j, d i j) = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg fun j _ => hd k j)).mp htotal i (Finset.mem_univ i)
  intro i j
  have hz : d i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hd i k)).mp
      (hrow i) j (Finset.mem_univ j)
  have hprod : 0 < w i * w j := mul_pos (hw i) (hw j)
  dsimp [d] at hz
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Flip precisely the vectors outside the chosen class. -/
def signFlip (p : ι → E) (A : ι → Prop) [DecidablePred A] (i : ι) : E :=
  if A i then p i else -(p i)

theorem signFlip_distance_nondecreasing
    (p : ι → E) (A : ι → Prop) [DecidablePred A]
    (hgram : ∀ i j, 0 ≤ inner ℝ (p i) (p j)) :
    ∀ i j, ‖p i - p j‖ ^ 2 ≤ ‖signFlip p A i - signFlip p A j‖ ^ 2 := by
  intro i j
  rw [norm_sub_sq_real, norm_sub_sq_real]
  by_cases hi : A i <;> by_cases hj : A j <;>
    simp [signFlip, hi, hj] <;> nlinarith [hgram i j]

/-- The conditional finite implication; it does not establish the geometric
existence of expansion weights. -/
theorem cross_orthogonal_of_expansion_certificate
    (p : ι → E) (A : ι → Prop) [DecidablePred A] (w : ι → ℝ)
    (hw : ∀ i, 0 < w i)
    (hgram : ∀ i j, 0 ≤ inner ℝ (p i) (p j))
    (hexpansion :
      (∑ i, ∑ j, w i * w j * ‖signFlip p A i - signFlip p A j‖ ^ 2) ≤
      ∑ i, ∑ j, w i * w j * ‖p i - p j‖ ^ 2) :
    ∀ i j, A i → ¬ A j → inner ℝ (p i) (p j) = 0 := by
  have hdist := pairwise_eq_of_weighted_sum_le w
    (fun i j => ‖p i - p j‖ ^ 2)
    (fun i j => ‖signFlip p A i - signFlip p A j‖ ^ 2)
    hw (signFlip_distance_nondecreasing p A hgram) hexpansion
  intro i j hi hj
  have heq := hdist i j
  rw [norm_sub_sq_real, norm_sub_sq_real] at heq
  simp [signFlip, hi, hj] at heq
  nlinarith

/-- The sum of an acute finite family is a strictly positive section normal
on every nonzero member. -/
theorem sum_inner_pos
    (p : ι → E) (hgram : ∀ i j, 0 ≤ inner ℝ (p i) (p j))
    (i : ι) (hi : p i ≠ 0) : 0 < inner ℝ (∑ j, p j) (p i) := by
  classical
  rw [sum_inner]
  exact lt_of_lt_of_le (real_inner_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => hgram j i) (Finset.mem_univ i))

end MO162288Research

#print axioms MO162288Research.pairwise_eq_of_weighted_sum_le
#print axioms MO162288Research.signFlip_distance_nondecreasing
#print axioms MO162288Research.cross_orthogonal_of_expansion_certificate
#print axioms MO162288Research.sum_inner_pos
