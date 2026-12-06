import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic

/-!
# The polygonal Fenchel inequality

The cyclic turning angles of a nonempty closed list of nonzero vectors sum
to at least `2 * Real.pi`. The proof merges consecutive vectors, using only
the triangle inequality for angles and the angle addition formula.

This is a reusable geometric lemma for the MO162288 research effort. It is
not, by itself, a proof of the cone decomposition conjecture.
-/

open InnerProductGeometry

namespace MO162288Research

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Angular length of the path from `a`, through `l`, to `b`. -/
noncomputable def anglePath (a : E) : List E → E → ℝ
  | [], b => angle a b
  | c :: l, b => angle a c + anglePath c l b

@[simp] theorem anglePath_nil (a b : E) : anglePath a [] b = angle a b := rfl

@[simp] theorem anglePath_cons (a b c : E) (l : List E) :
    anglePath a (c :: l) b = angle a c + anglePath c l b := rfl

/-- An angular path is at least as long as its endpoint angle. -/
theorem angle_le_anglePath (a b : E) (l : List E) :
    angle a b ≤ anglePath a l b := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons c l ih =>
    calc
      angle a b ≤ angle a c + angle c b := angle_le_angle_add_angle a c b
      _ ≤ angle a c + anglePath c l b := add_le_add_left (ih c) _

/-- Changing the initial endpoint costs at most its angular displacement. -/
theorem anglePath_le_start (a a' b : E) (l : List E) :
    anglePath a l b ≤ angle a a' + anglePath a' l b := by
  cases l with
  | nil => exact angle_le_angle_add_angle a a' b
  | cons c l =>
    simp only [anglePath_cons]
    have h := angle_le_angle_add_angle a a' c
    linarith

/-- Changing the final endpoint costs at most its angular displacement. -/
theorem anglePath_le_end (a b b' : E) (l : List E) :
    anglePath a l b ≤ anglePath a l b' + angle b' b := by
  induction l generalizing a with
  | nil => exact angle_le_angle_add_angle a b' b
  | cons c l ih =>
    simp only [anglePath_cons]
    have h := ih c
    linarith

/-- Sum of the successive angles in a cyclic list of vectors. -/
noncomputable def totalTurning : List E → ℝ
  | [] => 0
  | a :: l => anglePath a l a

@[simp] theorem totalTurning_nil : totalTurning ([] : List E) = 0 := rfl

@[simp] theorem totalTurning_cons (a : E) (l : List E) :
    totalTurning (a :: l) = anglePath a l a := rfl

/-- Merging two consecutive nonzero directions does not increase turning. -/
theorem totalTurning_merge_le (x y : E) (l : List E) (hy : y ≠ 0) :
    totalTurning ((x + y) :: l) ≤ totalTurning (x :: y :: l) := by
  simp only [totalTurning_cons, anglePath_cons]
  have h₁ := anglePath_le_start (x + y) y (x + y) l
  have h₂ := anglePath_le_end y (x + y) x l
  have h₃ := angle_eq_angle_add_add_angle_add x hy
  rw [angle_comm y (x + y)] at h₃
  linarith

/-- A cyclic list containing consecutive opposite vectors turns at least `2π`. -/
theorem two_pi_le_totalTurning_of_opposite (x : E) (l : List E) (hx : x ≠ 0) :
    2 * Real.pi ≤ totalTurning (x :: -x :: l) := by
  simp only [totalTurning_cons, anglePath_cons]
  have h := angle_le_anglePath (-x) x l
  rw [angle_neg_self_of_nonzero hx] at h
  rw [angle_self_neg_of_nonzero hx]
  linarith

/-- **Polygonal Fenchel inequality.** A nonempty closed list of nonzero
edge vectors has total turning angle at least `2π`. -/
theorem polygonal_fenchel (l : List E) (hne : l ≠ [])
    (hnz : ∀ x ∈ l, x ≠ 0) (hclosed : l.sum = 0) :
    2 * Real.pi ≤ totalTurning l := by
  have main : ∀ (n : ℕ) (l : List E), l.length = n → l ≠ [] →
      (∀ x ∈ l, x ≠ 0) → l.sum = 0 → 2 * Real.pi ≤ totalTurning l := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hne hnz hclosed
      cases l with
      | nil => exact False.elim (hne rfl)
      | cons x l =>
        have hx : x ≠ 0 := hnz x (by simp)
        cases l with
        | nil =>
          have hxzero : x = 0 := by simpa using hclosed
          exact False.elim (hx hxzero)
        | cons y l =>
          have hy : y ≠ 0 := hnz y (by simp)
          by_cases hxy : x + y = 0
          · have hyneg : y = -x := by
              apply eq_neg_iff_add_eq_zero.mpr
              simpa [add_comm] using hxy
            subst y
            exact two_pi_le_totalTurning_of_opposite x l hx
          · have hsmall : ((x + y) :: l).length < n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have hnewnz : ∀ z ∈ (x + y) :: l, z ≠ 0 := by
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz
              · exact hxy
              · exact hnz z (by simp only [List.mem_cons]; exact Or.inr (Or.inr hz))
            have hnewclosed : ((x + y) :: l).sum = 0 := by
              simpa only [List.sum_cons, add_assoc] using hclosed
            have hrec := ih ((x + y) :: l).length hsmall ((x + y) :: l)
              rfl (by simp) hnewnz hnewclosed
            exact hrec.trans (totalTurning_merge_le x y l hy)
  exact main l.length l rfl hne hnz hclosed

end MO162288Research

#print axioms MO162288Research.polygonal_fenchel
