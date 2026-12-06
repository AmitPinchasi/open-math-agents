import Fenchel
import ConvexPolygonAngles

/-!
# Turning of strictly convex planar polygons

An ordered vertex list is strictly convex when every triple in list order has
positive signed area. Deleting an interior list vertex preserves that property.
The exact change at its two neighbors cancels its removed turn. Iterating this
deletion reduces the total-turning identity to the triangle angle-sum theorem.
-/

open InnerProductGeometry

namespace MO162288Research

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directed edges from a starting point through a list of subsequent vertices. -/
def edgePath (a : E) : List E → List E
  | [] => []
  | b :: l => (b - a) :: edgePath b l

/-- Directed edges of a cyclic vertex list. -/
def polygonEdges : List E → List E
  | [] => []
  | a :: l => edgePath a (l ++ [a])

theorem anglePath_append_singleton (a b z : E) (l : List E) :
    anglePath a (l ++ [z]) b = anglePath a l z + angle z b := by
  induction l generalizing a with
  | nil => simp [anglePath]
  | cons c l ih => simp [anglePath, ih, add_assoc]

theorem edgePath_append_two (a b c : E) (l : List E) :
    edgePath a (l ++ [b, c]) = edgePath a (l ++ [b]) ++ [c - b] := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [edgePath, ih]

/-- The first and last edges of a path through a nonempty list. -/
theorem edgePath_first_last (a b d : E) (l : List E) :
    ∃ (middle : List E) (z : E), z ∈ d :: l ∧
      edgePath b ((d :: l) ++ [a]) = (d - b) :: (middle ++ [a - z]) := by
  rcases l.eq_nil_or_concat' with rfl | ⟨r, z, rfl⟩
  · exact ⟨[], d, by simp, rfl⟩
  · refine ⟨edgePath d (r ++ [z]), z, by simp, ?_⟩
    simp only [List.cons_append, edgePath, List.append_assoc]
    rw [edgePath_append_two]

/-- Exact cancellation of the turn removed by merging two adjacent edges. -/
theorem totalTurning_merge_eq (x y v w : E) (l : List E) (hy : y ≠ 0)
    (hleft : angle w (x + y) = angle w x + angle x (x + y))
    (hright : angle (x + y) v = angle y v + angle y (x + y)) :
    totalTurning (x :: y :: v :: (l ++ [w])) =
      totalTurning ((x + y) :: v :: (l ++ [w])) := by
  simp only [totalTurning_cons, anglePath_cons, anglePath_append_singleton]
  have h := angle_eq_angle_add_add_angle_add x hy
  linarith

/-- Every three vertices occurring in list order have positive signed area. -/
def StrictConvexList : List Plane → Prop
  | [] => True
  | a :: l => l.Pairwise (fun b c => 0 < signedArea a b c) ∧ StrictConvexList l

/-- Deleting the second displayed vertex preserves the actual convexity predicate. -/
theorem StrictConvexList.delete_second {a b : Plane} {l : List Plane}
    (h : StrictConvexList (a :: b :: l)) : StrictConvexList (a :: l) := by
  exact ⟨(List.pairwise_cons.mp h.1).2, h.2.2⟩

theorem left_turn_delete {a b c z : Plane}
    (habc : 0 < signedArea a b c) (habz : 0 < signedArea a b z)
    (hacz : 0 < signedArea a c z) :
    angle (a - z) (c - a) =
      angle (a - z) (b - a) + angle (b - a) (c - a) := by
  have h := fan_angle_split habz habc hacz
  have h₁ := angle_neg_left (z - a) (c - a)
  have h₂ := angle_neg_left (z - a) (b - a)
  simp only [neg_sub] at h₁ h₂
  rw [angle_comm (b - a) (z - a), angle_comm (c - a) (z - a)] at h
  linarith

theorem right_turn_delete {a b c d : Plane}
    (habc : 0 < signedArea a b c) (hacd : 0 < signedArea a c d)
    (hbcd : 0 < signedArea b c d) :
    angle (c - a) (d - c) =
      angle (c - b) (d - c) + angle (c - b) (c - a) := by
  have h := interior_angle_split habc hacd hbcd
  have h₁ := angle_neg_left (a - c) (d - c)
  have h₂ := angle_neg_left (b - c) (d - c)
  have h₃ := angle_neg_neg (b - c) (a - c)
  simp only [neg_sub] at h₁ h₂ h₃
  linarith

/-- Total turning is unchanged when an internal vertex of a strictly convex
cyclic list with at least four vertices is deleted. -/
theorem totalTurning_delete_second {a b c d : Plane} {l : List Plane}
    (h : StrictConvexList (a :: b :: c :: d :: l)) :
    totalTurning (polygonEdges (a :: b :: c :: d :: l)) =
      totalTurning (polygonEdges (a :: c :: d :: l)) := by
  obtain ⟨middle, z, hz, hpath⟩ := edgePath_first_last a c d l
  have hab : ∀ z ∈ c :: d :: l, 0 < signedArea a b z :=
    (List.pairwise_cons.mp h.1).1
  have hac : ∀ z ∈ d :: l, 0 < signedArea a c z :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp h.1).2).1
  have hbc : ∀ z ∈ d :: l, 0 < signedArea b c z :=
    (List.pairwise_cons.mp h.2.1).1
  have habc := hab c (by simp)
  have hleft := left_turn_delete habc (hab z (by simp only [List.mem_cons]; exact Or.inr hz))
    (hac z hz)
  have hright := right_turn_delete habc (hac d (by simp)) (hbc d (by simp))
  have hy : c - b ≠ 0 := by
    intro heq
    have hcb : c = b := sub_eq_zero.mp heq
    simp [hcb, signedArea, det₂, mul_comm] at habc
  have hsum : (b - a) + (c - b) = c - a := by abel
  have hturn := totalTurning_merge_eq (b - a) (c - b) (d - c) (a - z) middle hy
    (by simpa only [hsum] using hleft) (by simpa only [hsum] using hright)
  rw [hsum] at hturn
  change totalTurning ((b - a) :: (c - b) :: edgePath c ((d :: l) ++ [a])) =
    totalTurning ((c - a) :: edgePath c ((d :: l) ++ [a]))
  rw [hpath]
  exact hturn

/-- The triangle base case, obtained from the usual triangle angle sum. -/
theorem totalTurning_triangle (a b c : Plane) (hb : b ≠ a) :
    totalTurning (polygonEdges [a, b, c]) = 2 * Real.pi := by
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi c hb
  change angle (a - b) (c - b) + angle (b - c) (a - c) +
    angle (c - a) (b - a) = Real.pi at h
  have h₁ := angle_neg_left (a - b) (c - b)
  have h₂ := angle_neg_left (b - c) (a - c)
  have h₃ := angle_neg_left (c - a) (b - a)
  simp only [neg_sub] at h₁ h₂ h₃
  simp only [polygonEdges, List.cons_append, List.nil_append, edgePath,
    totalTurning_cons, anglePath_cons, anglePath_nil]
  linarith

/-- A strictly convex planar polygon has total turning exactly `2π`. -/
theorem totalTurning_strictConvexList (l : List Plane) (hl : 3 ≤ l.length)
    (h : StrictConvexList l) : totalTurning (polygonEdges l) = 2 * Real.pi := by
  have main : ∀ (n : ℕ) (l : List Plane), l.length = n → 3 ≤ l.length →
      StrictConvexList l → totalTurning (polygonEdges l) = 2 * Real.pi := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hl hconv
      cases l with
      | nil => simp at hl
      | cons a l =>
        cases l with
        | nil => simp at hl
        | cons b l =>
          cases l with
          | nil => simp at hl
          | cons c l =>
            cases l with
            | nil =>
              have habc : 0 < signedArea a b c :=
                (List.pairwise_cons.mp hconv.1).1 c (by simp)
              have hb : b ≠ a := by
                intro heq
                simp [heq, signedArea, det₂] at habc
              exact totalTurning_triangle a b c hb
            | cons d l =>
              rw [totalTurning_delete_second hconv]
              apply ih (a :: c :: d :: l).length
              · simp only [List.length_cons] at hlen ⊢
                omega
              · rfl
              · simp
              · exact hconv.delete_second
  exact main l.length l rfl hl h

end MO162288Research

#print axioms MO162288Research.totalTurning_delete_second
#print axioms MO162288Research.totalTurning_strictConvexList
