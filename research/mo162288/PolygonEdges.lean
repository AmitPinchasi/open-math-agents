import Fenchel

/-!
# Polygon edge lists and deletion inequalities

Deleting a vertex merges two adjacent directed edges. This cannot increase
total turning, in any real inner product space, without a convexity assumption.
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

omit [InnerProductSpace ℝ E] in
theorem edgePath_sum (a b : E) (l : List E) :
    (edgePath a (l ++ [b])).sum = b - a := by
  induction l generalizing a with
  | nil => simp [edgePath]
  | cons c l ih =>
    simp only [List.cons_append, edgePath, List.sum_cons, ih]
    abel

omit [InnerProductSpace ℝ E] in
/-- The directed edges of a cyclic vertex list sum to zero. -/
theorem polygonEdges_sum (l : List E) : (polygonEdges l).sum = 0 := by
  cases l with
  | nil => simp [polygonEdges]
  | cons a l => simp [polygonEdges, edgePath_sum]

/-- Merging two adjacent directions does not increase an open angular path. -/
theorem anglePath_merge_le (a b x y : E) (l : List E) (hy : y ≠ 0) :
    anglePath a ((x + y) :: l) b ≤ anglePath a (x :: y :: l) b := by
  simp only [anglePath_cons]
  have h₁ := angle_le_angle_add_angle a x (x + y)
  have h₂ := anglePath_le_start (x + y) y b l
  have h₃ := angle_eq_angle_add_add_angle_add x hy
  rw [angle_comm y (x + y)] at h₃
  linarith

/-- The same merge inequality after any unchanged initial sequence. -/
theorem anglePath_merge_prefix_le (a b x y : E) (pre l : List E) (hy : y ≠ 0) :
    anglePath a (pre ++ ((x + y) :: l)) b ≤
      anglePath a (pre ++ (x :: y :: l)) b := by
  induction pre generalizing a with
  | nil => exact anglePath_merge_le a b x y l hy
  | cons c pre ih =>
    simp only [List.cons_append, anglePath_cons]
    exact add_le_add le_rfl (ih c)

/-- Deleting the second vertex cannot increase the total turning. -/
theorem totalTurning_delete_second_le (a b c : E) (l : List E) (hcb : c ≠ b) :
    totalTurning (polygonEdges (a :: c :: l)) ≤
      totalTurning (polygonEdges (a :: b :: c :: l)) := by
  have hy : c - b ≠ 0 := sub_ne_zero.mpr hcb
  have h := totalTurning_merge_le (b - a) (c - b) (edgePath c (l ++ [a])) hy
  have hs : (b - a) + (c - b) = c - a := by abel
  rw [hs] at h
  exact h

/-- Deleting the third vertex cannot increase the total turning. -/
theorem totalTurning_delete_third_le (a b c d : E) (l : List E) (hdc : d ≠ c) :
    totalTurning (polygonEdges (a :: b :: d :: l)) ≤
      totalTurning (polygonEdges (a :: b :: c :: d :: l)) := by
  have hy : d - c ≠ 0 := sub_ne_zero.mpr hdc
  have h := anglePath_merge_le (b - a) (b - a) (c - b) (d - c)
    (edgePath d (l ++ [a])) hy
  have hs : (c - b) + (d - c) = d - b := by abel
  rw [hs] at h
  exact h

end MO162288Research

#print axioms MO162288Research.polygonEdges_sum
#print axioms MO162288Research.totalTurning_delete_second_le
#print axioms MO162288Research.totalTurning_delete_third_le
