import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic

/-!
# Research lemmas for the polygon rigidity route to MO162288

These are local metric/angle implications. They do not prove existence of a
convex polygon section, its total turning, or the final cone theorem.
-/

open scoped BigOperators
open InnerProductGeometry

namespace MO162288Research

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If two edge lengths stay fixed and their sum length increases, the turning
angle weakly decreases. The two configurations may have different dimensions. -/
theorem turning_angle_le_of_chord_expansion
    {x y : E} {u v : F}
    (hx : ‖u‖ = ‖x‖) (hy : ‖v‖ = ‖y‖)
    (hchord : ‖x + y‖ ≤ ‖u + v‖) : angle u v ≤ angle x y := by
  have hs := (sq_le_sq₀ (norm_nonneg (x + y)) (norm_nonneg (u + v))).mpr hchord
  rw [norm_add_sq_real, norm_add_sq_real, hx, hy] at hs
  have hi : inner ℝ x y ≤ inner ℝ u v := by linarith
  unfold angle
  rw [hx, hy]
  exact Real.arccos_le_arccos
    (div_le_div_of_nonneg_right hi (mul_nonneg (norm_nonneg x) (norm_nonneg y)))

/-- Equality of the turning angle and the two edge lengths forces equality of
the chord length; no nondegeneracy assumptions are needed. -/
theorem chord_eq_of_turning_angle_eq
    {x y : E} {u v : F}
    (hx : ‖u‖ = ‖x‖) (hy : ‖v‖ = ‖y‖)
    (ha : angle u v = angle x y) : ‖u + v‖ = ‖x + y‖ := by
  have hi : inner ℝ u v = inner ℝ x y := by
    rw [← cos_angle_mul_norm_mul_norm, ← cos_angle_mul_norm_mul_norm, ha, hx, hy]
  apply (sq_eq_sq₀ (norm_nonneg (u + v)) (norm_nonneg (x + y))).mp
  rw [norm_add_sq_real, norm_add_sq_real, hx, hy, hi]

/-- Finite turning-angle comparison: a lower bound on the total target turning
opposite to the local angle inequalities forces every two-edge chord fixed.
Fenchel supplies that total-turning bound in the polygon application. -/
theorem two_edge_chords_eq_of_total_turning_le
    {ι : Type*} [Fintype ι]
    (x y : ι → E) (u v : ι → F)
    (hx : ∀ i, ‖u i‖ = ‖x i‖) (hy : ∀ i, ‖v i‖ = ‖y i‖)
    (hchord : ∀ i, ‖x i + y i‖ ≤ ‖u i + v i‖)
    (htotal : (∑ i, angle (x i) (y i)) ≤ ∑ i, angle (u i) (v i)) :
    ∀ i, ‖u i + v i‖ = ‖x i + y i‖ := by
  classical
  have hangle : ∀ i, angle (u i) (v i) ≤ angle (x i) (y i) :=
    fun i => turning_angle_le_of_chord_expansion (hx i) (hy i) (hchord i)
  have hz : (∑ i, (angle (x i) (y i) - angle (u i) (v i))) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib]
      exact sub_nonpos.mpr htotal
    · exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hangle i)
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sub_nonneg.mpr (hangle i))).mp hz i (Finset.mem_univ i)
  apply chord_eq_of_turning_angle_eq (hx i) (hy i)
  linarith

end MO162288Research

#print axioms MO162288Research.turning_angle_le_of_chord_expansion
#print axioms MO162288Research.chord_eq_of_turning_angle_eq
#print axioms MO162288Research.two_edge_chords_eq_of_total_turning_le
