import Fenchel
import PolygonRigidityCore

/-!
# Metric comparison along a cyclic edge list

Fenchel and local chord expansion force each adjacent two-edge chord fixed
when the source has total turning at most `2π`.
-/

open InnerProductGeometry

namespace MO162288Research

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A relation holds at every consecutive pair of a path with prescribed endpoints. -/
def PathRel {α : Type*} (R : α → α → Prop) (a : α) : List α → α → Prop
  | [], b => R a b
  | c :: l, b => R a c ∧ PathRel R c l b

def ChordCompatible (a b : E × F) : Prop :=
  ‖a.2‖ = ‖a.1‖ ∧ ‖b.2‖ = ‖b.1‖ ∧ ‖a.1 + b.1‖ ≤ ‖a.2 + b.2‖

theorem anglePath_le_of_compatible (a b : E × F) (l : List (E × F))
    (h : PathRel ChordCompatible a l b) :
    anglePath a.2 (l.map Prod.snd) b.2 ≤ anglePath a.1 (l.map Prod.fst) b.1 := by
  induction l generalizing a with
  | nil => exact turning_angle_le_of_chord_expansion h.1 h.2.1 h.2.2
  | cons c l ih =>
    exact add_le_add
      (turning_angle_le_of_chord_expansion h.1.1 h.1.2.1 h.1.2.2) (ih c h.2)

theorem path_chords_eq_of_turning_le (a b : E × F) (l : List (E × F))
    (h : PathRel ChordCompatible a l b)
    (ht : anglePath a.1 (l.map Prod.fst) b.1 ≤
      anglePath a.2 (l.map Prod.snd) b.2) :
    PathRel (fun p q : E × F => ‖p.2 + q.2‖ = ‖p.1 + q.1‖) a l b := by
  induction l generalizing a with
  | nil =>
    exact chord_eq_of_turning_angle_eq h.1 h.2.1
      (le_antisymm (anglePath_le_of_compatible a b [] h) ht)
  | cons c l ih =>
    have hfirst := turning_angle_le_of_chord_expansion h.1.1 h.1.2.1 h.1.2.2
    have hrest := anglePath_le_of_compatible c b l h.2
    change angle a.1 c.1 + anglePath c.1 (l.map Prod.fst) b.1 ≤
      angle a.2 c.2 + anglePath c.2 (l.map Prod.snd) b.2 at ht
    refine ⟨chord_eq_of_turning_angle_eq h.1.1 h.1.2.1 (by linarith),
      ih c h.2 (by linarith)⟩

/-- Every adjacent two-edge chord is fixed. The input consists only of metric
conditions and the source turning bound; no convexity certificate is assumed. -/
theorem cyclic_chords_eq (a : E × F) (l : List (E × F))
    (h : PathRel ChordCompatible a l a)
    (hclosed : (a.2 :: l.map Prod.snd).sum = 0)
    (hnz : ∀ v ∈ a.2 :: l.map Prod.snd, v ≠ 0)
    (hupper : totalTurning (a.1 :: l.map Prod.fst) ≤ 2 * Real.pi) :
    PathRel (fun p q : E × F => ‖p.2 + q.2‖ = ‖p.1 + q.1‖) a l a := by
  apply path_chords_eq_of_turning_le a a l h
  exact hupper.trans (polygonal_fenchel (a.2 :: l.map Prod.snd) (by simp) hnz hclosed)

end MO162288Research

#print axioms MO162288Research.anglePath_le_of_compatible
#print axioms MO162288Research.path_chords_eq_of_turning_le
#print axioms MO162288Research.cyclic_chords_eq
