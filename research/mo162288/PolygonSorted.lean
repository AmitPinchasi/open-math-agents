import PolarTurning
import PolygonOfFn

/-! The source turning bound stated directly for a polygon's rotated vertex list. -/

open MO162288Research

namespace MO162288Hull

theorem exists_rotated_polygon_turning_le {n : ℕ} (P : Polygon E n)
    (hnz : ∀ i, edgeVec P i ≠ 0)
    (hsorted : (closedWalkOfPolygon P).IsCyclicCCWEdgeSort (Equiv.refl (Fin n))) :
    ∃ k : ℕ, totalTurning (polygonEdges
      (List.ofFn (fun i => P (((finRotate n) ^ k) i)))) ≤ 2 * Real.pi := by
  obtain ⟨k, hk⟩ := ClosedWalk.exists_totalTurning_le_of_cyclicSort
    (closedWalkOfPolygon P) (Equiv.refl (Fin n)) hnz hsorted
  refine ⟨k, ?_⟩
  rw [polygonEdges_ofFn_rotate]
  simpa only [Equiv.refl_apply, edge_closedWalkOfPolygon, edgeVec] using hk

end MO162288Hull

#print axioms MO162288Hull.exists_rotated_polygon_turning_le
