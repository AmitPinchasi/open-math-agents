import PolygonRigidity
import PolygonOfFn
import PolarTurning

/-!
# Finite indexed planar rigidity with actual cyclic edge order

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
-/

open MO162288Research
namespace MO162288Indexed

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem cycleSides_ofFn {n : ℕ} (p : Fin n → E) (f : E → F)
    (hside : ∀ i, VertexEq f (p i) (p (finRotate n i))) :
    CycleSides f (List.ofFn p) := by
  cases n with
  | zero => simp [CycleSides]
  | succ n =>
    have hc := isChain_ofFn_cyclic (VertexEq f) p hside
    rw [List.ofFn_succ] at hc ⊢
    apply (pathRel_iff_chain (VertexEq f) _ _ _).mpr
    simpa only [List.cons_append] using hc

/-- An injective planar polygon in cyclic edge order admits no proper
expansion of any chord while all its sides keep their length. -/
theorem indexed_planar_rigidity {n : ℕ} (Q : Polygon MO162288Hull.E n)
    (hn : 3 ≤ n) (hQi : Function.Injective Q.vertices)
    (horder : (MO162288Hull.closedWalkOfPolygon Q).IsCyclicCCWEdgeSort
      (Equiv.refl (Fin n)))
    (f : MO162288Hull.E → F)
    (hside : ∀ i, ‖f (Q (finRotate n i)) - f (Q i)‖ =
      ‖Q (finRotate n i) - Q i‖)
    (hexp : ∀ i j, ‖Q j - Q i‖ ≤ ‖f (Q j) - f (Q i)‖) :
    ∀ i j, ‖f (Q j) - f (Q i)‖ = ‖Q j - Q i‖ := by
  classical
  letI : NeZero n := ⟨by omega⟩
  have hnext : ∀ i : Fin n, finRotate n i ≠ i := by
    intro i
    intro heq
    rw [finRotate_apply] at heq
    have hi1 : i + 1 = i + 0 := by simpa using heq
    have ho : (1 : Fin n) = 0 := add_left_cancel hi1
    have hv := congrArg Fin.val ho
    simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    omega
  have hnz : ∀ i, (MO162288Hull.closedWalkOfPolygon Q).edge i ≠ 0 := by
    intro i
    apply sub_ne_zero.mpr
    intro heq
    exact hnext i (hQi heq)
  obtain ⟨k, hupper⟩ := MO162288Hull.ClosedWalk.exists_totalTurning_le_of_cyclicSort
    (MO162288Hull.closedWalkOfPolygon Q) (Equiv.refl _) hnz horder
  let ρ : Equiv.Perm (Fin n) := (finRotate n) ^ k
  let p : Fin n → MO162288Hull.E := fun i => Q (ρ i)
  have hp : Function.Injective p := hQi.comp ρ.injective
  have hnd : (List.ofFn p).Nodup := List.nodup_ofFn.mpr hp
  have hs : CycleSides f (List.ofFn p) := by
    apply cycleSides_ofFn p f
    intro i
    change ‖f (Q (ρ (finRotate n i))) - f (Q (ρ i))‖ =
      ‖Q (ρ (finRotate n i)) - Q (ρ i)‖
    rw [show ρ (finRotate n i) = finRotate n (ρ i) from finRotate_pow_apply_comm n k i]
    exact hside (ρ i)
  have he : ∀ a ∈ List.ofFn p, ∀ b ∈ List.ofFn p, ‖b - a‖ ≤ ‖f b - f a‖ := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact hexp (ρ i) (ρ j)
  have hu : totalTurning (polygonEdges (List.ofFn p)) ≤ 2 * Real.pi := by
    rw [show p = fun i => Q (((finRotate n) ^ k) i) from rfl, polygonEdges_ofFn_rotate]
    simpa only [Equiv.refl_apply, MO162288Hull.closedWalkOfPolygon,
      MO162288Hull.edgeVec] using hupper
  have hm := polygon_rigidity f (List.ofFn p) hnd hs he hu
  intro i j
  have hi : Q i ∈ List.ofFn p := List.mem_ofFn.mpr ⟨ρ.symm i, by simp [p]⟩
  have hj : Q j ∈ List.ofFn p := List.mem_ofFn.mpr ⟨ρ.symm j, by simp [p]⟩
  exact hm (Q i) hi (Q j) hj

end MO162288Indexed

#print axioms MO162288Indexed.indexed_planar_rigidity
