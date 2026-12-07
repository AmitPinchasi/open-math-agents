import PolygonEdges
import Mathlib.Data.List.ChainOfFn
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Finite-indexed polygons and vertex lists

The cyclic edge list of `List.ofFn p` is exactly `List.ofFn` of the cyclic
differences of `p`. Cyclic cuts commute with the successor permutation. The
last lemma also converts indexed side relations to the closed list chain.
-/

namespace MO162288Research

variable {E : Type*} [NormedAddCommGroup E]

theorem finRotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

theorem edgePath_ofFn {n : ℕ} (p : Fin (n + 1) → E) (b : E) :
    edgePath (p 0) (List.ofFn (fun i : Fin n => p i.succ) ++ [b]) =
      List.ofFn (fun i : Fin n => p i.succ - p i.castSucc) ++ [b - p (Fin.last n)] := by
  induction n generalizing p with
  | zero => simp [edgePath]
  | succ n ih =>
    simp only [List.ofFn_succ, List.cons_append, edgePath]
    congr 1
    simpa only [Fin.castSucc_succ, Fin.succ_last] using ih (fun i => p i.succ)

/-- Indexed cyclic differences equal the directed edges of the corresponding list. -/
theorem polygonEdges_ofFn {n : ℕ} (p : Fin n → E) :
    polygonEdges (List.ofFn p) =
      List.ofFn (fun i => p (finRotate n i) - p i) := by
  cases n with
  | zero => simp [polygonEdges]
  | succ n =>
    rw [List.ofFn_succ, polygonEdges, edgePath_ofFn]
    rw [List.ofFn_succ']
    simp only [finRotate_castSucc, finRotate_last, List.concat_eq_append]

/-- A cyclic cut commutes with the successor permutation. -/
theorem finRotate_pow_apply_comm (n k : ℕ) (i : Fin n) :
    ((finRotate n) ^ k) (finRotate n i) =
      finRotate n (((finRotate n) ^ k) i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simpa only [pow_succ, Equiv.Perm.mul_apply] using ih (finRotate n i)

/-- Edge-list conversion after the cyclic cut returned by planar edge sorting. -/
theorem polygonEdges_ofFn_rotate {n : ℕ} (p : Fin n → E) (k : ℕ) :
    polygonEdges (List.ofFn (fun i => p (((finRotate n) ^ k) i))) =
      List.ofFn (fun i => p (finRotate n (((finRotate n) ^ k) i)) -
        p (((finRotate n) ^ k) i)) := by
  rw [polygonEdges_ofFn]
  simp only [finRotate_pow_apply_comm]

section Relations

variable {α : Type*} (R : α → α → Prop)

theorem isChain_ofFn_append {n : ℕ} (p : Fin (n + 1) → α) (b : α)
    (hnext : ∀ i : Fin n, R (p i.castSucc) (p i.succ))
    (hlast : R (p (Fin.last n)) b) :
    (List.ofFn p ++ [b]).IsChain R := by
  induction n generalizing p with
  | zero => simpa using hlast
  | succ n ih =>
    rw [List.ofFn_succ, List.cons_append, List.ofFn_succ, List.cons_append,
      List.isChain_cons_cons]
    refine ⟨hnext 0, ?_⟩
    have htail := ih (fun i => p i.succ)
      (fun i => by simpa only [Fin.castSucc_succ] using hnext i.succ)
      (by simpa only [Fin.succ_last] using hlast)
    simpa only [List.ofFn_succ, List.cons_append] using htail

/-- A relation on every indexed polygon side holds on the closed vertex chain. -/
theorem isChain_ofFn_cyclic {n : ℕ} (p : Fin (n + 1) → α)
    (hside : ∀ i, R (p i) (p (finRotate (n + 1) i))) :
    (List.ofFn p ++ [p 0]).IsChain R := by
  apply isChain_ofFn_append R p (p 0)
  · intro i
    simpa only [finRotate_castSucc] using hside i.castSucc
  · simpa only [finRotate_last] using hside (Fin.last n)

/-- Indexed side relations still form a closed chain after any cyclic cut. -/
theorem isChain_ofFn_cyclic_rotate {n : ℕ} (p : Fin (n + 1) → α) (k : ℕ)
    (hside : ∀ i, R (p i) (p (finRotate (n + 1) i))) :
    (List.ofFn (fun i => p (((finRotate (n + 1)) ^ k) i)) ++
      [p (((finRotate (n + 1)) ^ k) 0)]).IsChain R := by
  apply isChain_ofFn_cyclic R
  intro i
  simpa only [finRotate_pow_apply_comm] using hside (((finRotate (n + 1)) ^ k) i)

end Relations

end MO162288Research

#print axioms MO162288Research.polygonEdges_ofFn
#print axioms MO162288Research.polygonEdges_ofFn_rotate
#print axioms MO162288Research.isChain_ofFn_cyclic
