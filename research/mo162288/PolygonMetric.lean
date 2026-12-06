import CyclicMetric
import PolygonEdges

/-! Metric helpers joining cyclic vertex lists to the edge-list Fenchel theorem. -/

namespace MO162288Research

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def VertexEq (f : E → F) (a b : E) : Prop := ‖f b - f a‖ = ‖b - a‖

def metricPath (f : E → F) (a : E) : List E → List (E × F)
  | [] => []
  | b :: l => (b - a, f b - f a) :: metricPath f b l

theorem metricPath_fst (f : E → F) (a : E) (l : List E) :
    (metricPath f a l).map Prod.fst = edgePath a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [metricPath, List.map_cons, edgePath, ih]

theorem metricPath_snd (f : E → F) (a : E) (l : List E) :
    (metricPath f a l).map Prod.snd = edgePath (f a) (l.map f) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [metricPath, List.map_cons, edgePath, ih]

theorem metricPath_append_two (f : E → F) (a b c : E) (l : List E) :
    metricPath f a (l ++ [b, c]) =
      metricPath f a (l ++ [b]) ++ [(c - b, f c - f b)] := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [metricPath, ih]

theorem pathRel_iff_chain {α : Type*} (R : α → α → Prop) (a b : α) (l : List α) :
    PathRel R a l b ↔ (a :: (l ++ [b])).IsChain R := by
  induction l generalizing a with
  | nil => simp [PathRel]
  | cons c l ih => simp [PathRel, List.isChain_cons_cons, ih]

theorem metricPath_compatible (f : E → F) (a : E) (l : List E)
    (hside : (a :: l).IsChain (VertexEq f))
    (hexp : ∀ u ∈ a :: l, ∀ v ∈ a :: l, ‖v - u‖ ≤ ‖f v - f u‖) :
    (metricPath f a l).IsChain ChordCompatible := by
  induction l generalizing a with
  | nil => exact .nil
  | cons b l ih =>
    cases l with
    | nil => exact .singleton _
    | cons c l =>
      have hab := (List.isChain_cons_cons.mp hside).1
      have htail := (List.isChain_cons_cons.mp hside).2
      have hbc := (List.isChain_cons_cons.mp htail).1
      have hac := hexp a (by simp) c (by simp)
      refine .cons_cons ?_ (ih b htail ?_)
      · refine ⟨hab, hbc, ?_⟩
        change ‖(b - a) + (c - b)‖ ≤ ‖(f b - f a) + (f c - f b)‖
        have hs : (b - a) + (c - b) = c - a := by abel
        have ht : (f b - f a) + (f c - f b) = f c - f a := by abel
        simpa only [hs, ht] using hac
      · intro u hu v hv
        exact hexp u (by simp only [List.mem_cons]; exact Or.inr hu)
          v (by simp only [List.mem_cons]; exact Or.inr hv)

theorem edgePath_ne_zero (a : E) (l : List E)
    (h : (a :: l).IsChain (fun u v => u ≠ v)) :
    ∀ v ∈ edgePath a l, v ≠ 0 := by
  induction l generalizing a with
  | nil => simp [edgePath]
  | cons b l ih =>
    have hab := (List.isChain_cons_cons.mp h).1
    have htail := (List.isChain_cons_cons.mp h).2
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact sub_ne_zero.mpr hab.symm
    · exact ih b htail v hv

theorem closed_isChain_ne {a b : E} {l : List E} (h : (a :: b :: l).Nodup) :
    (a :: ((b :: l) ++ [a])).IsChain (fun u v => u ≠ v) := by
  apply List.isChain_cons_cons.mpr
  refine ⟨?_, ?_⟩
  · exact fun hab => (List.nodup_cons.mp h).1 (by simp [hab])
  · have ht : ((b :: l) ++ [a]).Nodup := by
      simpa only [List.concat_eq_append] using
        List.Nodup.concat (List.nodup_cons.mp h).1 (List.nodup_cons.mp h).2
    exact ht.isChain

theorem metric_cycle_chords_eq (f : E → F) (a b c : E) (l : List E)
    (hnd : (a :: b :: c :: l).Nodup)
    (hside : PathRel (VertexEq f) a (b :: c :: l) a)
    (hexp : ∀ u ∈ a :: b :: c :: l, ∀ v ∈ a :: b :: c :: l,
      ‖v - u‖ ≤ ‖f v - f u‖)
    (hupper : totalTurning (polygonEdges (a :: b :: c :: l)) ≤ 2 * Real.pi) :
    PathRel (fun p q : E × F => ‖p.2 + q.2‖ = ‖p.1 + q.1‖)
      (b - a, f b - f a) (metricPath f b ((c :: l) ++ [a]))
      (b - a, f b - f a) := by
  let first : E × F := (b - a, f b - f a)
  let rest := metricPath f b ((c :: l) ++ [a])
  have hside' : (a :: ((b :: c :: l) ++ [a, b])).IsChain (VertexEq f) := by
    simp only [List.isChain_cons_append_cons_cons, List.isChain_singleton, and_true]
    exact ⟨(pathRel_iff_chain _ _ _ _).mp hside, hside.1⟩
  have hm : ∀ u ∈ a :: ((b :: c :: l) ++ [a, b]), u ∈ a :: b :: c :: l := by
    intro u hu
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hu ⊢
    tauto
  have hc := metricPath_compatible f a ((b :: c :: l) ++ [a, b]) hside'
    (fun u hu v hv => hexp u (hm u hu) v (hm v hv))
  have hcomp : PathRel ChordCompatible first rest first := by
    apply (pathRel_iff_chain _ _ _ _).mpr
    simpa only [List.cons_append, metricPath, metricPath_append_two, first, rest] using hc
  have hs : first.1 :: rest.map Prod.fst = polygonEdges (a :: b :: c :: l) := by
    simp only [first, rest, metricPath_fst, polygonEdges, List.cons_append, edgePath]
  have ht : first.2 :: rest.map Prod.snd =
      polygonEdges ((a :: b :: c :: l).map f) := by
    simp only [first, rest, metricPath_snd, List.map_cons, List.map_append,
      List.map_nil, polygonEdges, List.cons_append, edgePath]
  have hclosed : (first.2 :: rest.map Prod.snd).sum = 0 := by
    rw [ht]
    exact polygonEdges_sum _
  have hchain : (a :: ((b :: c :: l) ++ [a])).IsChain (fun u v => u ≠ v) :=
    closed_isChain_ne hnd
  have hm' : ∀ u ∈ a :: ((b :: c :: l) ++ [a]), u ∈ a :: b :: c :: l := by
    intro u hu
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hu ⊢
    tauto
  have htarget : ((a :: ((b :: c :: l) ++ [a])).map f).IsChain
      (fun u v => u ≠ v) := by
    apply (List.isChain_map f).mpr
    apply hchain.imp_of_mem_imp
    intro u v hu hv huv heq
    have hx := hexp u (hm' u hu) v (hm' v hv)
    have hz : ‖v - u‖ ≤ 0 := by simpa [heq] using hx
    exact huv (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm hz (norm_nonneg _)))).symm
  have hnz : ∀ v ∈ first.2 :: rest.map Prod.snd, v ≠ 0 := by
    rw [ht]
    simpa only [polygonEdges, List.map_cons, List.map_append, List.map_nil] using
      edgePath_ne_zero (f a) (((b :: c :: l) ++ [a]).map f) htarget
  exact cyclic_chords_eq first rest hcomp hclosed hnz (by simpa only [hs] using hupper)

theorem second_chord_eq (f : E → F) (a b c : E) (l : List E)
    (hnd : (a :: b :: c :: l).Nodup)
    (hside : PathRel (VertexEq f) a (b :: c :: l) a)
    (hexp : ∀ u ∈ a :: b :: c :: l, ∀ v ∈ a :: b :: c :: l,
      ‖v - u‖ ≤ ‖f v - f u‖)
    (hupper : totalTurning (polygonEdges (a :: b :: c :: l)) ≤ 2 * Real.pi) :
    VertexEq f a c := by
  have hfixed := metric_cycle_chords_eq f a b c l hnd hside hexp hupper
  have hf : ‖(f b - f a) + (f c - f b)‖ = ‖(b - a) + (c - b)‖ := hfixed.1
  have hs' : (b - a) + (c - b) = c - a := by abel
  have ht' : (f b - f a) + (f c - f b) = f c - f a := by abel
  simpa only [VertexEq, hs', ht'] using hf

theorem third_chord_eq (f : E → F) (a b c d : E) (l : List E)
    (hnd : (a :: b :: c :: d :: l).Nodup)
    (hside : PathRel (VertexEq f) a (b :: c :: d :: l) a)
    (hexp : ∀ u ∈ a :: b :: c :: d :: l, ∀ v ∈ a :: b :: c :: d :: l,
      ‖v - u‖ ≤ ‖f v - f u‖)
    (hupper : totalTurning (polygonEdges (a :: b :: c :: d :: l)) ≤ 2 * Real.pi) :
    VertexEq f b d := by
  have hfixed := metric_cycle_chords_eq f a b c (d :: l) hnd hside hexp hupper
  have hf : ‖(f c - f b) + (f d - f c)‖ = ‖(c - b) + (d - c)‖ := hfixed.2.1
  have hs : (c - b) + (d - c) = d - b := by abel
  have ht : (f c - f b) + (f d - f c) = f d - f b := by abel
  simpa only [VertexEq, hs, ht] using hf

end MO162288Research

#print axioms MO162288Research.metricPath_compatible
#print axioms MO162288Research.closed_isChain_ne
#print axioms MO162288Research.second_chord_eq
#print axioms MO162288Research.third_chord_eq
