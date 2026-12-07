import PolygonMetric

/-!
# Rigidity of an expansive polygon with fixed sides

A source polygon with total turning at most `2π` cannot expand any chord while
preserving every side. Fenchel fixes two-step chords. Deleting either of two
adjacent vertices reduces the size, and these two deletions cover every pair
except their already fixed common side.
-/

namespace MO162288Research

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem VertexEq.refl (f : E → F) (a : E) : VertexEq f a a := by
  simp [VertexEq]

theorem VertexEq.symm {f : E → F} {a b : E} (h : VertexEq f a b) :
    VertexEq f b a := by
  unfold VertexEq at h ⊢
  rw [norm_sub_rev (f a) (f b), norm_sub_rev a b]
  exact h

def CycleSides (f : E → F) : List E → Prop
  | [] => True
  | a :: l => PathRel (VertexEq f) a l a

theorem mem_delete_second_of_ne {α : Type*} {a b v : α} {l : List α}
    (h : v ∈ a :: b :: l) (hne : v ≠ b) : v ∈ a :: l := by
  rcases List.mem_cons.mp h with ha | htail
  · exact List.mem_cons.mpr (Or.inl ha)
  · rcases List.mem_cons.mp htail with hb | hrest
    · exact False.elim (hne hb)
    · exact List.mem_cons_of_mem a hrest

theorem mem_delete_third_of_ne {α : Type*} {a b c v : α} {l : List α}
    (h : v ∈ a :: b :: c :: l) (hne : v ≠ c) : v ∈ a :: b :: l := by
  rcases List.mem_cons.mp h with ha | htail
  · exact List.mem_cons.mpr (Or.inl ha)
  · exact List.mem_cons_of_mem a (mem_delete_second_of_ne htail hne)

/-- Full finite metric rigidity. The source and target Euclidean spaces may
have different dimensions. All hypotheses are explicit geometric properties. -/
set_option maxHeartbeats 800000 in
theorem polygon_rigidity (f : E → F) (l : List E)
    (hnd : l.Nodup) (hside : CycleSides f l)
    (hexp : ∀ u ∈ l, ∀ v ∈ l, ‖v - u‖ ≤ ‖f v - f u‖)
    (hupper : totalTurning (polygonEdges l) ≤ 2 * Real.pi) :
    ∀ u ∈ l, ∀ v ∈ l, VertexEq f u v := by
  have main : ∀ (n : ℕ) (l : List E), l.length = n → l.Nodup → CycleSides f l →
      (∀ u ∈ l, ∀ v ∈ l, ‖v - u‖ ≤ ‖f v - f u‖) →
      totalTurning (polygonEdges l) ≤ 2 * Real.pi →
      ∀ u ∈ l, ∀ v ∈ l, VertexEq f u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l hlen hnd hside hexp hupper
      cases l with
      | nil => simp
      | cons a l =>
        cases l with
        | nil =>
          intro u hu v hv
          have hu' : u = a := by simpa using hu
          have hv' : v = a := by simpa using hv
          subst u
          subst v
          exact VertexEq.refl f _
        | cons b l =>
          cases l with
          | nil =>
            intro u hu v hv
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact VertexEq.refl f _
            · exact hside.1
            · exact VertexEq.symm hside.1
            · exact VertexEq.refl f _
          | cons c l =>
            cases l with
            | nil =>
              intro u hu v hv
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hu hv
              rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
              · exact VertexEq.refl f _
              · exact hside.1
              · exact VertexEq.symm hside.2.2
              · exact VertexEq.symm hside.1
              · exact VertexEq.refl f _
              · exact hside.2.1
              · exact hside.2.2
              · exact VertexEq.symm hside.2.1
              · exact VertexEq.refl f _
            | cons d l =>
              have hac := second_chord_eq f a b c (d :: l) hnd hside hexp hupper
              have hbd := third_chord_eq f a b c d l hnd hside hexp hupper
              have hs₁ : List.Sublist (a :: c :: d :: l) (a :: b :: c :: d :: l) :=
                (List.sublist_cons_self b (c :: d :: l)).cons_cons a
              have hs₂ : List.Sublist (a :: b :: d :: l) (a :: b :: c :: d :: l) :=
                ((List.sublist_cons_self c (d :: l)).cons_cons b).cons_cons a
              have hcb : c ≠ b := by
                intro heq
                exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [heq])
              have hdc : d ≠ c := by
                intro heq
                exact (List.nodup_cons.mp (List.nodup_cons.mp
                  (List.nodup_cons.mp hnd).2).2).1 (by simp [heq])
              have hrec₁ := ih (a :: c :: d :: l).length
                (by simp only [List.length_cons] at hlen ⊢; omega)
                (a :: c :: d :: l) rfl (List.Nodup.sublist hs₁ hnd)
                (show CycleSides f (a :: c :: d :: l) from ⟨hac, hside.2.2⟩)
                (fun u hu v hv => hexp u (hs₁.subset hu) v (hs₁.subset hv))
                ((totalTurning_delete_second_le a b c (d :: l) hcb).trans hupper)
              have hrec₂ := ih (a :: b :: d :: l).length
                (by simp only [List.length_cons] at hlen ⊢; omega)
                (a :: b :: d :: l) rfl (List.Nodup.sublist hs₂ hnd)
                (show CycleSides f (a :: b :: d :: l) from
                  ⟨hside.1, hbd, hside.2.2.2⟩)
                (fun u hu v hv => hexp u (hs₂.subset hu) v (hs₂.subset hv))
                ((totalTurning_delete_third_le a b c d l hdc).trans hupper)
              intro u hu v hv
              by_cases hub : u = b
              · subst u
                by_cases hvc : v = c
                · subst v
                  exact hside.2.1
                · exact hrec₂ b (by simp) v (mem_delete_third_of_ne hv hvc)
              · by_cases hvb : v = b
                · subst v
                  by_cases huc : u = c
                  · subst u
                    exact VertexEq.symm hside.2.1
                  · exact hrec₂ u (mem_delete_third_of_ne hu huc) b (by simp)
                · exact hrec₁ u (mem_delete_second_of_ne hu hub)
                    v (mem_delete_second_of_ne hv hvb)
  exact main l.length l rfl hnd hside hexp hupper

end MO162288Research

#print axioms MO162288Research.polygon_rigidity
