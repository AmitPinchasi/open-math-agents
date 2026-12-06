import EdgeOrder

/-!
# Ordering a finite planar hull

Prepared for AmitPinchasi with Codex (GPT-6), 7 December 2026.
The supporting-edge theorem is the attributed Apache-2.0 proof extracted in
HullSupport. This file connects its hypotheses to finite sorting.
-/

noncomputable section
open Set
namespace MO162288Hull

theorem exists_strictMono_reindex {n : ℕ} (f : Fin n → ℝ)
    (hf : Function.Injective f) :
    ∃ e : Fin n ≃ Fin n, StrictMono (f ∘ e) := by
  classical
  let s : Finset ℝ := Finset.univ.image f
  have hs : s.card = n := by
    simpa [s] using Finset.card_image_of_injective Finset.univ hf
  let g : Fin n ↪o ℝ := s.orderEmbOfFin hs
  have hg : ∀ i, ∃ j, f j = g i := by
    intro i
    have hm := s.orderEmbOfFin_mem hs i
    change g i ∈ s at hm
    simpa only [s, Finset.mem_image, Finset.mem_univ, true_and] using hm
  choose a ha using hg
  have hai : Function.Injective a := by
    intro i j hij
    apply g.injective
    rw [← ha i, ← ha j, hij]
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective a ⟨hai, Finite.surjective_of_injective hai⟩
  refine ⟨e, ?_⟩
  intro i j hij
  change f (a i) < f (a j)
  rw [ha i, ha j]
  exact g.strictMono hij

/-- Any injective enumeration of all extreme points can be reordered to a
supporting cyclic polygon, and its edge directions are cyclically sorted. -/
theorem exists_supporting_order {n : ℕ} (P : Polygon E n) (o : E)
    (hn : 3 ≤ n) (hPi : Function.Injective P.vertices)
    (hPe : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)))
    (ho : o ∈ interior (convexHull ℝ (Set.range P.vertices))) :
    ∃ Q : Polygon E n,
      Function.Injective Q.vertices ∧
      Set.range Q.vertices = Set.range P.vertices ∧
      (∀ i r : Fin n, 0 ≤ PlanarArea.det2 (edgeVec Q i) (Q r - Q i)) ∧
      (closedWalkOfPolygon Q).IsCyclicCCWEdgeSort (Equiv.refl (Fin n)) := by
  let K : Set E := convexHull ℝ (Set.range P.vertices)
  have hExt : ∀ i, P i ∈ extremePoints ℝ K := by
    intro i
    rw [← hPe]
    exact ⟨i, rfl⟩
  have hoV : ∀ i, o ≠ P i := by
    intro i hoi
    exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
      (hoi ▸ ho) (hExt i)
  let key : Fin n → ℝ := fun i =>
    Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
  have hkey : Function.Injective key :=
    radialArg_injective_of_extreme P o (interior_subset ho) hExt hoV hPi
  obtain ⟨e, he⟩ := exists_strictMono_reindex key hkey
  let Q : Polygon E n := ⟨fun i => P (e i)⟩
  have hQi : Function.Injective Q.vertices := by
    intro i j hij
    exact e.injective (hPi hij)
  have hQr : Set.range Q.vertices = Set.range P.vertices := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, by simp [Q]⟩
  have hQe : Set.range Q.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range Q.vertices)) := by
    rw [hQr]
    exact hPe
  have hoQ : o ∈ interior (convexHull ℝ (Set.range Q.vertices)) := by
    rw [hQr]
    exact ho
  have hsupport : ∀ i r : Fin n,
      0 ≤ PlanarArea.det2 (edgeVec Q i) (Q r - Q i) := by
    apply extremeOneTurn_chordSupport Q o hn hQi hQe hoQ
    refine ⟨0, ?_⟩
    intro i j hij
    simpa only [pow_zero, Equiv.Perm.one_apply, Q, key, planeComplex,
      Function.comp_apply] using he hij
  refine ⟨Q, hQi, hQr, hsupport, ?_⟩
  exact isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support Q o hn hQi
    (strictRadial_of_support_of_interior Q o hn hQi hoQ hsupport) hsupport

/-- A planar finite hull with interior has at least three generators.
The dimension argument follows the Apache-2.0 Math Lab helper in
`B99PackagingScratch.lean`, at the commit cited in EdgeOrder. -/
theorem three_le_of_hull_interior {n : ℕ} (P : Polygon E n)
    (hint : (interior (convexHull ℝ (Set.range P.vertices))).Nonempty) :
    3 ≤ n := by
  have hspan : affineSpan ℝ (Set.range P.vertices) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hint
  have hn : 0 < n := by
    simpa using AffineSubspace.card_pos_of_affineSpan_eq_top ℝ E E hspan
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hvspan : vectorSpan ℝ (Set.range P.vertices) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E hspan
  have hle := finrank_vectorSpan_range_add_one_le ℝ P.vertices
  rw [hvspan, Module.finrank_top, finrank_euclideanSpace,
    Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

/-- A finite planar convex hull with nonempty interior admits an injective
enumeration of all its extreme points with supporting, sorted boundary edges. -/
theorem finite_hull_ordered_boundary (s : Finset E)
    (hint : (interior (convexHull ℝ (s : Set E))).Nonempty) :
    ∃ (n : ℕ) (Q : Polygon E n),
      3 ≤ n ∧ Function.Injective Q.vertices ∧
      Set.range Q.vertices = extremePoints ℝ (convexHull ℝ (s : Set E)) ∧
      convexHull ℝ (Set.range Q.vertices) = convexHull ℝ (s : Set E) ∧
      (∀ i r : Fin n, 0 ≤ PlanarArea.det2 (edgeVec Q i) (Q r - Q i)) ∧
      (closedWalkOfPolygon Q).IsCyclicCCWEdgeSort (Equiv.refl (Fin n)) := by
  classical
  let K : Set E := convexHull ℝ (s : Set E)
  have hKcp : IsCompact K := s.finite_toSet.isCompact_convexHull ℝ
  have hKcv : Convex ℝ K := convex_convexHull ℝ _
  have hExtF : (extremePoints ℝ K).Finite :=
    s.finite_toSet.subset extremePoints_convexHull_subset
  let W : Finset E := hExtF.toFinset
  have hW : (W : Set E) = extremePoints ℝ K := by simp [W]
  have hHull : convexHull ℝ (W : Set E) = K := by
    have hkm := closure_convexHull_extremePoints hKcp hKcv
    rw [(hExtF.isClosed_convexHull ℝ).closure_eq] at hkm
    rw [hW]
    exact hkm
  let P : Polygon E W.card := ⟨fun i => (W.equivFin.symm i).val⟩
  have hPi : Function.Injective P.vertices := by
    intro i j hij
    exact W.equivFin.symm.injective (Subtype.ext hij)
  have hPr : Set.range P.vertices = (W : Set E) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact (W.equivFin.symm i).property
    · intro hv
      refine ⟨W.equivFin ⟨v, hv⟩, ?_⟩
      simp [P]
  have hPHull : convexHull ℝ (Set.range P.vertices) = K := by
    rw [hPr]
    exact hHull
  have hPe : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) := by
    rw [hPr, hHull]
    exact hW
  have hPint : (interior (convexHull ℝ (Set.range P.vertices))).Nonempty := by
    rw [hPHull]
    exact hint
  have hn := three_le_of_hull_interior P hPint
  obtain ⟨o, ho⟩ := hPint
  obtain ⟨Q, hQi, hQr, hQs, hQo⟩ := exists_supporting_order P o hn hPi hPe ho
  refine ⟨W.card, Q, hn, hQi, ?_, ?_, hQs, hQo⟩
  · rw [hQr, hPr]
    exact hW
  · rw [hQr]
    exact hPHull

end MO162288Hull

#print axioms MO162288Hull.exists_strictMono_reindex
#print axioms MO162288Hull.exists_supporting_order
#print axioms MO162288Hull.finite_hull_ordered_boundary
