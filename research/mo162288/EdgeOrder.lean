/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license; see POLYGON_REFERENCE_LICENSE.
Authors: Math Lab formalization track
Extracted from MathLab/Geometry/PolygonRearrangement.lean and
MathLab/Geometry/ExtremeBlockHeadCyclicOrderProofScratch.lean at
https://github.com/SilverAsh7/p5-kernel-deficit-lean
commit e62a622ed1ff1a70f4a10a860b4088ee35ee6b68.
Only namespace and import changes for MO162288 integration by Codex.
-/
import HullSupport
noncomputable section
open Set
open scoped BigOperators
namespace MO162288Hull

def inUpperHalf (v : E) : Prop :=
  0 < v 1 ∨ (v 1 = 0 ∧ 0 ≤ v 0)

/-- Linear polar-angle comparison using the positive horizontal ray as a cut.
For nonzero vectors in the same open/closed half, the determinant tests the
counterclockwise order.  Codirected vectors compare in both directions. -/
def polarLE (u v : E) : Prop :=
  (inUpperHalf u ∧ ¬inUpperHalf v) ∨
    ((inUpperHalf u ↔ inUpperHalf v) ∧ 0 ≤ PlanarArea.det2 u v)

/-- Polar comparison after ignoring zero directed edges.  Zero edges are
boundary repetitions and carry no direction or signed area. -/
def polarLEIgnoringZero (u v : E) : Prop :=
  u = 0 ∨ v = 0 ∨ polarLE u v

structure ClosedWalk (n : ℕ) where
  /-- Directed edges in traversal order. -/
  edge : Fin n → E
  /-- The edge vectors sum to zero, exactly the endpoint-closure condition. -/
  sum_edge_eq_zero : ∑ i, edge i = 0

namespace ClosedWalk

def IsCyclicCCWEdgeSort {n : ℕ} (Q : ClosedWalk n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : ℕ, ∀ p : Fin n × Fin n, p.1 < p.2 →
    polarLEIgnoringZero
      (Q.edge (σ (((finRotate n) ^ k) p.1)))
      (Q.edge (σ (((finRotate n) ^ k) p.2)))

end ClosedWalk

theorem sum_edgeVec_eq_zero {n : ℕ} (Q : Polygon E n) :
    ∑ i, edgeVec Q i = 0 := by
  rw [show ∑ i, edgeVec Q i = (∑ i, Q (finRotate n i)) - ∑ i, Q i by
    simp only [edgeVec, Finset.sum_sub_distrib]]
  rw [Equiv.sum_comp]
  exact sub_self _

/-- Forget the base point of a polygonal walk and retain its closed directed
edge list. -/
def closedWalkOfPolygon {n : ℕ} (Q : Polygon E n) : ClosedWalk n where
  edge := edgeVec Q
  sum_edge_eq_zero := sum_edgeVec_eq_zero Q

@[simp] theorem edge_closedWalkOfPolygon {n : ℕ} (Q : Polygon E n) (i : Fin n) :
    (closedWalkOfPolygon Q).edge i = edgeVec Q i := rfl

/-- A cyclic list of at least three distinct vertices whose consecutive rays
about one center turn strictly counterclockwise, and whose displayed edges
weakly support every displayed vertex on their left, is cyclically weakly
polar-sorted.  This is the production form of the independently audited B97
radial/support edge-order bridge. -/
theorem isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
    {n : ℕ} (F : Polygon E n) (o : E)
    (hn : 3 ≤ n) (hF_injective : Function.Injective F.vertices)
    (hRadial : ∀ i : Fin n,
      0 < MO162288Hull.PlanarArea.det2 (F i - o) (F (finRotate n i) - o))
    (hSupport : ∀ i r : Fin n,
      0 ≤ MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i) (F r - F i)) :
    (MO162288Hull.closedWalkOfPolygon F).IsCyclicCCWEdgeSort
      (Equiv.refl (Fin n)) := by
  letI : NeZero n := ⟨by omega⟩
  have hNegOneEqLast : (-1 : Fin n) = ⟨n - 1, by omega⟩ := by
    apply Fin.ext
    simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hRotateNe (i : Fin n) : finRotate n i ≠ i := by
    by_cases hi : i = -1
    · subst i
      have hzero : finRotate n (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero, hNegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = n - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one i).2 hi)
  have hEdgeNe (i : Fin n) :
      MO162288Hull.edgeVec F i ≠ 0 := by
    intro he
    apply hRotateNe i
    apply hF_injective
    change F (finRotate n i) - F i = 0 at he
    exact sub_eq_zero.mp he
  have hRayNe (i : Fin n) : F i - o ≠ 0 := by
    intro hi
    have h := hRadial i
    rw [hi] at h
    simp [MO162288Hull.PlanarArea.det2] at h
  have hCenterStrict (i : Fin n) :
      0 < MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i) (o - F i) := by
    have h := hRadial i
    simp only [MO162288Hull.edgeVec,
      MO162288Hull.PlanarArea.det2, PiLp.sub_apply] at h ⊢
    linarith
  have hConsecutiveTurn (i : Fin n) :
      0 ≤ MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i)
        (MO162288Hull.edgeVec F (finRotate n i)) := by
    have h := hSupport i (finRotate n (finRotate n i))
    simp only [MO162288Hull.edgeVec,
      MO162288Hull.PlanarArea.det2, PiLp.sub_apply] at h ⊢
    linarith
  have hCoordZero {x : E} (hx0 : x 0 = 0) (hx1 : x 1 = 0) : x = 0 := by
    ext c
    fin_cases c
    · exact hx0
    · exact hx1
  have hUpperY {x : E}
      (hx : MO162288Hull.inUpperHalf x) : 0 ≤ x 1 := by
    rcases hx with hx | ⟨hx, -⟩ <;> linarith
  have hLowerY {x : E}
      (hx : ¬MO162288Hull.inUpperHalf x) : x 1 ≤ 0 := by
    by_contra h
    exact hx (Or.inl (lt_of_not_ge h))
  have hUpperX {x : E}
      (hx : MO162288Hull.inUpperHalf x) (hy : x 1 = 0) :
      0 ≤ x 0 := by
    rcases hx with hx | ⟨-, hx⟩
    · linarith
    · exact hx
  have hLowerX {x : E}
      (hx : ¬MO162288Hull.inUpperHalf x) (hy : x 1 = 0) :
      x 0 < 0 :=
    lt_of_not_ge (fun h => hx (Or.inr ⟨hy, h⟩))
  have hUpperNegIff (x : E) (hx0 : x ≠ 0) :
      MO162288Hull.inUpperHalf (-x) ↔
        ¬MO162288Hull.inUpperHalf x := by
    constructor
    · intro hnx hx
      have hxy := hUpperY hx
      have hnxy := hUpperY hnx
      have hx1 : x 1 = 0 := by
        simp only [PiLp.neg_apply] at hnxy
        linarith
      have hxx := hUpperX hx hx1
      have hnxx := hUpperX hnx (by simp [hx1])
      simp only [PiLp.neg_apply] at hnxx
      have hx0' : x 0 = 0 := by linarith
      exact hx0 (hCoordZero hx0' hx1)
    · intro hx
      have hxy := hLowerY hx
      by_cases hy : x 1 = 0
      · have hxx := hLowerX hx hy
        exact Or.inr ⟨by simp [hy], by simp only [PiLp.neg_apply]; linarith⟩
      · exact Or.inl (by
          simp only [PiLp.neg_apply]
          exact neg_pos.mpr (lt_of_le_of_ne hxy hy))
  have hUpperPosSMulIff (t : ℝ) (ht : 0 < t) (x : E) :
      MO162288Hull.inUpperHalf (t • x) ↔
        MO162288Hull.inUpperHalf x := by
    simp only [MO162288Hull.inUpperHalf,
      PiLp.smul_apply, smul_eq_mul]
    constructor
    · rintro (hy | ⟨hy, hx⟩)
      · exact Or.inl (by nlinarith)
      · exact Or.inr ⟨by
          rcases mul_eq_zero.mp hy with h | h
          · exact (ht.ne' h).elim
          · exact h, by nlinarith⟩
    · rintro (hy | ⟨hy, hx⟩)
      · exact Or.inl (mul_pos ht hy)
      · exact Or.inr ⟨by simp [hy], mul_nonneg ht.le hx⟩
  have hScalarOfDetZero (u v : E) (hu : u ≠ 0)
      (hdet : MO162288Hull.PlanarArea.det2 u v = 0) :
      ∃ t : ℝ, v = t • u := by
    by_cases hu0 : u 0 = 0
    · have hu1 : u 1 ≠ 0 := by
        intro hu1
        exact hu (hCoordZero hu0 hu1)
      refine ⟨v 1 / u 1, ?_⟩
      ext c
      fin_cases c
      · have hv0 : v 0 = 0 := by
          simp only [MO162288Hull.PlanarArea.det2, hu0, zero_mul, sub_zero] at hdet
          have huv : u 1 * v 0 = 0 := by linarith
          exact (mul_eq_zero.mp huv).resolve_left hu1
        simp [hv0, hu0]
      · change v 1 = (v 1 / u 1) * u 1
        field_simp
    · refine ⟨v 0 / u 0, ?_⟩
      ext c
      fin_cases c
      · change v 0 = (v 0 / u 0) * u 0
        field_simp
      · simp only [MO162288Hull.PlanarArea.det2] at hdet
        change v 1 = (v 0 / u 0) * u 1
        field_simp
        linarith
  have hNoSameRadialDirection (i r : Fin n) (hir : i ≠ r)
      (hsame : MO162288Hull.inUpperHalf (F i - o) ↔
        MO162288Hull.inUpperHalf (F r - o))
      (hdet : MO162288Hull.PlanarArea.det2 (F i - o) (F r - o) = 0) : False := by
    obtain ⟨t, ht⟩ := hScalarOfDetZero (F i - o) (F r - o) (hRayNe i) hdet
    have htpos : 0 < t := by
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        exact hRayNe r ht
      rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have hrewrite : F r - o = (-t) • (-(F i - o)) := by
          rw [ht]
          module
        have hnegpos : 0 < -t := neg_pos.mpr htneg
        have hrHalf :
            MO162288Hull.inUpperHalf (F r - o) ↔
              MO162288Hull.inUpperHalf (-(F i - o)) := by
          rw [hrewrite]
          exact hUpperPosSMulIff (-t) hnegpos (-(F i - o))
        have hcontra :
            MO162288Hull.inUpperHalf (F i - o) ↔
              ¬MO162288Hull.inUpperHalf (F i - o) :=
          hsame.trans (hrHalf.trans (hUpperNegIff _ (hRayNe i)))
        by_cases hiHalf : MO162288Hull.inUpperHalf (F i - o)
        · exfalso
          exact (hcontra.mp hiHalf) hiHalf
        · exfalso
          exact hiHalf (hcontra.mpr hiHalf)
      · exact htpos
    have htne : t ≠ 1 := by
      intro ht1
      apply hir
      apply hF_injective
      have hsub : F r - o = F i - o := by simpa [ht1] using ht
      simpa only [sub_add_cancel] using (congrArg (· + o) hsub).symm
    rcases lt_or_gt_of_ne htne with htlt | htgt
    · have hsupp := hSupport r i
      have hcenter := hCenterStrict r
      have hFr : F r = t • (F i - o) + o := (sub_eq_iff_eq_add).mp ht
      rw [hFr] at hsupp hcenter
      simp only [MO162288Hull.edgeVec,
        MO162288Hull.PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at hsupp hcenter
      nlinarith [mul_pos htpos (sub_pos.mpr htlt)]
    · have hsupp := hSupport i r
      have hcenter := hCenterStrict i
      have hFr : F r = t • (F i - o) + o := (sub_eq_iff_eq_add).mp ht
      rw [hFr] at hsupp
      simp only [MO162288Hull.edgeVec,
        MO162288Hull.PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at hsupp hcenter
      nlinarith [sub_pos.mpr htgt]
  have hConsecutiveCodirected (i : Fin n)
      (hdet : MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i)
        (MO162288Hull.edgeVec F (finRotate n i)) = 0) :
      ∃ t : ℝ, 0 < t ∧
        MO162288Hull.edgeVec F (finRotate n i) =
          t • MO162288Hull.edgeVec F i := by
    obtain ⟨t, ht⟩ := hScalarOfDetZero
      (MO162288Hull.edgeVec F i)
      (MO162288Hull.edgeVec F (finRotate n i))
      (hEdgeNe i) hdet
    refine ⟨t, ?_, ht⟩
    have hc := hCenterStrict (finRotate n i)
    rw [ht] at hc
    have hfactor :
        MO162288Hull.PlanarArea.det2
            (t • MO162288Hull.edgeVec F i)
            (o - F (finRotate n i)) =
          t * MO162288Hull.PlanarArea.det2
            (MO162288Hull.edgeVec F i) (o - F i) := by
      simp only [MO162288Hull.edgeVec,
        MO162288Hull.PlanarArea.det2, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [hfactor] at hc
    rcases (mul_pos_iff.mp hc) with h | h
    · exact h.1
    · exact (not_lt_of_ge (hCenterStrict i).le h.2).elim
  have hNoEdgeStrictlyBetweenConsecutive (i j : Fin n) :
      ¬(0 < MO162288Hull.PlanarArea.det2
          (MO162288Hull.edgeVec F i)
          (MO162288Hull.edgeVec F j) ∧
        0 < MO162288Hull.PlanarArea.det2
          (MO162288Hull.edgeVec F j)
          (MO162288Hull.edgeVec F (finRotate n i))) := by
    rintro ⟨hax, hxb⟩
    have hdpos : 0 < MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i)
        (MO162288Hull.edgeVec F (finRotate n i)) := by
      have hdnonneg := hConsecutiveTurn i
      refine lt_of_le_of_ne hdnonneg ?_
      intro hd
      obtain ⟨t, htpos, ht⟩ := hConsecutiveCodirected i hd.symm
      rw [ht] at hxb
      simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply,
        smul_eq_mul] at hax hxb
      nlinarith [mul_pos htpos hax]
    let a := MO162288Hull.edgeVec F i
    let b := MO162288Hull.edgeVec F (finRotate n i)
    let x := MO162288Hull.edgeVec F j
    let α : ℝ := MO162288Hull.PlanarArea.det2 x b / MO162288Hull.PlanarArea.det2 a b
    let β : ℝ := MO162288Hull.PlanarArea.det2 a x / MO162288Hull.PlanarArea.det2 a b
    have hα : 0 < α := div_pos hxb hdpos
    have hβ : 0 < β := div_pos hax hdpos
    have hxlin : x = α • a + β • b := by
      ext c
      fin_cases c
      · change x 0 = α * a 0 + β * b 0
        simp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        apply (eq_div_iff (ne_of_gt hdpos)).2
        simp only [MO162288Hull.PlanarArea.det2]
        ring
      · change x 1 = α * a 1 + β * b 1
        simp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        apply (eq_div_iff (ne_of_gt hdpos)).2
        simp only [MO162288Hull.PlanarArea.det2]
        ring
    let z := F j - F (finRotate n i)
    have haz : 0 ≤ MO162288Hull.PlanarArea.det2 a z := by
      have h := hSupport i j
      simp only [a, z, MO162288Hull.edgeVec,
        MO162288Hull.PlanarArea.det2, PiLp.sub_apply] at h ⊢
      linarith
    have hbz : 0 ≤ MO162288Hull.PlanarArea.det2 b z := by
      simpa only [b, z] using hSupport (finRotate n i) j
    have hxz : MO162288Hull.PlanarArea.det2 x z ≤ 0 := by
      have h := hSupport j (finRotate n i)
      simp only [x, z, MO162288Hull.PlanarArea.det2, PiLp.sub_apply] at h ⊢
      linarith
    have hxz_expand : MO162288Hull.PlanarArea.det2 x z =
        α * MO162288Hull.PlanarArea.det2 a z +
          β * MO162288Hull.PlanarArea.det2 b z := by
      rw [hxlin]
      simp only [MO162288Hull.PlanarArea.det2, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hαaz : 0 ≤ α * MO162288Hull.PlanarArea.det2 a z :=
      mul_nonneg hα.le haz
    have hβbz : 0 ≤ β * MO162288Hull.PlanarArea.det2 b z :=
      mul_nonneg hβ.le hbz
    have haz0 : MO162288Hull.PlanarArea.det2 a z = 0 := by
      have : α * MO162288Hull.PlanarArea.det2 a z = 0 := by
        rw [hxz_expand] at hxz
        linarith
      exact (mul_eq_zero.mp this).resolve_left hα.ne'
    have hbz0 : MO162288Hull.PlanarArea.det2 b z = 0 := by
      have : β * MO162288Hull.PlanarArea.det2 b z = 0 := by
        rw [hxz_expand] at hxz
        linarith
      exact (mul_eq_zero.mp this).resolve_left hβ.ne'
    obtain ⟨s, hzs⟩ := hScalarOfDetZero a z (by simpa only [a] using hEdgeNe i) haz0
    have hs : s = 0 := by
      have hprod : s * MO162288Hull.PlanarArea.det2 b a = 0 := by
        calc
          s * MO162288Hull.PlanarArea.det2 b a =
              MO162288Hull.PlanarArea.det2 b (s • a) := by
                simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply,
                  smul_eq_mul]
                ring
          _ = 0 := by simpa only [hzs] using hbz0
      exact (mul_eq_zero.mp hprod).resolve_right (by
        simp only [MO162288Hull.PlanarArea.det2] at hdpos ⊢
        nlinarith)
    have hz0 : z = 0 := by simp [hzs, hs]
    have hj : j = finRotate n i := by
      apply hF_injective
      exact sub_eq_zero.mp hz0
    subst j
    simp only [MO162288Hull.PlanarArea.det2] at hxb
    nlinarith
  have hUniqueStrictExit (i j : Fin n) (t : ℝ) (htpos : 0 < t)
      (hcodir : MO162288Hull.edgeVec F j =
        t • MO162288Hull.edgeVec F i)
      (hiturn : 0 < MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F i)
        (MO162288Hull.edgeVec F (finRotate n i)))
      (hjturn : 0 < MO162288Hull.PlanarArea.det2
        (MO162288Hull.edgeVec F j)
        (MO162288Hull.edgeVec F (finRotate n j))) :
      i = j := by
    let a := MO162288Hull.edgeVec F i
    let bi := MO162288Hull.edgeVec F (finRotate n i)
    let bj := MO162288Hull.edgeVec F (finRotate n j)
    let z := F j - F i
    have haz : 0 ≤ MO162288Hull.PlanarArea.det2 a z := by
      simpa only [a, z] using hSupport i j
    have htaz_nonpos : t * MO162288Hull.PlanarArea.det2 a z ≤ 0 := by
      have h := hSupport j i
      rw [hcodir] at h
      simp only [a, z, MO162288Hull.PlanarArea.det2, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul] at h ⊢
      nlinarith
    have haz_le : MO162288Hull.PlanarArea.det2 a z ≤ 0 := by
      by_contra h
      have hazpos : 0 < MO162288Hull.PlanarArea.det2 a z := lt_of_not_ge h
      exact (not_lt_of_ge htaz_nonpos) (mul_pos htpos hazpos)
    have haz0 : MO162288Hull.PlanarArea.det2 a z = 0 := le_antisymm haz_le haz
    obtain ⟨s, hzs⟩ := hScalarOfDetZero a z
      (by simpa only [a] using hEdgeNe i) haz0
    have hFj : F j = s • a + F i := (sub_eq_iff_eq_add).mp hzs
    have hFnj : F (finRotate n j) = t • a + F j := by
      apply (sub_eq_iff_eq_add).mp
      simpa only [a, MO162288Hull.edgeVec] using hcodir
    have hFni : F (finRotate n i) = a + F i := by
      apply (sub_eq_iff_eq_add).mp
      rfl
    let δ : ℝ := s + t - 1
    have hdiff : F (finRotate n j) - F (finRotate n i) = δ • a := by
      rw [hFnj, hFj, hFni]
      simp only [δ]
      module
    have hbi_a : MO162288Hull.PlanarArea.det2 bi a < 0 := by
      simp only [bi, a, MO162288Hull.PlanarArea.det2] at hiturn ⊢
      nlinarith
    have hδle : δ ≤ 0 := by
      have h := hSupport (finRotate n i) (finRotate n j)
      rw [hdiff] at h
      have hfactor : MO162288Hull.PlanarArea.det2 bi (δ • a) =
          δ * MO162288Hull.PlanarArea.det2 bi a := by
        simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at h
      exact le_of_not_gt (fun hδpos =>
        (not_lt_of_ge h) (mul_neg_of_pos_of_neg hδpos hbi_a))
    have habj : 0 < MO162288Hull.PlanarArea.det2 a bj := by
      rw [hcodir] at hjturn
      have hfactor : MO162288Hull.PlanarArea.det2 (t • a) bj =
          t * MO162288Hull.PlanarArea.det2 a bj := by
        simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at hjturn
      rcases (mul_pos_iff.mp hjturn) with h | h
      · exact h.2
      · exact (not_lt_of_ge htpos.le h.1).elim
    have hdiff' : F (finRotate n i) - F (finRotate n j) = (-δ) • a := by
      rw [← neg_sub, hdiff]
      module
    have hδge : 0 ≤ δ := by
      have h := hSupport (finRotate n j) (finRotate n i)
      rw [hdiff'] at h
      have hfactor : MO162288Hull.PlanarArea.det2 bj ((-δ) • a) =
          δ * MO162288Hull.PlanarArea.det2 a bj := by
        simp only [MO162288Hull.PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hfactor] at h
      exact le_of_not_gt (fun hδneg =>
        (not_lt_of_ge h) (mul_neg_of_neg_of_pos hδneg habj))
    have hδ : δ = 0 := le_antisymm hδle hδge
    have hv : F (finRotate n j) = F (finRotate n i) := by
      apply sub_eq_zero.mp
      rw [hdiff, hδ, zero_smul]
    apply (finRotate n).injective
    exact (hF_injective hv).symm
  let e : Fin n → E := fun i => MO162288Hull.edgeVec F i
  let bad : Fin n → Prop := fun i =>
    ¬MO162288Hull.inUpperHalf (e i) ∧
      MO162288Hull.inUpperHalf (e (finRotate n i))
  have hBadTurn (i : Fin n) (hi : bad i) :
      0 < MO162288Hull.PlanarArea.det2 (e i) (e (finRotate n i)) := by
    have hdne : 0 ≠ MO162288Hull.PlanarArea.det2 (e i) (e (finRotate n i)) := by
      intro hd
      obtain ⟨t, htpos, ht⟩ := hConsecutiveCodirected i (by simpa only [e] using hd.symm)
      have hhalf : MO162288Hull.inUpperHalf (e (finRotate n i)) ↔
          MO162288Hull.inUpperHalf (e i) := by
        rw [show e (finRotate n i) = t • e i by simpa only [e] using ht]
        exact hUpperPosSMulIff t htpos (e i)
      exact hi.1 (hhalf.mp hi.2)
    exact lt_of_le_of_ne (by simpa only [e] using hConsecutiveTurn i) hdne
  have hLowerSectorTrans (u v w : E)
      (hu : ¬MO162288Hull.inUpperHalf u)
      (hv : ¬MO162288Hull.inUpperHalf v)
      (hw : MO162288Hull.inUpperHalf w) (hw0 : w ≠ 0)
      (huw : 0 < MO162288Hull.PlanarArea.det2 u w)
      (huv : 0 < MO162288Hull.PlanarArea.det2 u v) :
      0 < MO162288Hull.PlanarArea.det2 v w := by
    have huy := hLowerY hu
    have hvy := hLowerY hv
    have hwy := hUpperY hw
    by_cases hwy0 : w 1 = 0
    · have hwx := hUpperX hw hwy0
      have hwxne : w 0 ≠ 0 := by
        intro hwx0
        exact hw0 (hCoordZero hwx0 hwy0)
      have hwxpos : 0 < w 0 := lt_of_le_of_ne hwx (Ne.symm hwxne)
      have hvyneg : v 1 < 0 := by
        refine lt_of_le_of_ne hvy ?_
        intro hvy0
        have hvx := hLowerX hv hvy0
        simp only [MO162288Hull.PlanarArea.det2, hvy0, mul_zero, sub_zero] at huv
        nlinarith [mul_nonneg_of_nonpos_of_nonpos huy hvx.le]
      simp only [MO162288Hull.PlanarArea.det2, hwy0, mul_zero, sub_zero]
      nlinarith [mul_pos (neg_pos.mpr hvyneg) hwxpos]
    · have hwypos : 0 < w 1 := lt_of_le_of_ne hwy (Ne.symm hwy0)
      by_contra h
      have hvwle : MO162288Hull.PlanarArea.det2 v w ≤ 0 := le_of_not_gt h
      have hid : v 1 * MO162288Hull.PlanarArea.det2 u w =
          w 1 * MO162288Hull.PlanarArea.det2 u v +
            u 1 * MO162288Hull.PlanarArea.det2 v w := by
        simp only [MO162288Hull.PlanarArea.det2]
        ring
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hvy huw.le,
        mul_pos hwypos huv,
        mul_nonneg_of_nonpos_of_nonpos huy hvwle]
  have hBadUnique (i j : Fin n) (hi : bad i) (hj : bad j) : i = j := by
    have hiturn := hBadTurn i hi
    have hjturn := hBadTurn j hj
    have hijle : MO162288Hull.PlanarArea.det2 (e i) (e j) ≤ 0 := by
      apply le_of_not_gt
      intro hijpos
      apply hNoEdgeStrictlyBetweenConsecutive i j
      constructor
      · simpa only [e] using hijpos
      · simpa only [e] using (hLowerSectorTrans (e i) (e j)
          (e (finRotate n i)) hi.1 hj.1 hi.2
          (by simpa only [e] using hEdgeNe (finRotate n i)) hiturn hijpos)
    have hjile : MO162288Hull.PlanarArea.det2 (e j) (e i) ≤ 0 := by
      apply le_of_not_gt
      intro hjipos
      apply hNoEdgeStrictlyBetweenConsecutive j i
      constructor
      · simpa only [e] using hjipos
      · simpa only [e] using (hLowerSectorTrans (e j) (e i)
          (e (finRotate n j)) hj.1 hi.1 hj.2
          (by simpa only [e] using hEdgeNe (finRotate n j)) hjturn hjipos)
    have hij0 : MO162288Hull.PlanarArea.det2 (e i) (e j) = 0 := by
      have hanti : MO162288Hull.PlanarArea.det2 (e j) (e i) =
          -MO162288Hull.PlanarArea.det2 (e i) (e j) := by
        simp only [MO162288Hull.PlanarArea.det2]
        ring
      rw [hanti] at hjile
      linarith
    obtain ⟨t, ht⟩ := hScalarOfDetZero (e i) (e j)
      (by simpa only [e] using hEdgeNe i) hij0
    have htpos : 0 < t := by
      have ht0 : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at ht
        have hej0 : e j ≠ 0 := by simpa only [e] using hEdgeNe j
        exact hej0 ht
      rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have hrewrite : e j = (-t) • (-(e i)) := by
          rw [ht]
          module
        have hjupper : MO162288Hull.inUpperHalf (e j) := by
          rw [hrewrite]
          apply (hUpperPosSMulIff (-t) (neg_pos.mpr htneg) (-(e i))).mpr
          exact (hUpperNegIff (e i) (by simpa only [e] using hEdgeNe i)).2 hi.1
        exact (hj.1 hjupper).elim
      · exact htpos
    exact hUniqueStrictExit i j t htpos (by simpa only [e] using ht)
      (by simpa only [e] using hiturn) (by simpa only [e] using hjturn)
  have hPolarTrans (u v w : E) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
      (hw0 : w ≠ 0)
      (huv : MO162288Hull.polarLE u v)
      (hvw : MO162288Hull.polarLE v w) :
      MO162288Hull.polarLE u w := by
    have hdetTransSame
        (huvHalf : MO162288Hull.inUpperHalf u ↔
          MO162288Hull.inUpperHalf v)
        (hvwHalf : MO162288Hull.inUpperHalf v ↔
          MO162288Hull.inUpperHalf w)
        (hdetuv : 0 ≤ MO162288Hull.PlanarArea.det2 u v)
        (hdetvw : 0 ≤ MO162288Hull.PlanarArea.det2 v w) :
        0 ≤ MO162288Hull.PlanarArea.det2 u w := by
      have hid : v 1 * MO162288Hull.PlanarArea.det2 u w =
          w 1 * MO162288Hull.PlanarArea.det2 u v +
            u 1 * MO162288Hull.PlanarArea.det2 v w := by
        simp only [MO162288Hull.PlanarArea.det2]
        ring
      rcases lt_trichotomy (v 1) 0 with hvneg | hvzero | hvpos
      · have hvHalf : ¬MO162288Hull.inUpperHalf v := by
          intro hvHalf
          exact (not_lt_of_ge (hUpperY hvHalf)) hvneg
        have huHalf : ¬MO162288Hull.inUpperHalf u :=
          fun h => hvHalf (huvHalf.mp h)
        have hwHalf : ¬MO162288Hull.inUpperHalf w :=
          fun h => hvHalf (hvwHalf.mpr h)
        have huy := hLowerY huHalf
        have hwy := hLowerY hwHalf
        nlinarith [mul_nonpos_of_nonpos_of_nonneg hwy hdetuv,
          mul_nonpos_of_nonpos_of_nonneg huy hdetvw]
      · by_cases hvHalf : MO162288Hull.inUpperHalf v
        · have huHalf : MO162288Hull.inUpperHalf u :=
            huvHalf.mpr hvHalf
          have hwHalf : MO162288Hull.inUpperHalf w :=
            hvwHalf.mp hvHalf
          have hvx := hUpperX hvHalf hvzero
          have hvxne : v 0 ≠ 0 := by
            intro h
            exact hv0 (hCoordZero h hvzero)
          have hvxpos : 0 < v 0 := lt_of_le_of_ne hvx (Ne.symm hvxne)
          have huyzero : u 1 = 0 := by
            have huy := hUpperY huHalf
            simp only [MO162288Hull.PlanarArea.det2, hvzero, mul_zero] at hdetuv
            nlinarith
          have hux := hUpperX huHalf huyzero
          have hwy := hUpperY hwHalf
          simp only [MO162288Hull.PlanarArea.det2, huyzero, zero_mul, sub_zero]
          exact mul_nonneg hux hwy
        · have huHalf : ¬MO162288Hull.inUpperHalf u :=
            fun h => hvHalf (huvHalf.mp h)
          have hwHalf : ¬MO162288Hull.inUpperHalf w :=
            fun h => hvHalf (hvwHalf.mpr h)
          have hvx := hLowerX hvHalf hvzero
          have huyzero : u 1 = 0 := by
            have huy := hLowerY huHalf
            simp only [MO162288Hull.PlanarArea.det2, hvzero, mul_zero] at hdetuv
            nlinarith
          have hux := (hLowerX huHalf huyzero).le
          have hwy := hLowerY hwHalf
          simp only [MO162288Hull.PlanarArea.det2, huyzero, zero_mul, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos hux hwy
      · have hvHalf : MO162288Hull.inUpperHalf v := Or.inl hvpos
        have huHalf : MO162288Hull.inUpperHalf u :=
          huvHalf.mpr hvHalf
        have hwHalf : MO162288Hull.inUpperHalf w :=
          hvwHalf.mp hvHalf
        have huy := hUpperY huHalf
        have hwy := hUpperY hwHalf
        nlinarith [mul_nonneg hwy hdetuv, mul_nonneg huy hdetvw]
    unfold MO162288Hull.polarLE at huv hvw ⊢
    rcases huv with ⟨hu, hnv⟩ | ⟨huvHalf, hdetuv⟩
    · rcases hvw with ⟨hv, hnw⟩ | ⟨hvwHalf, hdetvw⟩
      · exact (hnv hv).elim
      · exact Or.inl ⟨hu, fun hw => hnv (hvwHalf.mpr hw)⟩
    · rcases hvw with ⟨hv, hnw⟩ | ⟨hvwHalf, hdetvw⟩
      · exact Or.inl ⟨huvHalf.mpr hv, hnw⟩
      · exact Or.inr
          ⟨huvHalf.trans hvwHalf, hdetTransSame huvHalf hvwHalf hdetuv hdetvw⟩
  have hPolarAdjacentOfNotBad (i : Fin n) (hi : ¬bad i) :
      MO162288Hull.polarLE (e i) (e (finRotate n i)) := by
    unfold MO162288Hull.polarLE
    by_cases hui : MO162288Hull.inUpperHalf (e i)
    · by_cases hv : MO162288Hull.inUpperHalf (e (finRotate n i))
      · exact Or.inr ⟨⟨fun _ => hv, fun _ => hui⟩,
          by simpa only [e] using hConsecutiveTurn i⟩
      · exact Or.inl ⟨hui, hv⟩
    · by_cases hv : MO162288Hull.inUpperHalf (e (finRotate n i))
      · exact (hi ⟨hui, hv⟩).elim
      · exact Or.inr ⟨⟨fun h => (hui h).elim, fun h => (hv h).elim⟩,
          by simpa only [e] using hConsecutiveTurn i⟩
  let r : Fin n → Fin n → Prop := fun i j =>
    MO162288Hull.polarLE (e i) (e j)
  letI : IsTrans (Fin n) r := ⟨by
    intro i j k hij hjk
    exact hPolarTrans (e i) (e j) (e k)
      (by simpa only [e] using hEdgeNe i)
      (by simpa only [e] using hEdgeNe j)
      (by simpa only [e] using hEdgeNe k) hij hjk⟩
  have hLinearSortOfMap (f : Fin n → Fin n)
      (hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        f ⟨q + 1, hq⟩ = finRotate n (f ⟨q, by omega⟩))
      (hnobad : ∀ (q : ℕ) (hq : q + 1 < n), ¬bad (f ⟨q, by omega⟩)) :
      ∀ p : Fin n × Fin n, p.1 < p.2 → r (f p.1) (f p.2) := by
    have hchain : (List.ofFn f).IsChain r := by
      rw [List.isChain_ofFn]
      intro q hq
      rw [hstep q hq]
      exact hPolarAdjacentOfNotBad _ (hnobad q hq)
    have hpw : (List.ofFn f).Pairwise r :=
      List.isChain_iff_pairwise.mp hchain
    rw [List.pairwise_ofFn] at hpw
    rintro ⟨p, q⟩ hpq
    exact hpw hpq
  by_cases hcut : ∃ i : Fin n, bad i
  · obtain ⟨i, hi⟩ := hcut
    let s : Fin n := finRotate n i
    let f : Fin n → Fin n := finCycle s
    have hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        f ⟨q + 1, hq⟩ = finRotate n (f ⟨q, by omega⟩) := by
      intro q hq
      change (⟨q + 1, hq⟩ : Fin n) + s =
        finRotate n ((⟨q, by omega⟩ : Fin n) + s)
      rw [finRotate_apply]
      have hsucc : (⟨q + 1, hq⟩ : Fin n) =
          (⟨q, by omega⟩ : Fin n) + 1 := by
        apply Fin.ext
        simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt hq]
      rw [hsucc]
      abel
    have hnobad : ∀ (q : ℕ) (hq : q + 1 < n),
        ¬bad (f ⟨q, by omega⟩) := by
      intro q hq hqbad
      have heq : f ⟨q, by omega⟩ = i := hBadUnique _ _ hqbad hi
      have hs : s = i + 1 := by
        simp only [s, finRotate_apply]
      have hcalc : ((⟨q, by omega⟩ : Fin n) + 1) + i = i := by
        calc
          ((⟨q, by omega⟩ : Fin n) + 1) + i =
              (⟨q, by omega⟩ : Fin n) + (i + 1) := by abel
          _ = (⟨q, by omega⟩ : Fin n) + s := by rw [← hs]
          _ = f ⟨q, by omega⟩ := rfl
          _ = i := heq
      have hzero : (⟨q, by omega⟩ : Fin n) + 1 = 0 := by
        apply add_right_cancel (b := i)
        simpa using hcalc
      have hval := congrArg Fin.val hzero
      simp only [Fin.add_def, Fin.val_mk, Fin.val_one, Fin.val_zero] at hval
      have hone : (1 : Fin n).val = 1 := by
        change 1 % n = 1
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [hone, Nat.mod_eq_of_lt hq] at hval
      omega
    have hlin := hLinearSortOfMap f hstep hnobad
    have hfPow (p : Fin n) : ((finRotate n) ^ s.val) p = f p := by
      change ((finRotate n)^[s.val]) p = f p
      rw [← finCycle_eq_finRotate_iterate]
    refine ⟨s.val, ?_⟩
    intro p hp
    simp only [Equiv.refl_apply]
    unfold MO162288Hull.polarLEIgnoringZero
    right
    right
    rw [hfPow p.1, hfPow p.2]
    exact hlin p hp
  · have hstep : ∀ (q : ℕ) (hq : q + 1 < n),
        (⟨q + 1, hq⟩ : Fin n) = finRotate n ⟨q, by omega⟩ := by
      intro q hq
      apply Fin.ext
      simp [finRotate_apply, Fin.add_def, Nat.mod_eq_of_lt hq]
    have hnobad : ∀ (q : ℕ) (hq : q + 1 < n),
        ¬bad ((fun x : Fin n => x) ⟨q, by omega⟩) := by
      intro q hq
      exact fun h => hcut ⟨⟨q, by omega⟩, h⟩
    have hlin := hLinearSortOfMap (fun x : Fin n => x) hstep hnobad
    refine ⟨0, ?_⟩
    intro p hp
    simp only [pow_zero, Equiv.Perm.one_apply, Equiv.refl_apply]
    unfold MO162288Hull.polarLEIgnoringZero
    exact Or.inr (Or.inr (hlin p hp))

theorem strictRadial_of_support_of_interior {m : ℕ} (P : Polygon E m) (o : E)
    (hcard : 3 ≤ m) (hPInjective : Function.Injective P.vertices)
    (hPInterior : o ∈ interior (convexHull ℝ (Set.range P.vertices)))
    (hSupportP : ∀ i r : Fin m,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)) :
    ∀ i : Fin m,
      0 < PlanarArea.det2 (P i - o) (P (finRotate m i) - o) := by
  letI : NeZero m := ⟨by omega⟩
  have hPnext_ne (i : Fin m) : finRotate m i ≠ i := by
    have hnegOneEqLast : (-1 : Fin m) = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m)]
    by_cases hi : i = -1
    · subst i
      have hzero : finRotate m (-1) = 0 := by
        rw [finRotate_apply]
        simp
      rw [hzero, hnegOneEqLast]
      intro h
      have hv := congrArg Fin.val h
      change 0 = m - 1 at hv
      omega
    · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one i).2 hi)
  intro i
  let e : E := edgeVec P i
  let N : E := !₂[e 1, -e 0]
  let g : StrongDual ℝ E := innerSL ℝ N
  have hedge_ne : e ≠ 0 := by
    dsimp only [e, edgeVec]
    apply sub_ne_zero.mpr
    intro hEq
    exact hPnext_ne i (hPInjective hEq)
  have hNne : N ≠ 0 := by
    intro h
    have h0 := congrArg (fun z : E => z 0) h
    have h1 := congrArg (fun z : E => z 1) h
    simp only [N, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, neg_eq_zero] at h0 h1
    apply hedge_ne
    ext q
    fin_cases q
    · exact neg_eq_zero.mp h1
    · exact h0
  have hg (x : E) : g x = PlanarArea.det2 x e := by
    dsimp only [g]
    simp only [innerSL_apply_apply]
    simp only [N, PlanarArea.det2, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, Real.inner_apply]
    ring
  have hvertexSide (r : Fin m) : g (P r) ≤ g (P i) := by
    have hs := hSupportP i r
    rw [hg, hg]
    dsimp only [e, edgeVec] at hs ⊢
    simp only [PlanarArea.det2, PiLp.sub_apply] at hs ⊢
    nlinarith
  have hside (x : E) (hx : x ∈ convexHull ℝ (Set.range P.vertices)) :
      g x ≤ g (P i) := by
    have hsubset : Set.range P.vertices ⊆ {y | g y ≤ g (P i)} := by
      rintro y ⟨r, rfl⟩
      exact hvertexSide r
    have hhalfspace : Convex ℝ {y : E | g y ≤ g (P i)} :=
      convex_halfSpace_le (.mk g.map_add g.map_smul) _
    exact (convexHull_min hsubset hhalfspace) hx
  have hstrict : g o < g (P i) := by
    have hoi := hside o (interior_subset hPInterior)
    apply lt_of_le_of_ne hoi
    intro heq
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp isOpen_interior o hPInterior
    have hNnorm : 0 < ‖N‖ := norm_pos_iff.mpr hNne
    let t : ℝ := ε / (2 * ‖N‖)
    have ht : 0 < t := by
      dsimp only [t]
      positivity
    let y : E := o + t • N
    have hyball : y ∈ Metric.ball o ε := by
      rw [Metric.mem_ball]
      change dist (o + t • N) o < ε
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
      dsimp only [t]
      field_simp
      nlinarith
    have hyHull : y ∈ convexHull ℝ (Set.range P.vertices) :=
      interior_subset (hball hyball)
    have hySide := hside y hyHull
    have hgNpos : 0 < g N := by
      dsimp only [g]
      rw [innerSL_apply_apply]
      exact real_inner_self_pos.mpr hNne
    have hgy : g y = g o + t * g N := by
      dsimp only [y]
      simp only [map_add, map_smul]
      rfl
    rw [hgy] at hySide
    nlinarith
  have hdetPE : 0 < PlanarArea.det2 (P i - o) e := by
    rw [hg, hg] at hstrict
    simp only [PlanarArea.det2, PiLp.sub_apply] at hstrict ⊢
    nlinarith
  have heq :
      PlanarArea.det2 (P i - o) (P (finRotate m i) - o) =
        PlanarArea.det2 (P i - o) e := by
    dsimp only [e, edgeVec]
    simp only [PlanarArea.det2, PiLp.sub_apply]
    ring
  rw [heq]
  exact hdetPE

#print axioms isCyclicCCWEdgeSort_refl_of_injective_strictRadial_support
end MO162288Hull
