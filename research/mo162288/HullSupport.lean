/-
Copyright (c) 2026 Math Lab. All rights reserved.
Released under Apache 2.0 license; see POLYGON_REFERENCE_LICENSE.
Authors: Math Lab formalization track

Extracted and namespaced for MO162288 by Codex for AmitPinchasi.
Upstream: https://github.com/SilverAsh7/p5-kernel-deficit-lean
Pinned commit: e62a622ed1ff1a70f4a10a860b4088ee35ee6b68
Sources: B91Scratch.lean, PolygonHullRadialSpokeScratch.lean,
ExtremeRadialArgInjectiveScratch.lean, PlanarArea.lean,
PolygonRearrangement.lean.

Only the standalone finite convex-hull support proofs are extracted.
Their mathematical content and authorship remain upstream's.
No MO162288 solution theorem is asserted here.
-/
import Mathlib

noncomputable section
open Set
namespace MO162288Hull

abbrev E := EuclideanSpace ℝ (Fin 2)
namespace PlanarArea
def det2 (u v : E) : ℝ := u 0 * v 1 - u 1 * v 0
end PlanarArea
def edgeVec {n : ℕ} (Q : Polygon E n) (i : Fin n) : E :=
  Q (finRotate n i) - Q i

theorem ray_parameter_le_one_of_extreme {K : Set E} {o p : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K) (hop : o ≠ p)
    {t : ℝ} (ht : 0 < t) (hmem : o + t • (p - o) ∈ K) :
    t ≤ 1 := by
  by_contra hnot
  have ht1 : 1 < t := lt_of_not_ge hnot
  let y : E := o + t • (p - o)
  have hpOpen : p ∈ openSegment ℝ o y := by
    refine ⟨1 - t⁻¹, t⁻¹, ?_, ?_, ?_, ?_⟩
    · have hinv : t⁻¹ < 1 := (inv_lt_one₀ ht).2 ht1
      linarith
    · positivity
    · ring
    · dsimp only [y]
      rw [smul_add, smul_smul]
      rw [inv_mul_cancel₀ (ne_of_gt ht)]
      module
  have hoEq : o = p := hp.2 ho hmem hpOpen
  exact hop hoEq

/-- Strict form of `ray_parameter_le_one_of_extreme`: every point strictly
beyond an extreme point on the ray from `o` lies outside the set. -/
theorem ray_beyond_extreme_not_mem {K : Set E} {o p : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K) (hop : o ≠ p)
    {t : ℝ} (ht : 1 < t) :
    o + t • (p - o) ∉ K := by
  intro hmem
  have := ray_parameter_le_one_of_extreme ho hp hop (t := t)
    (lt_trans zero_lt_one ht) hmem
  linarith

/-- Positive radial directions from an interior/base point to distinct
extreme points are distinct.  The proof uses only that the base point and
both extreme points belong to the same set. -/
theorem extreme_eq_of_positive_smul_sub_eq_smul_sub {K : Set E} {o p q : E}
    (ho : o ∈ K) (hp : p ∈ extremePoints ℝ K)
    (hq : q ∈ extremePoints ℝ K) (hop : o ≠ p) (hoq : o ≠ q)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (heq : t • (p - o) = s • (q - o)) :
    p = q := by
  rcases lt_trichotomy t s with hts | hts | hst
  · have hratio : 1 < s / t := (one_lt_div ht).2 hts
    have hpRay : p = o + (s / t) • (q - o) := by
      have hscaled : p - o = (s / t) • (q - o) := by
        calc
          p - o = t⁻¹ • (t • (p - o)) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
          _ = t⁻¹ • (s • (q - o)) := by rw [heq]
          _ = (s / t) • (q - o) := by
            rw [smul_smul]
            congr 1
            field_simp
      rw [← hscaled]
      module
    exact False.elim
      ((ray_beyond_extreme_not_mem ho hq hoq hratio) (hpRay ▸ hp.1))
  · have hsub : p - o = q - o := by
      have heq' : t • (p - o) = t • (q - o) := by
        simpa only [hts] using heq
      have hcancel := congrArg (fun z : E => t⁻¹ • z) heq'
      simpa only [smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
        using hcancel
    exact sub_left_injective hsub
  · have hratio : 1 < t / s := (one_lt_div hs).2 hst
    have hqRay : q = o + (t / s) • (p - o) := by
      have hscaled : q - o = (t / s) • (p - o) := by
        calc
          q - o = s⁻¹ • (s • (q - o)) := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs), one_smul]
          _ = s⁻¹ • (t • (p - o)) := by rw [heq]
          _ = (t / s) • (p - o) := by
            rw [smul_smul]
            congr 1
            field_simp
      rw [← hscaled]
      module
    exact False.elim
      ((ray_beyond_extreme_not_mem ho hp hop hratio) (hqRay ▸ hq.1))

def planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- Polar argument is injective on an injectively indexed family of extreme
points viewed from a point of their convex set. -/
theorem radialArg_injective_of_extreme {m : ℕ} {K : Set E}
    (P : Polygon E m) (o : E) (ho : o ∈ K)
    (hExtreme : ∀ i : Fin m, P i ∈ extremePoints ℝ K)
    (hoVertex : ∀ i : Fin m, o ≠ P i)
    (hPInjective : Function.Injective P.vertices) :
    Function.Injective (fun i : Fin m =>
      Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))) := by
  let ray : Fin m → E := fun i => P i - o
  have hray_ne (i : Fin m) : ray i ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (hoVertex i))
  let direction : Fin m → Circle := fun i =>
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  have hdirection : Function.Injective direction := by
    intro i j hij
    have hnormalize : NormedSpace.normalize (ray i) =
        NormedSpace.normalize (ray j) := by
      apply planeComplex.injective
      exact congrArg Subtype.val hij
    have hscaled : ‖ray i‖⁻¹ • ray i = ‖ray j‖⁻¹ • ray j := by
      simpa only [NormedSpace.normalize] using hnormalize
    have hvertex : P i = P j := by
      apply extreme_eq_of_positive_smul_sub_eq_smul_sub
        ho (hExtreme i) (hExtreme j) (hoVertex i) (hoVertex j)
        (inv_pos.mpr (norm_pos_iff.mpr (hray_ne i)))
        (inv_pos.mpr (norm_pos_iff.mpr (hray_ne j)))
      simpa only [ray] using hscaled
    exact hPInjective hvertex
  intro i j hij
  apply hdirection
  apply Circle.argEquiv.injective
  apply Subtype.ext
  change Complex.arg ((direction i : Circle) : ℂ) =
    Complex.arg ((direction j : Circle) : ℂ)
  simpa only [direction, ray] using hij

def ExtremeOneTurnChordSupportStatement : Prop :=
  ∀ {m : ℕ} (P : Polygon E m) (o : E),
    3 ≤ m →
    Function.Injective P.vertices →
    Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) →
    o ∈ interior (convexHull ℝ (Set.range P.vertices)) →
    (let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
        Complex.orthonormalBasisOneI.repr.symm
      let radialArg : Fin m → ℝ := fun i =>
        Complex.arg (planeComplex (NormedSpace.normalize (P i - o)))
      ∃ cut : ℕ, ∀ p q : Fin m, p < q →
        radialArg (((finRotate m) ^ cut) p) <
          radialArg (((finRotate m) ^ cut) q)) →
    ∀ i r : Fin m,
      0 ≤ PlanarArea.det2 (edgeVec P i) (P r - P i)

theorem extremeOneTurn_chordSupport :
    ExtremeOneTurnChordSupportStatement := by
  classical
  rw [ExtremeOneTurnChordSupportStatement]
  intro m P o hm hP_injective hExtremeRange hoKint hOneTurn
  let K : Set E := convexHull ℝ (Set.range P.vertices)
  let ray : Fin m → E := fun i => P i - o
  have hvertexK (i : Fin m) : P i ∈ K := by
    dsimp only [K]
    exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hvertexExtreme (i : Fin m) : P i ∈ extremePoints ℝ K := by
    dsimp only [K]
    rw [← hExtremeRange]
    exact ⟨i, rfl⟩
  have hray_ne (i : Fin m) : ray i ≠ 0 := by
    intro hi
    have hio : P i = o := sub_eq_zero.mp hi
    have hdisj := disjoint_interior_extremePoints K
    exact Set.disjoint_left.mp hdisj (hio ▸ hoKint) (hvertexExtreme i)
  let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  let direction (i : Fin m) : Circle :=
    ⟨planeComplex (NormedSpace.normalize (ray i)), by
      change planeComplex (NormedSpace.normalize (ray i)) ∈
        Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact NormedSpace.norm_normalize (hray_ne i)⟩
  let rayArg : Fin m → ℝ := fun i =>
    Complex.arg (((direction i : Circle) : ℂ))
  have hOneTurn' : ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      rayArg (((finRotate m) ^ cut) p) <
        rayArg (((finRotate m) ^ cut) q) := by
    simpa only [rayArg, direction, ray, planeComplex] using hOneTurn
  obtain ⟨cut, horder⟩ := hOneTurn'
  have hrayArg_injective : Function.Injective rayArg := by
    intro i j hij
    let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ cut
    let p : Fin m := ρ.symm i
    let q : Fin m := ρ.symm j
    have hpmap : ρ p = i := ρ.apply_symm_apply i
    have hqmap : ρ q = j := ρ.apply_symm_apply j
    by_contra hijIndex
    have hpq : p ≠ q := by
      intro hpq
      apply hijIndex
      rw [← hpmap, ← hqmap, hpq]
    rcases lt_or_gt_of_ne hpq with hpq | hqp
    · have hlt := horder p q hpq
      rw [show ((finRotate m) ^ cut) p = i by exact hpmap,
        show ((finRotate m) ^ cut) q = j by exact hqmap] at hlt
      exact (ne_of_lt hlt) hij
    · have hlt := horder q p hqp
      rw [show ((finRotate m) ^ cut) q = j by exact hqmap,
        show ((finRotate m) ^ cut) p = i by exact hpmap] at hlt
      exact (ne_of_gt hlt) hij
  have hdirection_injective : Function.Injective direction := by
    intro i j hij
    apply hrayArg_injective
    exact congrArg (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) hij
  have hplaneComplex_det (u v : E) :
      PlanarArea.det2 u v =
        (star (planeComplex u) * planeComplex v).im := by
    dsimp only [planeComplex]
    rw [Complex.orthonormalBasisOneI_repr_symm_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply]
    simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
    ring
  have hconj_mul_angleDiff (a b : Circle) :
      star (a : ℂ) * (b : ℂ) =
        ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
    have hab := congrArg Subtype.val
      (Circle.exp_angleDiff_mul (x := a) (y := b))
    rw [← hab]
    calc
      star (a : ℂ) *
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
          (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
            (star (a : ℂ) * (a : ℂ))) := by ring
      _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
        norm_num
  have hdet_direction (i j : Fin m) :
      PlanarArea.det2 (NormedSpace.normalize (ray i))
          (NormedSpace.normalize (ray j)) =
        Real.sin (Circle.angleDiff (direction i) (direction j)) := by
    rw [hplaneComplex_det]
    change
      (star (((direction i : Circle) : ℂ)) *
        (((direction j : Circle) : ℂ))).im = _
    rw [hconj_mul_angleDiff]
    simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
      add_zero, mul_one]
  have hdet_scale_left (r x : E) :
      PlanarArea.det2 r x =
        ‖r‖ * PlanarArea.det2 (NormedSpace.normalize r) x := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdet_scale_right (x r : E) :
      PlanarArea.det2 x r =
        ‖r‖ * PlanarArea.det2 x (NormedSpace.normalize r) := by
    conv_lhs => rw [← NormedSpace.norm_smul_normalize r]
    simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcard : 3 ≤ m := hm
  have hinjective : Function.Injective P.vertices := hP_injective
  have hextreme : Set.range P.vertices =
      extremePoints ℝ (convexHull ℝ (Set.range P.vertices)) :=
    hExtremeRange
  have hinterior :
      o ∈ interior (convexHull ℝ (Set.range P.vertices)) := hoKint
  have honeTurn :=
    hOneTurn
  have hAngular :
      ∀ i : Fin m,
        0 < PlanarArea.det2 (P i - o) (P (finRotate m i) - o) ∧
        ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
          ¬(0 < PlanarArea.det2 (P i - o) (P k - o) ∧
            0 < PlanarArea.det2 (P k - o)
              (P (finRotate m i) - o)) := by
    classical
    letI : NeZero m := ⟨by omega⟩
    let K : Set E := convexHull ℝ (Set.range P.vertices)
    let ray : Fin m → E := fun i => P i - o
    have hray_ne (i : Fin m) : ray i ≠ 0 := by
      intro hi
      have hPi : P i = o := sub_eq_zero.mp hi
      have hiExtreme : P i ∈ extremePoints ℝ K := by
        dsimp only [K]
        rw [← hextreme]
        exact ⟨i, rfl⟩
      have hoExtreme : o ∈ extremePoints ℝ K := hPi ▸ hiExtreme
      exact Set.disjoint_left.mp (disjoint_interior_extremePoints K)
        hinterior hoExtreme
    let planeComplex : E ≃ₗᵢ[ℝ] ℂ :=
      Complex.orthonormalBasisOneI.repr.symm
    let direction (i : Fin m) : Circle :=
      ⟨planeComplex (NormedSpace.normalize (ray i)), by
        change planeComplex (NormedSpace.normalize (ray i)) ∈
          Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact NormedSpace.norm_normalize (hray_ne i)⟩
    let radialArg : Fin m → ℝ := fun i =>
      Complex.arg ((direction i : Circle) : ℂ)
    change ∃ cut : ℕ, ∀ p q : Fin m, p < q →
      radialArg (((finRotate m) ^ cut) p) <
        radialArg (((finRotate m) ^ cut) q) at honeTurn
    obtain ⟨cut, hordered⟩ := honeTurn
    let ρ : Equiv.Perm (Fin m) := (finRotate m) ^ cut
    have harg_strict : StrictMono (fun p : Fin m => radialArg (ρ p)) := by
      intro p q hpq
      exact hordered p q hpq
    have hdir_rot_injective :
        Function.Injective (fun p : Fin m => direction (ρ p)) := by
      intro p q hpq
      apply harg_strict.injective
      exact congrArg (fun z : Circle => Complex.arg ((z : Circle) : ℂ)) hpq
    have hrotate_comm (p : Fin m) :
        ρ (finRotate m p) = finRotate m (ρ p) := by
      dsimp only [ρ]
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
        (Commute.self_pow (finRotate m) cut).eq]
    have hnegOneEqLast : (-1 : Fin m) = ⟨m - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.val_neg', Nat.mod_eq_of_lt (by omega : 1 < m)]
    have hrotate_ne (p : Fin m) : finRotate m p ≠ p := by
      by_cases hp : p = -1
      · subst p
        have hzero : finRotate m (-1) = 0 := by
          rw [finRotate_apply]
          simp
        rw [hzero, hnegOneEqLast]
        intro h
        have hv := congrArg Fin.val h
        change 0 = m - 1 at hv
        omega
      · exact ne_of_gt ((lt_finRotate_iff_ne_neg_one p).2 hp)
    have hplaneComplex_det (u v : E) :
        PlanarArea.det2 u v =
          (star (planeComplex u) * planeComplex v).im := by
      dsimp only [planeComplex]
      rw [Complex.orthonormalBasisOneI_repr_symm_apply,
        Complex.orthonormalBasisOneI_repr_symm_apply]
      simp only [PlanarArea.det2, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, add_zero, zero_add, neg_mul]
      ring
    have hconj_mul_angleDiff (a b : Circle) :
        star (a : ℂ) * (b : ℂ) =
          ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
      have hab := congrArg Subtype.val
        (Circle.exp_angleDiff_mul (x := a) (y := b))
      rw [← hab]
      calc
        star (a : ℂ) *
            (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) * (a : ℂ)) =
            (((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) *
              (star (a : ℂ) * (a : ℂ))) := by ring
        _ = ((Circle.exp (Circle.angleDiff a b) : Circle) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]
          norm_num
    have hdet_direction (i j : Fin m) :
        PlanarArea.det2 (NormedSpace.normalize (ray i))
            (NormedSpace.normalize (ray j)) =
          Real.sin (Circle.angleDiff (direction i) (direction j)) := by
      rw [hplaneComplex_det]
      change
        (star (((direction i : Circle) : ℂ)) *
          (((direction j : Circle) : ℂ))).im = _
      rw [hconj_mul_angleDiff]
      simp only [Circle.coe_exp, Complex.exp_mul_I, Complex.add_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im, Complex.sin_ofReal_re, zero_mul, zero_add,
        add_zero, mul_one]
    have hdet_ray (i j : Fin m) :
        PlanarArea.det2 (ray i) (ray j) =
          (‖ray i‖ * ‖ray j‖) *
            Real.sin (Circle.angleDiff (direction i) (direction j)) := by
      conv_lhs =>
        rw [← NormedSpace.norm_smul_normalize (ray i),
          ← NormedSpace.norm_smul_normalize (ray j)]
      rw [show PlanarArea.det2 (‖ray i‖ • NormedSpace.normalize (ray i))
            (‖ray j‖ • NormedSpace.normalize (ray j)) =
          (‖ray i‖ * ‖ray j‖) *
            PlanarArea.det2 (NormedSpace.normalize (ray i))
              (NormedSpace.normalize (ray j)) by
        simp only [PlanarArea.det2, PiLp.smul_apply, smul_eq_mul]
        ring]
      rw [hdet_direction]
    have hangle_lt_pi_of_det_pos (i j : Fin m)
        (hij : 0 < PlanarArea.det2 (ray i) (ray j)) :
        Circle.angleDiff (direction i) (direction j) < Real.pi := by
      have hnorms : 0 < ‖ray i‖ * ‖ray j‖ :=
        mul_pos (norm_pos_iff.mpr (hray_ne i))
          (norm_pos_iff.mpr (hray_ne j))
      have hmul : 0 < (‖ray i‖ * ‖ray j‖) *
          Real.sin (Circle.angleDiff (direction i) (direction j)) := by
        rwa [← hdet_ray]
      have hsin : 0 < Real.sin
          (Circle.angleDiff (direction i) (direction j)) := by
        rcases (mul_pos_iff.mp hmul) with hpos | hneg
        · exact hpos.2
        · exact (not_lt_of_ge hnorms.le hneg.1).elim
      have hlt2pi := Circle.angleDiff_lt_two_pi (direction i) (direction j)
      by_contra hpi
      have hnonpos : Real.sin
          (Circle.angleDiff (direction i) (direction j)) ≤ 0 := by
        have hsub_nonpos :
            Circle.angleDiff (direction i) (direction j) -
                2 * Real.pi ≤ 0 := by linarith
        have hnegpi_le :
            -Real.pi ≤ Circle.angleDiff (direction i) (direction j) -
              2 * Real.pi := by linarith [Real.pi_pos]
        rw [← Real.sin_periodic.sub_eq]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le hsub_nonpos hnegpi_le
      exact (not_lt_of_ge hnonpos) hsin
    have hno_closed_halfplane (v : E) (hv : v ≠ 0)
        (hside : ∀ r : Fin m, 0 ≤ PlanarArea.det2 v (ray r)) : False := by
      let g : E →L[ℝ] ℝ :=
        v 0 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1) -
          v 1 • (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)
      have hg_apply (x : E) : g x = PlanarArea.det2 v x := by
        simp [g, PlanarArea.det2]
      have hg_ne : g ≠ 0 := by
        intro hg
        have h0 := congrArg
          (fun f : E →L[ℝ] ℝ => f (!₂[(1 : ℝ), 0])) hg
        have h1 := congrArg
          (fun f : E →L[ℝ] ℝ => f (!₂[(0 : ℝ), 1])) hg
        have hv0 : v 0 = 0 := by simpa [g] using h1
        have hv1neg : -v 1 = 0 := by simpa [g] using h0
        have hv1 : v 1 = 0 := neg_eq_zero.mp hv1neg
        apply hv
        ext c
        fin_cases c
        · exact hv0
        · exact hv1
      have hgenerators : Set.range P.vertices ⊆ {x | g o ≤ g x} := by
        rintro x ⟨r, rfl⟩
        change g o ≤ g (P r)
        rw [← sub_nonneg, ← g.map_sub, hg_apply]
        exact hside r
      have hKside : K ⊆ {x | g o ≤ g x} := by
        dsimp only [K]
        exact convexHull_min hgenerators
          (convex_halfSpace_ge g.isLinear (g o))
      have hopen : IsOpen (g '' interior K) :=
        g.isOpenMap_of_ne_zero hg_ne _ isOpen_interior
      have himageSubset : g '' interior K ⊆ Set.Ici (g o) := by
        rintro y ⟨x, hx, rfl⟩
        exact hKside (interior_subset hx)
      have hgoImage : g o ∈ g '' interior K := ⟨o, hinterior, rfl⟩
      have hgoInterior : g o ∈ interior (Set.Ici (g o)) :=
        interior_maximal himageSubset hopen hgoImage
      rw [interior_Ici, Set.mem_Ioi] at hgoInterior
      exact (lt_irrefl _ hgoInterior)
    let a : Fin m → ℝ := fun p => radialArg (ρ p)
    have ha_strict : StrictMono a := harg_strict
    have ha_mono : Monotone a := ha_strict.monotone
    have hangleDiff_eq (p q : Fin m) :
        Circle.angleDiff (direction (ρ p)) (direction (ρ q)) =
          if a p ≤ a q then a q - a p else 2 * Real.pi + a q - a p := by
      rfl
    have hdir_adj_ne (p : Fin m) :
        direction (ρ p) ≠ direction (ρ (finRotate m p)) := by
      intro hp
      have hpidx : p = finRotate m p := hdir_rot_injective hp
      exact hrotate_ne p hpidx.symm
    have honeval : ((1 : Fin m) : ℕ) = 1 := by
      change 1 % m = 1
      rw [Nat.mod_eq_of_lt (by omega)]
    have hrotate_val_of_ne_neg_one (p : Fin m) (hp : p ≠ -1) :
        ((finRotate m p : Fin m) : ℕ) = (p : ℕ) + 1 := by
      have hpval_ne : (p : ℕ) ≠ m - 1 := by
        intro hpval
        apply hp
        rw [hnegOneEqLast]
        exact Fin.ext hpval
      have hpnext : (p : ℕ) + 1 < m := by omega
      rw [finRotate_apply]
      simp only [Fin.add_def, Fin.val_mk]
      rw [honeval, Nat.mod_eq_of_lt hpnext]
    have hgap_rot (p : Fin m) :
        0 < Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) ∧
          Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) < Real.pi := by
      constructor
      · exact Circle.angleDiff_pos (hdir_adj_ne p)
      · by_contra hgap
        have hgap_ge : Real.pi ≤ Circle.angleDiff (direction (ρ p))
            (direction (ρ (finRotate m p))) := le_of_not_gt hgap
        have hcomplement_le :
            Circle.angleDiff (direction (ρ (finRotate m p)))
                (direction (ρ p)) ≤ Real.pi := by
          have hsum := Circle.angleDiff_add_angleDiff (hdir_adj_ne p)
          linarith
        apply hno_closed_halfplane
          (ray (ρ (finRotate m p))) (hray_ne (ρ (finRotate m p)))
        intro r
        let q : Fin m := ρ.symm r
        have hrho : ρ q = r := ρ.apply_symm_apply r
        rw [← hrho]
        have hangle_le :
            Circle.angleDiff (direction (ρ (finRotate m p)))
                (direction (ρ q)) ≤ Real.pi := by
          apply le_trans _ hcomplement_le
          by_cases hp : p = -1
          · have hs0 : finRotate m p = 0 := by
              rw [hp, finRotate_apply]
              simp
            have hsq : a (finRotate m p) ≤ a q := by
              rw [hs0]
              exact ha_mono (Fin.zero_le q)
            have hqp : a q ≤ a p := by
              have hqLast : q ≤ (-1 : Fin m) := by
                rw [hnegOneEqLast]
                change (q : ℕ) ≤ m - 1
                omega
              rw [hp]
              exact ha_mono hqLast
            have hsp : a (finRotate m p) ≤ a p := hsq.trans hqp
            rw [hangleDiff_eq, if_pos hsq, hangleDiff_eq, if_pos hsp]
            linarith
          · have hps : p < finRotate m p :=
              (lt_finRotate_iff_ne_neg_one p).2 hp
            have haps : a p < a (finRotate m p) := ha_strict hps
            by_cases hqp : q ≤ p
            · have haq : a q ≤ a p := ha_mono hqp
              have haqs : a q < a (finRotate m p) := haq.trans_lt haps
              rw [hangleDiff_eq, if_neg (not_le.mpr haqs),
                hangleDiff_eq, if_neg (not_le.mpr haps)]
              linarith
            · have hpq : (p : ℕ) < (q : ℕ) := by
                exact_mod_cast lt_of_not_ge hqp
              have hsval := hrotate_val_of_ne_neg_one p hp
              have hsq : finRotate m p ≤ q := by
                change ((finRotate m p : Fin m) : ℕ) ≤ (q : ℕ)
                omega
              have hasq : a (finRotate m p) ≤ a q := ha_mono hsq
              have haqpi := Complex.arg_le_pi
                (((direction (ρ q) : Circle) : ℂ))
              have hapneg := Complex.neg_pi_lt_arg
                (((direction (ρ p) : Circle) : ℂ))
              change a q ≤ Real.pi at haqpi
              change -Real.pi < a p at hapneg
              rw [hangleDiff_eq, if_pos hasq,
                hangleDiff_eq, if_neg (not_le.mpr haps)]
              linarith
        rw [hdet_ray]
        exact mul_nonneg
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (Real.sin_nonneg_of_nonneg_of_le_pi
            (Circle.angleDiff_nonneg _ _) hangle_le)
    have hdet_pos_rot (p : Fin m) :
        0 < PlanarArea.det2 (ray (ρ p))
          (ray (ρ (finRotate m p))) := by
      rw [hdet_ray]
      exact mul_pos
        (mul_pos (norm_pos_iff.mpr (hray_ne (ρ p)))
          (norm_pos_iff.mpr (hray_ne (ρ (finRotate m p)))))
        (Real.sin_pos_of_pos_of_lt_pi (hgap_rot p).1 (hgap_rot p).2)
    have hno_third_rot (p k : Fin m) (hkp : k ≠ p)
        (hks : k ≠ finRotate m p) :
        ¬(0 < PlanarArea.det2 (ray (ρ p)) (ray (ρ k)) ∧
          0 < PlanarArea.det2 (ray (ρ k))
            (ray (ρ (finRotate m p)))) := by
      rintro ⟨hpk, hksDet⟩
      have hpk_lt_pi := hangle_lt_pi_of_det_pos (ρ p) (ρ k) hpk
      have hks_lt_pi :=
        hangle_lt_pi_of_det_pos (ρ k) (ρ (finRotate m p)) hksDet
      by_cases hp : p = -1
      · have hs0 : finRotate m p = 0 := by
          rw [hp, finRotate_apply]
          simp
        have hzero_lt_k : (0 : Fin m) < k := by
          apply lt_of_le_of_ne (Fin.zero_le k)
          intro hk0
          apply hks
          rw [hs0, hk0]
        have hk_lt_last : k < (-1 : Fin m) := by
          have hkLast : k ≤ (-1 : Fin m) := by
            rw [hnegOneEqLast]
            change (k : ℕ) ≤ m - 1
            omega
          have hkneLast : k ≠ (-1 : Fin m) := by simpa [hp] using hkp
          exact lt_of_le_of_ne hkLast hkneLast
        have hask : a (finRotate m p) < a k := by
          rw [hs0]
          exact ha_strict hzero_lt_k
        have hakp : a k < a p := by
          rw [hp]
          exact ha_strict hk_lt_last
        have hasp : a (finRotate m p) < a p := hask.trans hakp
        have hgap_pos := (hgap_rot p).1
        rw [hangleDiff_eq, if_neg (not_le.mpr hakp)] at hpk_lt_pi
        rw [hangleDiff_eq, if_neg (not_le.mpr hask)] at hks_lt_pi
        rw [hangleDiff_eq, if_neg (not_le.mpr hasp)] at hgap_pos
        linarith
      · have hps : p < finRotate m p :=
          (lt_finRotate_iff_ne_neg_one p).2 hp
        have haps : a p < a (finRotate m p) := ha_strict hps
        by_cases hkle : k ≤ p
        · have hkp_lt : k < p := lt_of_le_of_ne hkle hkp
          have hakp : a k < a p := ha_strict hkp_lt
          have haks : a k < a (finRotate m p) := hakp.trans haps
          rw [hangleDiff_eq, if_neg (not_le.mpr hakp)] at hpk_lt_pi
          rw [hangleDiff_eq, if_pos haks.le] at hks_lt_pi
          linarith
        · have hpkval : (p : ℕ) < (k : ℕ) := by
            exact_mod_cast lt_of_not_ge hkle
          have hsval := hrotate_val_of_ne_neg_one p hp
          have hsk : finRotate m p ≤ k := by
            change ((finRotate m p : Fin m) : ℕ) ≤ (k : ℕ)
            omega
          have hsk_lt : finRotate m p < k := lt_of_le_of_ne hsk hks.symm
          have hask : a (finRotate m p) < a k := ha_strict hsk_lt
          have hapk : a p < a k := haps.trans hask
          rw [hangleDiff_eq, if_pos hapk.le] at hpk_lt_pi
          rw [hangleDiff_eq, if_neg (not_le.mpr hask)] at hks_lt_pi
          linarith
    intro i
    change 0 < PlanarArea.det2 (ray i) (ray (finRotate m i)) ∧
      ∀ k : Fin m, k ≠ i → k ≠ finRotate m i →
        ¬(0 < PlanarArea.det2 (ray i) (ray k) ∧
          0 < PlanarArea.det2 (ray k) (ray (finRotate m i)))
    let p : Fin m := ρ.symm i
    have hpi : ρ p = i := ρ.apply_symm_apply i
    have hps : ρ (finRotate m p) = finRotate m i := by
      rw [hrotate_comm, hpi]
    constructor
    · simpa only [hpi, hps] using hdet_pos_rot p
    · intro k hki hks
      let q : Fin m := ρ.symm k
      have hqk : ρ q = k := ρ.apply_symm_apply k
      have hqp : q ≠ p := by
        intro hqp
        apply hki
        calc
          k = ρ q := hqk.symm
          _ = ρ p := congrArg ρ hqp
          _ = i := hpi
      have hqs : q ≠ finRotate m p := by
        intro hqs'
        apply hks
        calc
          k = ρ q := hqk.symm
          _ = ρ (finRotate m p) := congrArg ρ hqs'
          _ = finRotate m i := hps
      intro hcone
      apply hno_third_rot p q hqp hqs
      simpa only [hpi, hps, hqk] using hcone
  have hradial : ∀ i : Fin m,
      0 < PlanarArea.det2 (ray i) (ray (finRotate m i)) := by
    intro i
    simpa only [ray] using (hAngular i).1
  have hNoCone : ∀ i r : Fin m,
      ¬(0 < PlanarArea.det2 (ray i) (ray r) ∧
        0 < PlanarArea.det2 (ray r) (ray (finRotate m i))) := by
    intro i r
    by_cases hri : r = i
    · subst r
      intro hcone
      have hself : PlanarArea.det2 (ray i) (ray i) = 0 := by
        simp only [PlanarArea.det2]
        ring
      rw [hself] at hcone
      exact (lt_irrefl 0) hcone.1
    by_cases hrs : r = finRotate m i
    · subst r
      intro hcone
      have hself : PlanarArea.det2 (ray (finRotate m i))
          (ray (finRotate m i)) = 0 := by
        simp only [PlanarArea.det2]
        ring
      rw [hself] at hcone
      exact (lt_irrefl 0) hcone.2
    simpa only [ray] using (hAngular i).2 r hri hrs
  have hcramer (x u v : E) (hD : PlanarArea.det2 u v ≠ 0) :
      x = (PlanarArea.det2 x v / PlanarArea.det2 u v) • u +
        (PlanarArea.det2 u x / PlanarArea.det2 u v) • v := by
    ext c
    fin_cases c
    · change x 0 =
        (PlanarArea.det2 x v / PlanarArea.det2 u v) * u 0 +
          (PlanarArea.det2 u x / PlanarArea.det2 u v) * v 0
      field_simp [hD]
      simp only [PlanarArea.det2]
      ring
    · change x 1 =
        (PlanarArea.det2 x v / PlanarArea.det2 u v) * u 1 +
          (PlanarArea.det2 u x / PlanarArea.det2 u v) * v 1
      field_simp [hD]
      simp only [PlanarArea.det2]
      ring
  have hnot_coeff (C : Set E) (hCconvex : Convex ℝ C)
      {base x other endpoint : E}
      (hbaseC : base ∈ C) (hxC : x ∈ C) (hotherC : other ∈ C)
      (hendpoint : endpoint ∈ extremePoints ℝ C)
      (hbase_ne_endpoint : base ≠ endpoint)
      {a b : ℝ}
      (hxcomb : x - base =
        a • (other - base) + b • (endpoint - base))
      (hsum : 1 < a + b) (ha : a ≤ 0) : False := by
    have hdpos : 0 < 1 - a := by linarith
    have hbpos : 0 < b := by linarith
    have hdb : 1 - a < b := by linarith
    let y : E :=
      (1 / (1 - a)) • x + (-a / (1 - a)) • other
    have hyC : y ∈ C := by
      apply hCconvex hxC hotherC
      · exact div_nonneg zero_le_one hdpos.le
      · exact div_nonneg (neg_nonneg.mpr ha) hdpos.le
      · field_simp [ne_of_gt hdpos]
        ring
    let t : ℝ := (1 - a) / b
    have htpos : 0 < t := div_pos hdpos hbpos
    have htlt : t < 1 := (div_lt_one hbpos).2 hdb
    have hxcoord (c : Fin 2) :
        x c - base c =
          a * (other c - base c) + b * (endpoint c - base c) := by
      have h := congrArg (fun z : E => z c) hxcomb
      simpa only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] using h
    have hseg : endpoint ∈ openSegment ℝ base y := by
      refine ⟨1 - t, t, by linarith, htpos, by ring, ?_⟩
      ext c
      fin_cases c
      · change (1 - t) * base 0 + t *
          ((1 / (1 - a)) * x 0 +
            (-a / (1 - a)) * other 0) = endpoint 0
        have hc := hxcoord (0 : Fin 2)
        dsimp only [t, y]
        field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
        nlinarith
      · change (1 - t) * base 1 + t *
          ((1 / (1 - a)) * x 1 +
            (-a / (1 - a)) * other 1) = endpoint 1
        have hc := hxcoord (1 : Fin 2)
        dsimp only [t, y]
        field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
        nlinarith
    have hbase_eq : base = endpoint :=
      (mem_extremePoints.mp hendpoint).2 base hbaseC y hyC hseg |>.1
    exact hbase_ne_endpoint hbase_eq
  have hchord_det (base p q x : E) (A B : ℝ)
      (hxcomb : x - base =
        A • (p - base) + B • (q - base)) :
      PlanarArea.det2 (q - p) (x - p) =
        PlanarArea.det2 (p - base) (q - base) * (1 - A - B) := by
    rw [show q - p = (q - base) - (p - base) by abel,
      show x - p = (x - base) - (p - base) by abel, hxcomb]
    simp only [PlanarArea.det2, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  intro i r
  let j : Fin m := finRotate m i
  let p : E := P i
  let q : E := P j
  let x : E := P r
  let u : E := p - o
  let v : E := q - o
  let D : ℝ := PlanarArea.det2 u v
  have hKconvex : Convex ℝ K := by
    dsimp only [K]
    exact convex_convexHull ℝ _
  have hpExtreme : p ∈ extremePoints ℝ K := by
    simpa only [p] using hvertexExtreme i
  have hqExtreme : q ∈ extremePoints ℝ K := by
    simpa only [q, j] using hvertexExtreme (finRotate m i)
  have hxExtreme : x ∈ extremePoints ℝ K := by
    simpa only [x] using hvertexExtreme r
  have hpK : p ∈ K := extremePoints_subset hpExtreme
  have hqK : q ∈ K := extremePoints_subset hqExtreme
  have hxK : x ∈ K := extremePoints_subset hxExtreme
  have hoK : o ∈ K := interior_subset hoKint
  have hDpos : 0 < D := by
    simpa only [D, u, v, p, q, j, ray] using hradial i
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have ho_ne_p : o ≠ p := by
    intro hop
    have hu : u = 0 := by simp [u, hop]
    have hDz : D = 0 := by simp [D, hu, PlanarArea.det2]
    exact hDne hDz
  have ho_ne_q : o ≠ q := by
    intro hoq
    have hv : v = 0 := by simp [v, hoq]
    have hDz : D = 0 := by simp [D, hv, PlanarArea.det2]
    exact hDne hDz
  change 0 ≤ PlanarArea.det2 (q - p) (x - p)
  by_contra hsupport
  have hsneg : PlanarArea.det2 (q - p) (x - p) < 0 :=
    lt_of_not_ge hsupport
  let A : ℝ := PlanarArea.det2 (x - o) v / D
  let B : ℝ := PlanarArea.det2 u (x - o) / D
  have hxcomb : x - o = A • u + B • v := by
    simpa only [A, B, D] using hcramer (x - o) u v hDne
  have hsformula : PlanarArea.det2 (q - p) (x - p) =
      D * (1 - A - B) := by
    simpa only [D, u, v] using hchord_det o p q x A B hxcomb
  have hsum : 1 < A + B := by
    rw [hsformula] at hsneg
    nlinarith
  by_cases hApos : 0 < A
  · by_cases hBpos : 0 < B
    · apply hNoCone i r
      have hleft : PlanarArea.det2 u (x - o) = B * D := by
        rw [hxcomb]
        dsimp only [D]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hright : PlanarArea.det2 (x - o) v = A * D := by
        rw [hxcomb]
        dsimp only [D]
        simp only [PlanarArea.det2, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      constructor
      · simpa only [u, x, p, ray] using
          (show 0 < PlanarArea.det2 u (x - o) by
            rw [hleft]
            exact mul_pos hBpos hDpos)
      · simpa only [v, x, q, j, ray] using
          (show 0 < PlanarArea.det2 (x - o) v by
            rw [hright]
            exact mul_pos hApos hDpos)
    · have hBle : B ≤ 0 := le_of_not_gt hBpos
      have hxcomb' : x - o =
          B • (q - o) + A • (p - o) := by
        simpa only [u, v, add_comm] using hxcomb
      exact hnot_coeff K hKconvex hoK hxK hqK hpExtreme
        ho_ne_p hxcomb' (by linarith) hBle
  · have hAle : A ≤ 0 := le_of_not_gt hApos
    have hxcomb' : x - o =
        A • (p - o) + B • (q - o) := by
      simpa only [u, v] using hxcomb
    exact hnot_coeff K hKconvex hoK hxK hpK hqExtreme
      ho_ne_q hxcomb' hsum hAle

#print axioms radialArg_injective_of_extreme
#print axioms extremeOneTurn_chordSupport
end MO162288Hull
