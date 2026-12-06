import EdgeOrder
import Fenchel
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# A polar-sorted list of planar directions turns at most once

The angular lift takes values in `[0,2π)`. The existing determinant-based
`polarLE` relation makes this lift monotone. Consecutive unoriented angles are
bounded by the lifted differences, and the closing angle is bounded by the
remaining part of the circle. Summing these bounds telescopes to `2π`.
-/

open InnerProductGeometry MO162288Research

namespace MO162288Hull

noncomputable def polarArg (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

theorem polarArg_nonneg (z : ℂ) : 0 ≤ polarArg z := by
  unfold polarArg
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

theorem polarArg_lt_two_pi (z : ℂ) : polarArg z < 2 * Real.pi := by
  unfold polarArg
  split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith

theorem sin_polarArg (z : ℂ) : Real.sin (polarArg z) = Real.sin z.arg := by
  unfold polarArg
  split_ifs <;> simp

theorem cos_polarArg (z : ℂ) : Real.cos (polarArg z) = Real.cos z.arg := by
  unfold polarArg
  split_ifs <;> simp

theorem upperHalf_iff_polarArg_lt_pi (z : ℂ) :
    (0 < z.im ∨ (z.im = 0 ∧ 0 ≤ z.re)) ↔ polarArg z < Real.pi := by
  by_cases him : 0 < z.im
  · have harg : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr him.le
    have hlt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
    simp only [polarArg, if_pos harg]
    exact ⟨fun _ => hlt, fun _ => Or.inl him⟩
  by_cases hi0 : z.im = 0
  · by_cases hre : 0 ≤ z.re
    · have harg : z.arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre, hi0⟩
      simp [polarArg, harg, hi0, hre, Real.pi_pos]
    · have harg : z.arg = Real.pi :=
        Complex.arg_eq_pi_iff.mpr ⟨lt_of_not_ge hre, hi0⟩
      simp [polarArg, harg, hi0, hre, Real.pi_pos.le]
  · have himneg : z.im < 0 := lt_of_le_of_ne (le_of_not_gt him) hi0
    have harg : z.arg < 0 := Complex.arg_neg_iff.mpr himneg
    have hlarge : Real.pi < polarArg z := by
      rw [polarArg, if_neg (not_le.mpr harg)]
      linarith [Complex.neg_pi_lt_arg z]
    constructor
    · rintro (hp | ⟨hz, _⟩)
      · exact False.elim (him hp)
      · exact False.elim (hi0 hz)
    · intro hsmall
      exact False.elim (lt_asymm hsmall hlarge)

noncomputable def planeToComplex : E ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

@[simp] theorem planeToComplex_re (u : E) : (planeToComplex u).re = u 0 := by
  rw [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

@[simp] theorem planeToComplex_im (u : E) : (planeToComplex u).im = u 1 := by
  rw [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

theorem planeToComplex_ne_zero {u : E} (hu : u ≠ 0) : planeToComplex u ≠ 0 := by
  intro h
  exact hu (planeToComplex.injective (h.trans planeToComplex.map_zero.symm))

noncomputable def polarAngle (u : E) : ℝ := polarArg (planeToComplex u)

theorem polarAngle_nonneg (u : E) : 0 ≤ polarAngle u := polarArg_nonneg _

theorem polarAngle_lt_two_pi (u : E) : polarAngle u < 2 * Real.pi :=
  polarArg_lt_two_pi _

theorem inUpperHalf_iff_polarAngle_lt_pi (u : E) :
    inUpperHalf u ↔ polarAngle u < Real.pi := by
  simpa only [inUpperHalf, polarAngle, planeToComplex_re, planeToComplex_im] using
    upperHalf_iff_polarArg_lt_pi (planeToComplex u)

theorem sin_polarAngle_sub {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (polarAngle v - polarAngle u) =
      PlanarArea.det2 u v / (‖u‖ * ‖v‖) := by
  simp only [polarAngle, Real.sin_sub, sin_polarArg, cos_polarArg, Complex.sin_arg,
    Complex.cos_arg (planeToComplex_ne_zero hu),
    Complex.cos_arg (planeToComplex_ne_zero hv), planeToComplex_re, planeToComplex_im,
    LinearIsometryEquiv.norm_map, PlanarArea.det2]
  field_simp [norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]

theorem cos_angle_eq_polarAngle_sub {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (angle u v) = Real.cos (polarAngle v - polarAngle u) := by
  have hangle : angle (planeToComplex u) (planeToComplex v) = angle u v :=
    planeToComplex.toLinearIsometry.angle_map u v
  rw [← hangle, cos_angle, Complex.inner]
  simp only [polarAngle, Real.cos_sub, sin_polarArg, cos_polarArg, Complex.sin_arg,
    Complex.cos_arg (planeToComplex_ne_zero hu),
    Complex.cos_arg (planeToComplex_ne_zero hv), Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  field_simp [norm_ne_zero_iff.mpr (planeToComplex_ne_zero hu),
    norm_ne_zero_iff.mpr (planeToComplex_ne_zero hv)] <;> ring

/-- The determinant-based polar comparison orders the real angular lifts. -/
theorem polarAngle_le_of_polarLE {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : polarLE u v) : polarAngle u ≤ polarAngle v := by
  rcases h with ⟨hupp, hvlow⟩ | ⟨hsame, hdet⟩
  · have h₁ := (inUpperHalf_iff_polarAngle_lt_pi u).mp hupp
    have h₂ : Real.pi ≤ polarAngle v := by
      exact le_of_not_gt (fun hvp => hvlow ((inUpperHalf_iff_polarAngle_lt_pi v).mpr hvp))
    linarith
  · have hdiff : -Real.pi < polarAngle v - polarAngle u := by
      by_cases hupp : inUpperHalf u
      · have huπ := (inUpperHalf_iff_polarAngle_lt_pi u).mp hupp
        linarith [polarAngle_nonneg v]
      · have hvlow : ¬inUpperHalf v := fun hvupp => hupp (hsame.mpr hvupp)
        have hvπ : Real.pi ≤ polarAngle v := by
          exact le_of_not_gt
            (fun hvp => hvlow ((inUpperHalf_iff_polarAngle_lt_pi v).mpr hvp))
        linarith [polarAngle_lt_two_pi u]
    have hsin : 0 ≤ Real.sin (polarAngle v - polarAngle u) := by
      rw [sin_polarAngle_sub hu hv]
      exact div_nonneg hdet (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    by_contra hnot
    have hnegative : polarAngle v - polarAngle u < 0 := by linarith
    exact (not_lt_of_ge hsin) (Real.sin_neg_of_neg_of_neg_pi_lt hnegative hdiff)

theorem angle_le_of_cos_eq {u v : E} {t : ℝ} (ht : 0 ≤ t)
    (hcos : Real.cos (angle u v) = Real.cos t) : angle u v ≤ t := by
  by_cases htπ : t ≤ Real.pi
  · exact (Real.injOn_cos ⟨angle_nonneg u v, angle_le_pi u v⟩ ⟨ht, htπ⟩ hcos).le
  · exact (angle_le_pi u v).trans (le_of_not_ge htπ)

theorem angle_le_polar_difference {u v : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : polarLE u v) : angle u v ≤ polarAngle v - polarAngle u :=
  angle_le_of_cos_eq (sub_nonneg.mpr (polarAngle_le_of_polarLE hu hv h))
    (cos_angle_eq_polarAngle_sub hu hv)

theorem angle_le_polar_closing {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    angle v u ≤ 2 * Real.pi + polarAngle u - polarAngle v := by
  apply angle_le_of_cos_eq
  · linarith [polarAngle_nonneg u, polarAngle_lt_two_pi v]
  · rw [cos_angle_eq_polarAngle_sub hv hu,
      show 2 * Real.pi + polarAngle u - polarAngle v =
        (polarAngle u - polarAngle v) + 2 * Real.pi by ring, Real.cos_add_two_pi]

theorem anglePath_le_polar_difference (a b : E) (l : List E)
    (hnz : ∀ x ∈ a :: (l ++ [b]), x ≠ 0)
    (hsorted : (a :: (l ++ [b])).Pairwise polarLE) :
    anglePath a l b ≤ polarAngle b - polarAngle a := by
  induction l generalizing a with
  | nil =>
    exact angle_le_polar_difference (hnz a (by simp)) (hnz b (by simp))
      ((List.pairwise_cons.mp hsorted).1 b (by simp))
  | cons c l ih =>
    have hac := angle_le_polar_difference (hnz a (by simp)) (hnz c (by simp))
      ((List.pairwise_cons.mp hsorted).1 c (by simp))
    have htailnz : ∀ x ∈ c :: (l ++ [b]), x ≠ 0 := by
      intro x hx
      exact hnz x (List.mem_cons_of_mem a hx)
    have htail := ih c htailnz (List.pairwise_cons.mp hsorted).2
    simp only [anglePath_cons]
    linarith

theorem anglePath_append_last (a b z : E) (l : List E) :
    anglePath a (l ++ [z]) b = anglePath a l z + angle z b := by
  induction l generalizing a with
  | nil => simp [anglePath]
  | cons c l ih => simp [anglePath, ih, add_assoc]

/-- A finite polar-sorted list of nonzero directions has total turning at most `2π`. -/
theorem totalTurning_le_of_polar_sorted (l : List E)
    (hnz : ∀ x ∈ l, x ≠ 0) (hsorted : l.Pairwise polarLE) :
    totalTurning l ≤ 2 * Real.pi := by
  cases l with
  | nil => simp [totalTurning, Real.pi_pos.le]
  | cons a l =>
    have ha := hnz a (by simp)
    rcases l.eq_nil_or_concat' with rfl | ⟨r, z, rfl⟩
    · simp [totalTurning, anglePath, angle_self ha, Real.pi_pos.le]
    · have hp := anglePath_le_polar_difference a z r hnz hsorted
      have hc := angle_le_polar_closing ha (hnz z (by simp))
      rw [totalTurning_cons, anglePath_append_last]
      linarith

theorem totalTurning_ofFn_le_of_polar_sorted {n : ℕ} (e : Fin n → E)
    (hnz : ∀ i, e i ≠ 0) (hsorted : ∀ i j, i < j → polarLE (e i) (e j)) :
    totalTurning (List.ofFn e) ≤ 2 * Real.pi := by
  apply totalTurning_le_of_polar_sorted
  · exact List.forall_mem_ofFn_iff.mpr hnz
  · exact List.pairwise_ofFn.mpr (fun {i j} hij => hsorted i j hij)

/-- The cyclic cut returned by edge sorting gives a source turning bound. -/
theorem ClosedWalk.exists_totalTurning_le_of_cyclicSort {n : ℕ} (Q : ClosedWalk n)
    (σ : Equiv.Perm (Fin n)) (hnz : ∀ i, Q.edge i ≠ 0)
    (hsorted : Q.IsCyclicCCWEdgeSort σ) :
    ∃ k : ℕ, totalTurning (List.ofFn
      (fun i => Q.edge (σ (((finRotate n) ^ k) i)))) ≤ 2 * Real.pi := by
  obtain ⟨k, hk⟩ := hsorted
  refine ⟨k, totalTurning_ofFn_le_of_polar_sorted _ (fun i => hnz _) ?_⟩
  intro i j hij
  rcases hk (i, j) hij with hi | hj | hp
  · exact False.elim (hnz _ hi)
  · exact False.elim (hnz _ hj)
  · exact hp

end MO162288Hull

#print axioms MO162288Hull.totalTurning_le_of_polar_sorted
#print axioms MO162288Hull.ClosedWalk.exists_totalTurning_le_of_cyclicSort
