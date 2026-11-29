import OMAStatements.S_mo_104224
import Mathlib

open Set OMA.S_mo_104224

private lemma sq_surj (x : Circle) : ∃ u : Circle, u ^ 2 = x := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective x
  exact ⟨Circle.exp (t / 2), by rw [pow_two, ← Circle.exp_add]; ring_nf⟩

private lemma sq_iff (u v : Circle) : v ^ 2 = u ^ 2 ↔ v = u ∨ v = -u :=
  ⟨fun h => (sq_eq_sq_iff_eq_or_eq_neg.1 (by simpa [Circle.coe_pow] using congrArg ((↑) : Circle → ℂ) h)).imp
    Circle.ext fun h => Circle.ext (by simpa using h),
   by rintro (rfl | rfl); exacts [rfl, Circle.ext (by simp)]⟩

private lemma near (x y u : Circle) (hu : u ∈ roots x) : ∃ v ∈ roots y, dist u v ≤ dist x y / √2 := by
  obtain ⟨v, rfl⟩ := sq_surj y; obtain rfl : u ^ 2 = x := hu
  have hd (p q : Circle) : dist p q = ‖(p : ℂ) - q‖ := dist_eq_norm (p : ℂ) q
  have hp : ‖(u : ℂ) + v‖ ^ 2 + ‖(u : ℂ) - v‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℂ (u : ℂ) v
    rw [Circle.norm_coe, Circle.norm_coe] at h; linarith
  have hm : dist (u ^ 2) (v ^ 2) = ‖(u : ℂ) - v‖ * ‖(u : ℂ) + v‖ := by
    rw [hd, Circle.coe_pow, Circle.coe_pow, show (u : ℂ) ^ 2 - v ^ 2 = (u - v) * (u + v) by ring, norm_mul]
  have hs : 0 < √2 := by positivity
  have na := norm_nonneg ((u : ℂ) - v); have nb := norm_nonneg ((u : ℂ) + v)
  rcases le_total ‖(u : ℂ) - v‖ ‖(u : ℂ) + v‖ with h | h
  · refine ⟨v, rfl, (le_div_iff₀ hs).2 ?_⟩
    rw [hd, hm]
    nlinarith [Real.sqrt_le_iff.2 ⟨nb, show 2 ≤ ‖(u : ℂ) + v‖ ^ 2 by nlinarith⟩]
  · refine ⟨-v, Circle.ext (by simp), (le_div_iff₀ hs).2 ?_⟩
    rw [hd, Circle.coe_neg, sub_neg_eq_add, hm]
    nlinarith [Real.sqrt_le_iff.2 ⟨na, show 2 ≤ ‖(u : ℂ) - v‖ ^ 2 by nlinarith⟩]

theorem OMA.solution : type_of% @OMA.S_mo_104224.main :=
  ⟨fun x => by obtain ⟨u, rfl⟩ := sq_surj x; exact ⟨u, ext fun v => sq_iff u v, (Circle.neg_ne_self u).symm⟩,
   isClosedMap_iff_upperHemicontinuous.mp (continuous_id.pow 2).isClosedMap,
   lowerHemicontinuous_iff_isOpen_inter_nonempty.2 fun U hU => isOpen_iff_mem_nhds.2 fun x ⟨u, hux, huU⟩ => by
     obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds huU)
     refine Metric.mem_nhds_iff.2 ⟨ε, hε, fun y hy => ?_⟩
     obtain ⟨v, hv, hd⟩ := near x y u hux
     exact ⟨v, hv, hb (Metric.mem_ball.2 ((dist_comm v u ▸ hd).trans_lt ((div_le_self dist_nonneg Real.one_lt_sqrt_two.le).trans_lt (by simpa [dist_comm y x] using hy))))⟩,
   fun x y => Metric.hausdorffDist_le_of_mem_dist (by positivity) (near x y) (by simpa only [dist_comm y x] using near y x),
   fun ⟨g, hg, hs⟩ => by
     let f (u : Circle) : Circle := g (u ^ 2) / u
     have hf : Continuous f := (hg.comp (continuous_id.pow 2)).div' continuous_id
     have hpm (u) : f u ∈ ({1, -1} : Set Circle) := by rcases (sq_iff u _).1 (hs (u ^ 2)) with h | h <;> simp [f, h, Circle.ext_iff]
     have heq : f (-1) = f 1 := Classical.byContradiction fun hne =>
       (isPreconnected_range hf).infinite_of_nontrivial ⟨_, ⟨-1, rfl⟩, _, ⟨1, rfl⟩, hne⟩ ((toFinite {(1 : Circle), -1}).subset (range_subset_iff.2 hpm))
     exact Circle.neg_ne_self (f 1) ((Circle.ext (by simp [f, div_neg]) : f (-1) = -f 1).symm.trans heq)⟩
