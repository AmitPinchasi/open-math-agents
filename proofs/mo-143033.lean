import OMAStatements.S_mo_143033

open OMA.S_mo_143033 Filter Topology

private noncomputable def spk (t : ℝ) : S :=
  ⟨fun y => if y = t then 1 else 0, |t|, fun x hx =>
    (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq <| by
      filter_upwards [eventually_ne_nhds fun h : x = t => lt_irrefl _ (h ▸ hx)] with y hy; simp [hy]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143033.main) := by
  have msz (f : S) (t : ℝ) : f * spk t = 0 ↔ f.1 t = 0 :=
    ⟨fun h => by simpa [spk, Subring.coe_mul] using congrArg (fun g : S => g.1 t) h,
     fun ht => Subtype.ext <| funext fun y => by change f.1 y * (if y = t then 1 else 0) = 0; by_cases h : y = t <;> simp [h, ht]⟩
  rintro ⟨X, _, _, ⟨e⟩⟩
  let E (t : ℝ) := e (spk t)
  have idem (t : ℝ) (y : X) : E t y = 0 ∨ E t y = 1 := by
    have hh : E t y * E t y = E t y := by
      simpa [map_mul, E] using congrArg (fun f : S => e f y)
        (Subtype.ext <| funext fun z => by change (if z = t then (1 : ℝ) else 0) * _ = _; by_cases hz : z = t <;> simp [spk, hz] : spk t * spk t = spk t)
    exact (mul_eq_zero.1 (by nlinarith : E t y * (E t y - 1) = 0)).imp_right sub_eq_zero.1
  have orth {s t : ℝ} (hst : s ≠ t) (y : X) : E s y * E t y = 0 := by
    simpa [map_mul, E] using congrArg (fun f : S => e f y) ((msz (spk s) t).2 (by simp [spk, hst.symm]))
  let g : C(X, ℝ) := ⟨fun y => ∑' n : ℕ, (1 / 2 : ℝ) ^ n * E n y,
    continuous_tsum (fun n => continuous_const.mul (E n).continuous) summable_geometric_two fun n y => by
      rcases idem n y with h | h <;> simp [h]⟩
  let f := e.symm g
  have prd (t : ℝ) : f.1 t = 0 ↔ g * E t = 0 := by
    rw [← msz]; exact ⟨fun h => by simpa [f, E] using congrArg e h, fun h => e.injective (by simpa [f, E] using h)⟩
  obtain ⟨r, hr⟩ := f.2
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have fn0 : f.1 n ≠ 0 := fun h0 => by
    have hz := (prd n).1 h0
    obtain ⟨y, hy⟩ : ∃ y, E n y ≠ 0 := by
      by_contra! hall
      exact one_ne_zero (α := ℝ) (by simpa [spk] using congrArg (fun q : S => q.1 n) (e.injective (by simpa [E] using ContinuousMap.ext (f := E n) (g := 0) hall : e (spk n) = e 0)))
    have hy1 := (idem n y).resolve_left hy
    have hv : (∑' j : ℕ, (1 / 2 : ℝ) ^ j * E j y) * E n y = 0 := congrArg (fun q : C(X, ℝ) => q y) hz
    rw [tsum_eq_single n fun j hj => by simp [by simpa [hy1] using orth (mod_cast hj : (j : ℝ) ≠ n) y], hy1, mul_one, mul_one] at hv
    exact (by positivity : 0 < (1 / 2 : ℝ) ^ n).ne' hv
  obtain ⟨t, ht, ht'⟩ := mem_closure_iff_nhds.1 ((Set.countable_range (Nat.cast : ℕ → ℝ)).dense_compl ℝ n) _
    ((hr n (by simpa using hn)).eventually_ne fn0)
  refine ht ((prd t).2 <| ContinuousMap.ext fun y => ?_)
  change (∑' k : ℕ, (1 / 2 : ℝ) ^ k * E k y) * E t y = 0
  rw [← tsum_mul_right]; simp_rw [mul_assoc, orth fun h => ht' ⟨_, h⟩, mul_zero, tsum_zero]
