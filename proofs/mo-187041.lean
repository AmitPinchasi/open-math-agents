import OMAStatements.S_mo_187041
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.NumberTheory.Real.Irrational

theorem OMA.solution : type_of% @OMA.S_mo_187041.main := by
  let v (p : ℤ × ℤ) : ℝ := p.2 - Real.sqrt 2 * p.1
  have vs (p q : ℤ × ℤ) : v (q - p) = v q - v p := by dsimp [v]; push_cast; ring
  have mtr (S : Set (ℤ × ℤ)) (t q : ℤ × ℤ) : q ∈ (t + ·) '' S ↔ q - t ∈ S :=
    ⟨fun ⟨b, hb, h⟩ => h ▸ by simpa, fun h => ⟨q - t, h, by abel⟩⟩
  have dens {l u : ℝ} (h : l < u) : ∃ t : ℤ × ℤ, l < v t ∧ v t < u := by
    obtain ⟨z, hz, h1, h2⟩ := ((dense_addSubgroupClosure_pair_iff (a := Real.sqrt 2) (b := 1)).2 (by simpa using irrational_sqrt_two)).exists_between h
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz
    exact ⟨(-m, n), by simp only [v, zsmul_eq_mul, mul_one, Int.cast_neg] at h1 ⊢; linarith,
      by simp only [v, zsmul_eq_mul, mul_one, Int.cast_neg] at h2 ⊢; linarith⟩
  have sh (a b : ℝ) : {q | a < v q} = ⋃ t ∈ {t | a - b ≤ v t}, (t + ·) '' {p | b < v p} := by
    ext q; simp only [Set.mem_iUnion, Set.mem_setOf, mtr, vs, exists_prop]
    exact ⟨fun hq => let ⟨t, h1, h2⟩ := dens (show a - b < v q - b by linarith); ⟨t, h1.le, by linarith⟩,
      fun ⟨_, h1, h2⟩ => by linarith⟩
  refine ⟨{p | 0 < v p}, {p | 1 / 2 < v p}, ⟨_, sh 0 (1 / 2)⟩, ⟨_, sh (1 / 2) 0⟩, fun t h => ?_⟩
  have key (q : ℤ × ℤ) : 0 < v q ↔ v t + 1 / 2 < v q := by
    have hq := congrArg (q ∈ ·) h; simp only [Set.mem_setOf, mtr, vs, eq_iff_iff] at hq
    exact hq.trans ⟨fun hh => by linarith, fun hh => by linarith⟩
  rcases lt_trichotomy (v t + 1 / 2) 0 with hs | hs | hs
  · obtain ⟨q, h1, h2⟩ := dens hs; linarith [(key q).2 h1]
  · have h2 : ((2 * t.2 + 1 : ℤ) : ℝ) ^ 2 = ((8 * t.1 ^ 2 : ℤ) : ℝ) := by
      push_cast; rw [show 2 * (t.2 : ℝ) + 1 = 2 * (Real.sqrt 2 * t.1) by dsimp [v] at hs; linarith]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : (2 * t.2 + 1) ^ 2 = 8 * t.1 ^ 2 := by exact_mod_cast h2
    have ho : Odd ((2 * t.2 + 1) ^ 2) := (odd_two_mul_add_one t.2).pow
    rw [h3] at ho
    exact (Int.not_even_iff_odd.2 ho) ⟨4 * t.1 ^ 2, by ring⟩
  · obtain ⟨q, h1, h2⟩ := dens hs; linarith [(key q).1 h1]
