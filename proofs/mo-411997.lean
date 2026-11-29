import OMAStatements.S_mo_411997
import Mathlib

open OMA.S_mo_411997

theorem OMA.solution : type_of% @OMA.S_mo_411997.main := by
  refine ⟨fun k m _ a c _ _ => ?_, fun t => ?_⟩
  · classical
    intro w
    have gf (u : ℂ) (n : ℕ) : geom u n = ∑ b : Fin n, u ^ (b : ℕ) := by
      rw [Fin.sum_univ_eq_sum_range]
      by_cases hu : u = 1 <;> [simp [geom, hu]; simpa [geom, hu] using (geom_sum_eq hu n).symm]
    have cs (s : Finset (Fin k)) (v : Fin k → ZMod m) :
        ZMod.stdAddChar (∑ i ∈ s, v i) = ∏ i ∈ s, ZMod.stdAddChar (v i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
    let val (x : ∀ i, Fin (w i)) : ZMod m := ∑ i, (a i : ZMod m) * (x i : ℕ)
    rw [eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne m))]
    trans ∑ x : ∀ i, Fin (w i), ∑ h : ZMod m, ZMod.stdAddChar (val x * h)
    · trans ∑ x : ∀ i, Fin (w i), if val x = 0 then (m : ℂ) else 0
      · simp [count, val, ← Finset.sum_filter]
      · refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with hv
        · simp [hv]
        · exact (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hv)).symm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => ?_
      simp_rw [gf, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [val]; rw [Finset.sum_mul, cs]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]; congr 1; ring
  · refine Finset.card_eq_one.2 ⟨0, Finset.ext fun x => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.sum_univ_two, Int.cast_one, one_mul, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    refine ⟨fun dv => funext fun i => Fin.ext ?_, fun h => by simp [h]⟩
    have h0 : (x 0 : ℕ) < t + 2 := (x 0).2
    have h1 : (x 1 : ℕ) < t + 2 := (x 1).2
    have hz : (x 0 : ℕ) + x 1 = 0 := by by_contra hn; have := Nat.le_of_dvd (by omega) dv; omega
    fin_cases i <;> dsimp <;> omega
