import OMAStatements.S_mo_504014
import Mathlib

open Filter OMA.S_mo_504014
open scoped BigOperators Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504014.main) := by
  intro h
  let a (n : ℕ) : ℕ := if n = 0 then 2 else 6
  have hg : tailGcd a 0 = 2 := by
    let D : Set ℕ := {d | ∀ k, 0 ≤ k → d ∣ a k}
    have hm : 2 ∈ D := fun k _ => by by_cases hk : k = 0 <;> norm_num [a, hk]
    have hb (d : ℕ) (hd : d ∈ D) : d ≤ 2 := Nat.le_of_dvd (by decide) (by simpa [a] using hd 0 (Nat.zero_le 0))
    exact le_antisymm (csSup_le ⟨2, hm⟩ hb) (le_csSup ⟨2, hb⟩ hm)
  have h1 : Tendsto (fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp (tendsto_add_atTop_nat 1)).const_div_atTop 6).congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; simp [a, show n ≠ 0 by omega])
  have h2 : Tendsto (fun n : ℕ => (a n : ℝ) / (a (n + 1) : ℝ)) atTop (𝓝 1) :=
    (tendsto_const_nhds (x := (1 : ℝ))).congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; norm_num [a, show n ≠ 0 by omega])
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h a (fun n => by by_cases hn : n = 0 <;> norm_num [a, hn]) h1 ⟨1, zero_lt_one, h2⟩ (.inr (hg ▸ by decide)))
  have hm := (hN (2 * N + 2) (by omega)).1
  have hs : (∑ i ∈ Finset.range (2 * N + 2), a i) = (2 * N + 1) * 6 + 2 := by
    rw [show 2 * N + 2 = (2 * N + 1) + 1 from rfl, Finset.sum_range_succ']; simp [a]
  rw [hg, hs, show ((2 * N + 1) * 6 + 2) % (2 * 2) = 0 by omega] at hm
  obtain ⟨_, e, he⟩ := hm
  have hz : (((0 : ℤ) : ZMod 3)) = _ := congrArg (Int.cast : ℤ → ZMod 3) he
  rw [show 2 * N + 2 = (2 * N + 1) + 1 from rfl, Finset.sum_range_succ'] at hz
  push_cast at hz
  have ht : (∑ x ∈ Finset.range (2 * N + 1), if e (x + 1) then (a (x + 1) : ZMod 3) else -(a (x + 1) : ZMod 3)) = 0 :=
    Finset.sum_eq_zero fun k _ => by cases e (k + 1) <;> simp [a] <;> decide
  rw [ht, zero_add] at hz
  cases h0 : e 0 <;> simp [a, h0] at hz <;> revert hz <;> decide
