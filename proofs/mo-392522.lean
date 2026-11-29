import OMAStatements.S_mo_392522
import Mathlib

open scoped BigOperators
open OMA.S_mo_392522

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392522.main) := by
  intro h
  let v : Series 1 := fun w => if w.length ≤ 1 then 1 else 0
  let y : Series 1 := fun w => if w.length = 1 then 1 else 0
  have hy : v - unit 1 = y := funext fun w => by cases w <;> simp [v, unit, y]
  have hp (k : ℕ) : ∀ w, tensorPower y k w = if w.length = k then 1 else 0 := by
    induction k with
    | zero => intro w; simp [tensorPower, unit]
    | succ k ih =>
      rintro (_ | ⟨a, w⟩); { simp [tensorPower, y] }
      dsimp only [tensorPower]
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.2 (by simp))]
      · simp [ih, y]
      · intro j hj hne; simp only [y, List.length_take, List.length_cons]
        rw [ite_eq_right_iff.2 fun h => absurd (by simp at hj; omega) hne, zero_mul]
  have hn (z : Series 1) (n : ℕ) : tensorNorm z n = |z (List.ofFn fun _ : Fin n => 0)| := by
    let : Unique (Fin n → Fin 1) := ⟨⟨fun _ => 0⟩, fun f => funext fun _ => Subsingleton.elim _ _⟩
    simp [tensorNorm, Finset.univ_unique, Real.sqrt_sq_eq_abs]
  have hs := (h 1).1 v (by simp [v]) (fun _ _ => summable_of_ne_finset_zero (s := Finset.range 2) fun n hn' => by
    simp [hn, v, show ¬ n ≤ 1 by simp at hn'; omega]) 1 one_pos
  have hd (n : ℕ) : tensorNorm (formalLog v) (n + 1) * 1 ^ (n + 1) = 1 / (n + 1 : ℝ) := by
    rw [one_pow, mul_one, hn]
    dsimp only [formalLog]
    rw [hy, Finset.sum_eq_single_of_mem n (by simp)]
    · simp [hp, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    · intro k hk hne; simp [hp]; omega
  have ht := (summable_nat_add_iff 1).2 hs
  simp_rw [hd] at ht
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using ht))
