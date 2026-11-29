import OMAStatements.S_mo_258722
import Mathlib

open OMA.S_mo_258722

theorem OMA.solution : type_of% @OMA.S_mo_258722.main := by
  have fc (M : Multiset ℕ) (x i : ℕ) : ((x ::ₘ M).filter (i ≤ ·)).card = (if i ≤ x then 1 else 0) + (M.filter (i ≤ ·)).card := by
    by_cases h : i ≤ x <;> [rw [Multiset.filter_cons_of_pos _ h, Multiset.card_cons, if_pos h, Nat.add_comm]; rw [Multiset.filter_cons_of_neg _ h, if_neg h, zero_add]]
  have inn (a : ℕ) (B : Multiset ℕ) : (B.map (min a)).sum = ∑ i ∈ Finset.Icc 1 a, (B.filter (i ≤ ·)).card := by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons b B ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, fc, Finset.sum_add_distrib, ih, Finset.sum_boole]
      rw [show (Finset.Icc 1 a).filter (· ≤ b) = Finset.Icc 1 (min a b) by ext; simp; omega, Nat.card_Icc]; simp
  have out (N : ℕ) (B A : Multiset ℕ) : (∀ a ∈ A, a ≤ N) →
      (A.map fun a => (B.map (min a)).sum).sum = ∑ i ∈ Finset.Icc 1 N, (A.filter (i ≤ ·)).card * (B.filter (i ≤ ·)).card := by
    induction A using Multiset.induction_on with
    | empty => intro _; simp
    | cons a A ih =>
      intro hA
      have haN := hA a (Multiset.mem_cons_self a A)
      rw [Multiset.map_cons, Multiset.sum_cons, ih fun x hx => hA x (Multiset.mem_cons_of_mem hx), inn]
      simp only [fc, add_mul, Finset.sum_add_distrib, boole_mul, ← Finset.sum_filter]
      congr 1; refine Finset.sum_congr (by ext; simp; omega) fun _ _ => rfl
  exact fun r _ l m => out r m.parts l.parts fun a ha => l.parts_sum ▸ Multiset.le_sum_of_mem ha
