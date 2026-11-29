import OMAStatements.S_oeis_a371835
import Mathlib

open Finset

private def Δ (g : ℤ → ℤ) (t : ℤ) := g t - g (t - 1)
private def E (k : ℕ) (g : ℤ → ℤ) (t : ℤ) := g t + g (t - 1) - 2 * g (t - k - 1)
private def S (n k : ℕ) (f : ℤ → ℤ) (t : ℤ) :=
  ∑ i ∈ Icc (-(n : ℤ)) n, if |i| ≤ k then f (t - |i|) else 0
private def C (t : ℤ) : ℤ := if 0 ≤ t then (t + 1) * (t + 2) * (t + 3) else 0

private lemma S_Δ (n k : ℕ) (hk : k ≤ n) (g : ℤ → ℤ) : S n k (Δ g) = E k g := by
  funext t
  have hsub : S n k (Δ g) t = ∑ i ∈ Icc (-(k : ℤ)) k, Δ g (t - |i|) := by
    rw [S, ← sum_filter]; congr 1; ext x; simp only [mem_filter, mem_Icc, abs_le]; omega
  rw [hsub]
  clear hk hsub
  induction k with
  | zero => simp [Δ, E]; ring
  | succ k ih =>
    have h : Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k : ℤ) + 1)) (insert ((k : ℤ) + 1) (Icc (-(k : ℤ)) k)) := by
      ext x; simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]; omega
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega), sum_insert (by simp), ih,
      abs_neg, abs_of_nonneg (by omega : 0 ≤ (k : ℤ) + 1)]
    simp only [Δ, E, Nat.cast_add, Nat.cast_one]; ring_nf

private lemma E_Δ (k : ℕ) (g : ℤ → ℤ) : E k (Δ g) = Δ (E k g) := by
  funext t; simp only [E, Δ, show t - 1 - k - 1 = t - k - 1 - 1 by ring]; ring

private lemma formula (n k : ℕ) (h : k ≤ n) :
    6 * (OMA.S_oeis_a371835.T n k : ℤ) = E k (E k (E k C)) n := by
  have h1 : Δ (Δ (Δ C)) = fun t => if 0 ≤ t then 6 else 0 := by
    funext t; simp only [Δ, C]
    by_cases ht : t < 0 ∨ 3 ≤ t
    · rcases ht with ht | ht <;> split_ifs <;> first | omega | ring
    · have : 0 ≤ t := by omega
      have : t ≤ 2 := by omega
      interval_cases t <;> decide
  have hcnt : 6 * (OMA.S_oeis_a371835.T n k : ℤ) =
      S n k (S n k (S n k (fun t => if 0 ≤ t then 6 else 0))) n := by
    unfold OMA.S_oeis_a371835.T
    rw [← sum_boole]
    simp only [S, sum_product, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : |x| ≤ k
    · simp only [hx, ite_true]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : |y| ≤ k
      · simp only [hy, ite_true]
        refine sum_congr rfl fun z _ => ?_
        simp only [max_le_iff, hx, hy, true_and]; split_ifs <;> omega
      · simp [hy]
    · simp [hx]
  rw [hcnt, ← h1, S_Δ n k h, E_Δ, S_Δ n k h, E_Δ, E_Δ, S_Δ n k h]

theorem OMA.solution : type_of% @OMA.S_oeis_a371835.main := by
  have cp : ∀ t : ℤ, -3 ≤ t → C t = (t + 1) * (t + 2) * (t + 3) := fun t ht => by
    unfold C; split_ifs; rfl; interval_cases t <;> decide
  have cz : ∀ t : ℤ, t < 0 → C t = 0 := fun t ht => by simp [C]; omega
  constructor <;> intro n k h₁ h₂
  · have ha : (n : ℤ) - 2 ≤ 3 * k := by exact_mod_cast (show (n : ℚ) - 2 ≤ 3 * k by linarith)
    have hb : 2 * (k : ℤ) ≤ n := by exact_mod_cast (show 2 * (k : ℚ) ≤ n by linarith)
    have h := formula n k (by omega)
    simp only [E] at h; simp (disch := omega) only [cz, cp] at h; linarith only [h]
  · have ha : (n : ℤ) - 1 ≤ 2 * k := by exact_mod_cast (show (n : ℚ) - 1 ≤ 2 * k by linarith)
    have h := formula n k h₂
    simp only [E] at h; simp (disch := omega) only [cz, cp] at h; linarith only [h]
