import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R1
import Mathlib

private def g (n : ℕ) : ℕ := [0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2].getD n 0

private lemma gl : ∀ n < 12, g n < 3 := by decide

private lemma gc : ∀ a < 12, ∀ t < 12,
    g a = g ((a + t) % 12) → g ((a + t) % 12) = g ((a + 2 * t) % 12) → t = 0 := by decide

private def d : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => g (n % 12) + 3 * d k (n / 12)

private lemma dl : ∀ k n, d k n < 3 ^ k
  | 0, _ => by simp [d]
  | k + 1, n => by
    have := gl (n % 12) (Nat.mod_lt _ (by omega))
    have := dl k (n / 12)
    rw [d, pow_succ]; omega

private lemma da : ∀ k a t, d k a = d k (a + t) → d k (a + t) = d k (a + 2 * t) → 12 ^ k ∣ t
  | 0, _, _, _, _ => one_dvd _
  | k + 1, a, t, h1, h2 => by
    simp only [d] at h1 h2
    have := gl (a % 12) (Nat.mod_lt _ (by omega))
    have := gl ((a + t) % 12) (Nat.mod_lt _ (by omega))
    have := gl ((a + 2 * t) % 12) (Nat.mod_lt _ (by omega))
    have hm1 : (a + t) % 12 = (a % 12 + t % 12) % 12 := by omega
    have hm2 : (a + 2 * t) % 12 = (a % 12 + 2 * (t % 12)) % 12 := by omega
    have ht0 := gc (a % 12) (Nat.mod_lt _ (by omega)) (t % 12) (Nat.mod_lt _ (by omega))
      (by rw [← hm1]; omega) (by rw [← hm1, ← hm2]; omega)
    have hdiv := da k (a / 12) (t / 12)
      (by convert (by omega : d k (a / 12) = d k ((a + t) / 12)) using 2; omega)
      (by convert (by omega : d k ((a + t) / 12) = d k ((a + 2 * t) / 12)) using 2 <;> omega)
    rw [show t = 12 * (t / 12) by omega, pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 12 hdiv

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R1.H3 :=
  fun k => ⟨fun n => ⟨d k n, dl k n⟩, fun a t h1 h2 =>
    da k a t (congrArg Fin.val h1) (congrArg Fin.val h2)⟩
