import OMAStatements.S_mo_500240
import Mathlib

open OMA.S_mo_500240

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500240.main) := by
  intro h
  let S : Finset (ℝ × ℝ) := {(5, 0), (-3, 4), (-3, -4), (-4, 0)}
  have hsm : IsSmallestEnclosing S (0, 0) 5 := ⟨fun p hp => by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩,
    fun c r hc => by
      have sq_of {p : ℝ × ℝ} (hp : p ∈ S) : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ r ^ 2 := by
        have := hc p hp; unfold edist2 at this
        nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2), Real.sqrt_nonneg ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2)]
      have hA := sq_of (by simp [S] : (5, 0) ∈ S)
      have hB := sq_of (by simp [S] : (-3, 4) ∈ S)
      have hC := sq_of (by simp [S] : (-3, -4) ∈ S)
      have hr : 0 ≤ r := (Real.sqrt_nonneg _).trans (hc (5, 0) (by simp [S]))
      nlinarith [sq_nonneg c.1, sq_nonneg c.2]⟩
  obtain ⟨p, hp, q, hq, hmax, hpc, hqc⟩ := h S ⟨(5, 0), by simp [S]⟩ (0, 0) 5 hsm
  have hpq : 9 ≤ edist2 p q := (by norm_num [edist2] : (9 : ℝ) ≤ edist2 (5, 0) (-4, 0)).trans
    (hmax (5, 0) (by simp [S]) (-4, 0) (by simp [S]))
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    (try norm_num [edist2] at hpc) <;> (try norm_num [edist2] at hqc) <;> norm_num [edist2, Real.le_sqrt] at hpq
