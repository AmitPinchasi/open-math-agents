import OMAStatements.S_mo_227785
import Mathlib

open Filter OMA.S_mo_227785

private abbrev R := (cofinite : Filter ℕ).Germ (ZMod 2)

private lemma idem (x : R) : IsIdempotentElem x :=
  Filter.Germ.inductionOn x fun f => by
    show ((f : R) * f) = f
    rw [← Filter.Germ.coe_mul]; congr 1; ext n
    exact (by decide : ∀ z : ZMod 2, z * z = z) (f n)

theorem OMA.solution : type_of% @OMA.S_mo_227785.main := by
  classical
  refine fun H => one_ne_zero (H R 1 fun e he => False.elim ?_)
  induction e using Filter.Germ.inductionOn with | h φ =>
  obtain ⟨-, hne, hsp⟩ := he
  have hp : {n | φ n ≠ 0}.Infinite := by
    rwa [Ne, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq, EventuallyEq, eventually_cofinite, Set.not_finite] at hne
  let u := Nat.nth (φ · ≠ 0)
  have hu : Function.Injective u := Nat.nth_injective hp
  have hm : ∀ k, φ (u k) ≠ 0 := Nat.nth_mem_of_infinite hp
  let T : Set ℕ := Set.range fun k => u (2 * k)
  let f (n : ℕ) : ZMod 2 := if n ∈ T then φ n else 0
  let g (n : ℕ) : ZMod 2 := if n ∈ T then 0 else φ n
  have nz (ψ : ℕ → ZMod 2) (s : ℕ → ℕ) (hs : Function.Injective s) (hψ : ∀ k, ψ (u (s k)) ≠ 0) : (ψ : R) ≠ 0 := by
    rw [Ne, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq, EventuallyEq, eventually_cofinite, Set.not_finite]
    exact (Set.infinite_range_of_injective (hu.comp hs)).mono (by rintro _ ⟨k, rfl⟩; exact hψ k)
  have hfg : (f : R) * g = 0 := by
    rw [← Filter.Germ.coe_mul, ← Filter.Germ.coe_zero]; congr 1; ext n; dsimp [f, g]; split_ifs <;> simp
  have hsum : (φ : R) = f + g := by
    rw [← Filter.Germ.coe_add]; congr 1; ext n; dsimp [f, g]; split_ifs <;> simp
  exact (hsp f g (idem _) (idem _) hfg (mul_comm (f : R) g ▸ hfg) hsum).elim
    (nz f (fun k => 2 * k) (fun _ _ (h : 2 * _ = 2 * _) => by omega) fun k => by simp [f, T]; exact hm _)
    (nz g (fun k => 2 * k + 1) (fun _ _ (h : 2 * _ + 1 = 2 * _ + 1) => by omega) fun k => by
      simp [g, show u (2 * k + 1) ∉ T by rintro ⟨j, hj⟩; have := hu hj; omega]; exact hm _)
