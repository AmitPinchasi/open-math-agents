import OMAStatements.S_mo_218487
import Mathlib

open OMA.S_mo_218487

private def gl {E : Type} [DecidableEq E] {R : E → E → Prop} {q : ℕ}
    (p : Σ M : Matchings R, Remaining M (Fin q)) : Colorings R (Fin (q + 1)) :=
  ⟨fun e => if he : e ∈ p.1.1 then Fin.last q else (p.2.1 ⟨e, he⟩).castSucc, fun a b hr => by
    by_cases ha : a ∈ p.1.1 <;> by_cases hb : b ∈ p.1.1
    · exact (p.1.2 ha hb hr).elim
    · simp [ha, hb, (Fin.castSucc_ne_last _).symm]
    · simp [ha, hb, Fin.castSucc_ne_last]
    · simpa [ha, hb, Fin.castSucc_inj] using p.2.2 (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hr⟩

theorem OMA.solution : type_of% @OMA.S_mo_218487.main := by
  intro V G _ _ q
  have gl_last (p : Σ M : Matchings (conflict G), Remaining M (Fin q)) (e) :
      (gl p).1 e = Fin.last q ↔ e ∈ p.1.1 := by
    by_cases he : e ∈ p.1.1 <;> simp [gl, he, Fin.castSucc_ne_last]
  refine (Nat.card_congr (Equiv.ofBijective (gl (R := conflict G) (q := q)) ⟨?_, ?_⟩).symm).trans Nat.card_sigma
  · rintro ⟨M, g⟩ ⟨M', g'⟩ he
    obtain rfl : M = M' := Subtype.ext <| Finset.ext fun e => by
      rw [← gl_last ⟨M, g⟩, ← gl_last ⟨M', g'⟩, he]
    refine congrArg (Sigma.mk M) <| Subtype.ext <| funext fun ⟨e, heM⟩ => Fin.castSucc_injective q ?_
    simpa [gl, heM] using congrFun (congrArg Subtype.val he) e
  · intro F
    let M : Matchings (conflict G) := ⟨Finset.univ.filter fun e => F.1 e = Fin.last q,
      fun a b ha hb hr => F.2 hr ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)⟩
    refine ⟨⟨M, ⟨fun e => (F.1 e.1).castLT (Fin.lt_last_iff_ne_last.2 fun he => e.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)),
      fun a b hr he => F.2 hr (Fin.ext (by simpa using congrArg Fin.val he))⟩⟩, Subtype.ext <| funext fun e => ?_⟩
    by_cases he : e ∈ M.1
    · simp [gl, he, (Finset.mem_filter.1 he).2]
    · simp [gl, he]
