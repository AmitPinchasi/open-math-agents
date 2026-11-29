import OMAStatements.S_mo_364216
import Mathlib

open NumberField OMA.S_mo_364216

theorem OMA.solution : type_of% @OMA.S_mo_364216.main := by
  intro K _ _ _ p hp P Q hP hQ hPQ hspan
  have hPQ0 : P * Q ≠ ⊥ := hspan ▸ fun h => (mod_cast hp.ne_zero : (p : 𝓞 K) ≠ 0) (Ideal.span_singleton_eq_bot.1 h)
  have hP0 : P ≠ ⊥ := fun h => hPQ0 (by rw [h, Ideal.bot_mul])
  have hPm : P.IsMaximal := hP.isMaximal hP0
  have hQm : Q.IsMaximal := hQ.isMaximal fun h => hPQ0 (by rw [h, Ideal.mul_bot])
  have cop {I M : Ideal (𝓞 K)} (hM : M.IsMaximal) (h : ¬ I ≤ M) : IsCoprime I M :=
    Ideal.isCoprime_iff_sup_eq.2 <| by_contra fun hn => h (le_sup_left.trans_eq (hM.eq_of_le hn le_sup_right).symm)
  have hcop : IsCoprime P Q := cop hQm fun hle => hPQ (hPm.eq_of_le hQm.ne_top hle)
  obtain ⟨π, hπP, hπP2⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self P hP0 hPm.ne_top 2 le_rfl)
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 (by rw [Ideal.isCoprime_iff_sup_eq.1 hcop.pow_left]; trivial : (1 : 𝓞 K) ∈ P ^ 2 ⊔ Q)
  let α := π * f + e
  have hαP : α ∈ P := P.add_mem (Ideal.mul_mem_right _ _ hπP) (Ideal.pow_le_self two_ne_zero he)
  have hαP2 : α ∉ P ^ 2 := fun h => hπP2 <| by
    have hd : α - π ∈ P ^ 2 := by rw [show α - π = e * (1 - π) by dsimp [α]; linear_combination π * hef]; exact Ideal.mul_mem_right _ _ he
    simpa using (P ^ 2).sub_mem h hd
  have hαQ : α ∉ Q := fun h => hQm.ne_top <| (Ideal.eq_top_iff_one Q).2 <| by
    have hd : α - 1 ∈ Q := by rw [show α - 1 = f * (π - 1) by dsimp [α]; linear_combination hef]; exact Ideal.mul_mem_right _ _ hf
    simpa using Q.sub_mem h hd
  obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem P).2 hαP)
  have hm : α ∈ P * a := by rw [← ha]; exact Ideal.mem_span_singleton_self α
  have hcP : IsCoprime a P := cop hPm fun h => hαP2 (by rw [sq]; exact Ideal.mul_mono_right h hm)
  have hcQ : IsCoprime a Q := cop hQm fun h => hαQ (h (by rw [mul_comm] at hm; exact Ideal.mul_le_left hm))
  exact ⟨a, by rw [hspan, ← Ideal.isCoprime_iff_sup_eq]; exact hcP.mul_right hcQ, ⟨⟨α, by rw [mul_comm, ← ha]⟩⟩⟩
