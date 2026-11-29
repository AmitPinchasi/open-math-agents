import OMAStatements.S_mo_365386

private abbrev R0 := TrivSqZeroExt ℚ (ℕ → ℚ)

private def K (T : Set ℕ) : Ideal R0 where
  carrier := {x | x.fst = 0 ∧ ∀ n ∉ T, x.snd n = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], fun n hn => by simp [ha.2 n hn, hb.2 n hn]⟩
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], fun n hn => by simp [TrivSqZeroExt.snd_mul, hx.1, hx.2 n hn]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365386.main) := by
  intro h
  obtain ⟨I, r, _, hinf⟩ := h R0 fun k => ⟨fun i => K {(i : ℕ)},
    fun i hb => by
      have hm : (TrivSqZeroExt.inr (Pi.single (i : ℕ) 1) : R0) ∈ K {(i : ℕ)} :=
        ⟨rfl, fun n hn => Pi.single_eq_of_ne hn 1⟩
      dsimp only at hb; rw [hb, Ideal.mem_bot] at hm; simpa using congrArg (fun x : R0 => x.snd i) hm,
    iSupIndep_def.2 fun i => Disjoint.mono_right
      (show (⨆ (j : Fin k) (_ : j ≠ i), K {(j : ℕ)}) ≤ K {(i : ℕ)}ᶜ from
        iSup₂_le fun j hj _ hx => ⟨hx.1, fun n hn => hx.2 n fun h' => hj (Fin.ext (h'.symm.trans (by simpa using hn)))⟩)
      (Submodule.disjoint_def.2 fun x hx hx' => TrivSqZeroExt.ext hx.1 (funext fun n =>
        if hn : n = i then hn ▸ hx'.2 _ (by simp) else hx.2 n hn))⟩
  refine hinf ((Set.toFinite ({0, 1} : Set (Localization.Away (Ideal.Quotient.mk I r)))).subset fun e he => ?_)
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Ideal.Quotient.mk I r)) e
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  dsimp only at he ⊢; rw [IsLocalization.mk'_eq_mul_mk'_one] at he ⊢
  have hs : IsUnit (IsLocalization.mk' (Localization.Away (Ideal.Quotient.mk I r)) (1 : R0 ⧸ I) s) := by
    have key := IsLocalization.mk'_spec (Localization.Away (Ideal.Quotient.mk I r)) (1 : R0 ⧸ I) s
    rw [map_one] at key; exact IsUnit.of_mul_eq_one _ key
  by_cases hx : x.fst = 0
  · have hn : IsNilpotent x := ⟨2, by rw [sq]; exact TrivSqZeroExt.ext (by simp [hx]) (by ext; simp [TrivSqZeroExt.snd_mul, hx])⟩
    exact Or.inl (he.eq_zero_of_isNilpotent ((Commute.all _ _).isNilpotent_mul_right (hn.map ((algebraMap (R0 ⧸ I) _).comp (Ideal.Quotient.mk I)))))
  · have hu : IsUnit x := TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (Ne.isUnit hx)
    exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit (((hu.map (Ideal.Quotient.mk I)).map _).mul hs)).1 he)
