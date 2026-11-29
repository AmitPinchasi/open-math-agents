import OMAStatements.S_arxiv_2603_08311

open OMA.S_arxiv_2603_08311

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08311.main := by
  intro n E i j S he _ hpos
  have dc (A B : Mat n) (s t : ℝ) (k l : Fin n) :
      diffusion S (s • A + t • B) k l = s * diffusion S A k l + t * diffusion S B k l := by
    simp [diffusion, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add]; ring
  constructor
  · rintro ⟨B, hb, fb, hz⟩
    obtain ⟨A, ha, fa⟩ := hpos
    obtain ⟨u, hu⟩ := (Set.finite_range fun kl : Fin n × Fin n => A kl.1 kl.2 / B kl.1 kl.2).bddAbove
    obtain ⟨v, hv⟩ := (Set.finite_range fun k : Fin n => diffusion S A k k / diffusion S B k k).bddAbove
    let r := max u v + 1
    have hC : compatible S (r • B + (-1 : ℝ) • A) ∧ full E (r • B + (-1 : ℝ) • A) := by
      refine ⟨⟨fun k => ?_, fun k l hkl => by rw [dc, hb.2 k l hkl, ha.2 k l hkl]; ring⟩,
        fun k l => ⟨fun h => ?_, fun hE h => ?_⟩⟩
      · rw [dc]
        have hlt : diffusion S A k k / diffusion S B k k < r :=
          lt_of_le_of_lt (hv ⟨k, rfl⟩) (by dsimp [r]; linarith [le_max_right u v])
        have := (div_lt_iff₀ (hb.1 k)).mp hlt
        linarith
      · by_contra hE
        have hA : A k l = 0 := by_contra fun hn => hE ((fa k l).mp hn)
        exact h (by simp [fb k l hE, hA])
      · by_cases hB : B k l = 0
        · exact (fa k l).mpr hE (by simpa [hB] using h)
        · have hlt : A k l / B k l < r :=
            lt_of_le_of_lt (hu ⟨(k, l), rfl⟩) (by linarith [le_max_left u v])
          have h' : r * B k l + -A k l = 0 := by simpa using h
          exact hlt.ne ((div_eq_iff hB).mpr (by linarith))
    have hCij : (r • B + (-1 : ℝ) • A) i j = -A i j := by simp [hz]
    rcases lt_or_gt_of_ne ((fa i j).mpr he) with hlt | hgt
    · exact ⟨⟨_, hC.1, hC.2, by linarith⟩, ⟨A, ha, fa, hlt⟩⟩
    · exact ⟨⟨A, ha, fa, hgt⟩, ⟨_, hC.1, hC.2, by linarith⟩⟩
  · rintro ⟨⟨A, ha, fa, ap⟩, ⟨B, hb, fb, bn⟩⟩
    refine ⟨(-B i j) • A + A i j • B,
      ⟨fun k => by rw [dc]; exact add_pos (mul_pos (neg_pos.mpr bn) (ha.1 k)) (mul_pos ap (hb.1 k)),
       fun k l hkl => by rw [dc, ha.2 k l hkl, hb.2 k l hkl]; ring⟩,
      fun k l h => by
        have hA : A k l = 0 := by_contra fun hn => h ((fa k l).mp hn)
        have hB : B k l = 0 := by_contra fun hn => h ((fb k l).mp hn)
        simp [hA, hB],
      by simp; ring⟩
