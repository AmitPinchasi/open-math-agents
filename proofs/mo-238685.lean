import OMAStatements.S_mo_238685

private theorem fdvd {R S : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    [CommRing S] [Algebra R S] [Module.Flat R S] {a b : R} (hab : IsRelPrime a b) {u v : S}
    (hr : algebraMap R S a * v = algebraMap R S b * u) : algebraMap R S a ∣ u := by
  classical
  have rel : ∑ i : Fin 2, (![a, -b] i) • (![v, u] i) = 0 := by
    simpa [Fin.sum_univ_two, Algebra.smul_def, ← sub_eq_add_neg, neg_mul] using sub_eq_zero.2 hr
  obtain ⟨k, c, y, hsum, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := S) (f := ![a, -b]) (x := ![v, u]) rel
  change algebraMap R S a ∣ ![v, u] 1; rw [hsum]
  refine Finset.dvd_sum fun j _ => ?_
  have hd : a ∣ c 1 j := hab.dvd_of_dvd_mul_left ⟨c 0 j, (sub_eq_zero.1 (by simpa [Fin.sum_univ_two, neg_mul, ← sub_eq_add_neg] using hc j)).symm⟩
  rw [Algebra.smul_def]; exact dvd_mul_of_dvd_left (map_dvd (algebraMap R S) hd) _

theorem OMA.solution : type_of% @OMA.S_mo_238685.main := by
  classical
  intro n f g h hh q
  let R := MvPolynomial (Fin n) ℂ
  let S := MvPowerSeries (Fin n) ℂ
  let φ := algebraMap R S
  have hφ (p : R) : φ p = (p : S) := by
    change MvPowerSeries.map (RingHom.id ℂ) (p : S) = p; rw [MvPowerSeries.map_id]; rfl
  have hdiv {a b : R} (hd : a ∣ b) : (a : S) ∣ (b : S) := by simpa only [← hφ] using map_dvd φ hd
  obtain ⟨hhf, hhg⟩ := (hh h).1 dvd_rfl
  refine ⟨fun hd => ⟨hd.trans (hdiv hhf), hd.trans (hdiv hhg)⟩, fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => ?_⟩
  by_cases hf : f = 0
  · exact Dvd.dvd.trans ⟨v, hv⟩ (hdiv ((hh g).2 ⟨hf ▸ dvd_zero _, dvd_rfl⟩))
  obtain ⟨a, hfa⟩ := hhf; obtain ⟨b, hgb⟩ := hhg
  have hh0 : h ≠ 0 := fun hz => hf (by simp [hfa, hz])
  have ha : a ≠ 0 := fun hz => hf (by simp [hfa, hz])
  have hab : IsRelPrime a b := fun z hza hzb =>
    isUnit_of_dvd_one ((mul_dvd_mul_iff_left hh0).1 (by simpa using (hh (h * z)).2 ⟨hfa ▸ mul_dvd_mul_left h hza, hgb ▸ mul_dvd_mul_left h hzb⟩))
  let _ : Module.Flat R S := .of_linearEquiv (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) ℂ).toLinearEquiv
  have eu : φ h * φ a = q * u := by rw [← map_mul, ← hfa, hφ]; exact hu
  have ev : φ h * φ b = q * v := by rw [← map_mul, ← hgb, hφ]; exact hv
  have hq : q ≠ 0 := fun hz => hf (MvPolynomial.coe_eq_zero_iff.1 (by simpa [hz] using hu))
  obtain ⟨w, hw⟩ := fdvd hab (mul_left_cancel₀ hq (by linear_combination φ b * eu - φ a * ev) : φ a * v = φ b * u)
  exact ⟨w, by rw [← hφ]; exact mul_right_cancel₀ (hφ a ▸ MvPolynomial.coe_eq_zero_iff.not.2 ha) (by linear_combination eu + q * hw)⟩
