import OMAStatements.S_mo_266123
import Mathlib

-- Credit: @yhay81

open MeasureTheory Set OMA.S_mo_266123 Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_266123.main := by
  intro n f hf a
  let Q : Set (Fin n → ℝ) := cube 0 1
  have hQc : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hI {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) : IntegrableOn g Q :=
    hg.continuousOn.integrableOn_compact hQc
  have havg {d : ℝ} (hd : 0 < d) : OMA.S_mo_266123.average f a d = ∫ u in Q, f (a + d • u) := by
    have hsh : (a + ·) ⁻¹' cube a d = cube 0 d := by
      ext x; simp only [cube, mem_preimage, mem_pi, mem_univ, true_implies, mem_Icc, Pi.add_apply, Pi.zero_apply]
      exact forall_congr' fun i => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    have hsm : d • Q = cube 0 d := by
      ext x; rw [mem_smul_set_iff_inv_smul_mem₀ hd.ne']
      simp only [Q, cube, mem_pi, mem_univ, true_implies, mem_Icc, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_sub, zero_add]
      refine forall_congr' fun i => ?_
      rw [le_inv_mul_iff₀ hd, inv_mul_le_iff₀ hd]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hv : (volume (cube a d)).toReal = d ^ n := by
      rw [cube, pi_univ_Icc, Real.volume_Icc_pi_toReal fun _ => by linarith]
      simp [show ∀ i : Fin n, a i + d / 2 - (a i - d / 2) = d from fun _ => by ring]
    have h1 := ((measurePreserving_add_left volume a).setIntegral_preimage_emb
      (measurableEmbedding_addLeft a) f (cube a d)).symm
    have h2 := Measure.setIntegral_comp_smul_of_pos volume (fun x => f (a + x)) Q hd
    rw [hsh] at h1; rw [hsm, Module.finrank_fin_fun] at h2
    unfold OMA.S_mo_266123.average
    rw [hv, h1, h2, smul_eq_mul]
  intro d1 hd1 d2 hd2 h12
  simp only [mem_Ioi] at hd1 hd2; dsimp only
  rw [havg hd1, havg hd2]
  let t := d1 / d2
  have ht0 : 0 < t := div_pos hd1 hd2
  have ht1 : t ≤ 1 := (div_le_one hd2).2 h12
  have hpq : (1 + t) / 2 + (1 - t) / 2 = 1 := by ring
  have hpt (u : Fin n → ℝ) : f (a + d1 • u) ≤
      (1 + t) / 2 * f (a + d2 • u) + (1 - t) / 2 * f (a + d2 • -u) := by
    have hc := hf.2 (mem_univ (a + d2 • u)) (mem_univ (a + d2 • -u)) (by linarith) (by linarith) hpq
    have he : ((1 + t) / 2) • (a + d2 • u) + ((1 - t) / 2) • (a + d2 • -u) = a + d1 • u := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, t]
      field_simp [hd2.ne']; ring
    rw [he] at hc; simpa [smul_eq_mul] using hc
  have c1 : Continuous fun u : Fin n → ℝ => f (a + d2 • u) := by fun_prop
  have c2 : Continuous fun u : Fin n → ℝ => f (a + d2 • -u) := by fun_prop
  have hmono := setIntegral_mono_on (hI (by fun_prop)) (((hI c1).const_mul _).add ((hI c2).const_mul _))
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun u _ => hpt u
  have hsym : ∫ u in Q, f (a + d2 • -u) = ∫ u in Q, f (a + d2 • u) := by
    have hn := (Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))).setIntegral_preimage_emb
      (MeasurableEquiv.neg (Fin n → ℝ)).measurableEmbedding (fun u => f (a + d2 • u)) Q
    have hQneg : (fun u : Fin n → ℝ => -u) ⁻¹' Q = Q := by
      ext u; simp only [Q, cube, mem_preimage, mem_pi, mem_univ, true_implies, mem_Icc, Pi.neg_apply, Pi.zero_apply]
      exact forall_congr' fun _ => ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
    rwa [hQneg] at hn
  dsimp only [Pi.add_apply] at hmono
  rwa [integral_add ((hI c1).const_mul _) ((hI c2).const_mul _),
    integral_const_mul, integral_const_mul, hsym, ← add_mul, hpq, one_mul] at hmono
