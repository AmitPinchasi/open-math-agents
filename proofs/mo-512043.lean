import OMAStatements.S_mo_512043
import Mathlib

open OMA.S_mo_512043

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512043.main) := by
  intro h
  obtain ⟨V, hV, G, W, hT, hW, hleaf, Lm, Lp, hLm, hLL, hbi⟩ := h ℤ_[2]
  obtain ⟨n, hadj, hu⟩ := hleaf 0
  let u0 : V := ⟨{0}, hV 0⟩
  have hw0 : 0 < W s(u0, n) := hW _ hadj
  have hLp : 0 < Lp := hLm.trans_le hLL
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hw0 hLp) (by norm_num : (2⁻¹ : ℝ) < 1)
  let uk : V := ⟨{(2 : ℤ_[2]) ^ k}, hV _⟩
  have hne : u0 ≠ uk := fun he => pow_ne_zero k (two_ne_zero : (2 : ℤ_[2]) ≠ 0)
    (Set.singleton_eq_singleton_iff.1 (congrArg Subtype.val he)).symm
  have : Nonempty (G.Walk u0 uk) := hT.connected.preconnected u0 uk
  have wg {v : V} (p : G.Walk u0 v) (hv : u0 ≠ v) : W s(u0, n) ≤ walkWeight W p := by
    cases p with
    | nil => exact (hv rfl).elim
    | cons hp q =>
      have hq : 0 ≤ walkWeight W q := List.sum_nonneg fun a ha => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ha
        exact (hW _ (q.edges_subset_edgeSet (List.mem_map_of_mem hd))).le
      unfold walkWeight at hq ⊢
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, SimpleGraph.Dart.edge_mk, hu _ hp]
      linarith
  have hge : W s(u0, n) ≤ pathDist G W u0 uk := le_ciInf fun p => wg p hne
  have hle := (hbi 0 ((2 : ℤ_[2]) ^ k)).2
  have hd : dist (0 : ℤ_[2]) (2 ^ k) = (2⁻¹ : ℝ) ^ k := by
    rw [dist_comm, dist_zero_right]
    simpa [zpow_neg, zpow_natCast, inv_pow] using PadicInt.norm_p_pow (p := 2) k
  rw [hd] at hle
  linarith [(mul_lt_mul_of_pos_left hk hLp).trans_eq (mul_div_cancel₀ _ hLp.ne')]
