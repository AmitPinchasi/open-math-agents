import OMAStatements.S_mo_279531

open MeasureTheory ProbabilityTheory OMA.S_mo_279531

theorem OMA.solution : type_of% @OMA.S_mo_279531.main := by
  intro Ω _ μ _ n c X Y hX hY t ht
  refine le_min measureReal_le_one ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [dotProduct, not_lt.mpr ht]
  let s := Real.sqrt (t / n)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = t / n := Real.sq_sqrt (by positivity)
  let bad (Z : Ω → Fin n → ℝ) (i : Fin n) := {ω | s < |Z ω i|}
  have ub (Z : Ω → Fin n → ℝ) (hZ : DirectionalMGF μ c Z) :
      μ.real (⋃ i, bad Z i) ≤ n * (2 * Real.exp (-s ^ 2 / (2 * (c : ℝ)))) := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (g := fun _ => 2 * Real.exp (-s ^ 2 / (2 * (c : ℝ)))) fun i _ => ?_).trans_eq (by simp))
    have hns : (∑ j : Fin n, ‖(Pi.single i 1 : Fin n → ℝ) j‖₊ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
    have hmgf : HasSubgaussianMGF (fun ω => Z ω i) c μ := by
      simpa only [single_dotProduct, one_mul, hns, mul_one] using hZ (Pi.single i 1)
    have hsub : bad Z i ⊆ {ω | s ≤ Z ω i} ∪ {ω | s ≤ -Z ω i} := fun ω (hω : s < |Z ω i|) => by
      rcases lt_or_ge (Z ω i) 0 with h | h
      · exact .inr (show s ≤ -Z ω i by rw [abs_of_neg h] at hω; linarith)
      · exact .inl (show s ≤ Z ω i by rw [abs_of_nonneg h] at hω; linarith)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
      (by simpa only [Pi.neg_apply, two_mul] using add_le_add (hmgf.measure_ge_le hs) (hmgf.neg.measure_ge_le hs)))
  have hcont : {ω | t < |X ω ⬝ᵥ Y ω|} ⊆ (⋃ i, bad X i) ∪ ⋃ i, bad Y i := fun ω hω => by
    by_contra hu
    have hx : ∀ i, |X ω i| ≤ s := by simpa [bad, not_lt] using (not_or.mp hu).1
    have hy : ∀ i, |Y ω i| ≤ s := by simpa [bad, not_lt] using (not_or.mp hu).2
    have hb : |X ω ⬝ᵥ Y ω| ≤ t :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ => s ^ 2) fun i _ => by
        rw [abs_mul, sq]; exact mul_le_mul (hx i) (hy i) (abs_nonneg _) hs).trans_eq
        (by simp [hs2, mul_div_cancel₀, Nat.cast_ne_zero.mpr hn])
    exact hb.not_gt hω
  refine (measureReal_mono hcont).trans ((measureReal_union_le _ _).trans ((add_le_add (ub X hX) (ub Y hY)).trans_eq ?_))
  rw [hs2, show -(t / n) / (2 * (c : ℝ)) = -t / (2 * n * (c : ℝ)) by rw [neg_div, div_div]; ring]; ring
