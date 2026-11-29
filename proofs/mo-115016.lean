import OMAStatements.S_mo_115016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115016.main := by
  refine ⟨fun I _ G _ _ _ _ _ f hf => ?_, ?_⟩
  · rw [show {x : ∀ i, G i | ∀ i j (h : i ≤ j), f i j h (x j) = x i} =
      ⋂ i, ⋂ j, ⋂ h : i ≤ j, {x | f i j h (x j) = x i} by ext; simp]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h =>
      isClosed_eq ((hf i j h).comp (continuous_apply j)) (continuous_apply i)).isCompact
  · let V := ℕ →₀ ZMod 2
    let _ : TopologicalSpace V := ⊥
    let _ : DiscreteTopology V := ⟨rfl⟩
    let K (n : ℕ) : AddSubgroup V := (Finsupp.supported (ZMod 2) (ZMod 2) (Set.Iio n)).toAddSubgroup
    have memK {n : ℕ} {v : V} : v ∈ K n ↔ ∀ i ≥ n, v i = 0 := by
      change v ∈ Finsupp.supported (ZMod 2) (ZMod 2) (Set.Iio n) ↔ _
      rw [Finsupp.mem_supported]
      exact ⟨fun h i hi => by_contra fun hn => not_lt_of_ge hi (h (Finsupp.mem_support_iff.2 hn)),
        fun h i hi => lt_of_not_ge fun hni => Finsupp.mem_support_iff.1 hi (h i hni)⟩
    refine ⟨K, fun _ _ h _ hv => memK.2 fun i hi => memK.1 hv i (h.trans hi), fun n => ?_, fun v => ?_,
      fun _ => ⟨fun _ _ => isOpen_discrete _, fun _ => isOpen_discrete _⟩, fun hc => ?_⟩
    · refine Set.Finite.isCompact (Set.finite_coe_iff.2 <| Finite.of_injective (fun x : K n => fun i : Fin n => x.1 i) fun a b h => ?_)
      ext i; by_cases hi : i < n
      · exact congrFun h ⟨i, hi⟩
      · exact (memK.1 a.2 i (le_of_not_gt hi)).trans (memK.1 b.2 i (le_of_not_gt hi)).symm
    · exact ⟨v.support.sup id + 1, memK.2 fun i hi => by_contra fun hn =>
        not_le_of_gt hi (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hn))⟩
    · let _ := hc
      have : Infinite V := Infinite.of_injective (fun i => Finsupp.single i (1 : ZMod 2)) (Finsupp.single_left_injective (by decide))
      exact Set.infinite_univ.not_finite (isCompact_iff_finite.1 (isCompact_univ (X := V)))
