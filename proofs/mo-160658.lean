import OMAStatements.S_mo_160658
import Mathlib

open OMA.S_mo_160658 MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160658.main) := by
  classical
  intro h
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P := bernoulliMeasure (false, true) (true, false) p
  let F (z : Bool × Bool) : Bool × ProbabilityMeasure Bool := (z.1, diracProba (z.1 && z.2))
  let A (n : ℕ) : Set Bool := if n = 0 then Set.univ else {true}
  have hgen : MeasurableSpace.generateFrom (Set.range A) = Bool.instMeasurableSpace :=
    le_antisymm (MeasurableSpace.generateFrom_le fun s _ => (Set.to_countable s).measurableSet) fun S _ => by
      have ht : MeasurableSet[MeasurableSpace.generateFrom (Set.range A)] ({true} : Set Bool) :=
        MeasurableSpace.measurableSet_generateFrom ⟨1, by simp [A]⟩
      by_cases h0 : false ∈ S <;> by_cases h1 : true ∈ S
      · exact (Set.ext fun b => by cases b <;> simp [h0, h1] : S = Set.univ) ▸ @MeasurableSet.univ Bool (MeasurableSpace.generateFrom (Set.range A))
      · exact (Set.ext fun b => by cases b <;> simp [h0, h1] : S = ({true} : Set Bool)ᶜ) ▸ ht.compl
      · exact (Set.ext fun b => by cases b <;> simp [h0, h1] : S = {true}) ▸ ht
      · exact (Set.ext fun b => by cases b <;> simp [h0, h1] : S = ∅) ▸ @MeasurableSet.empty Bool (MeasurableSpace.generateFrom (Set.range A))
  have fm (S B : Set Bool) (q : Bool → ProbabilityMeasure Bool) :
      (∫ x in S, (q x).toMeasure.real B ∂P.map Prod.fst) =
        (if false ∈ S then (q false).toMeasure.real B else 0) / 2 +
        (if true ∈ S then (q true).toMeasure.real B else 0) / 2 := by
    rw [← integral_indicator (Set.to_countable S).measurableSet]
    simp only [P, map_bernoulliMeasure, integral_bernoulliMeasure, p, smul_eq_mul]
    by_cases h0 : false ∈ S <;> by_cases h1 : true ∈ S <;> simp [Set.indicator, h0, h1] <;> ring
  obtain ⟨q, _, hq, hcond⟩ := h Bool Bool (Set.range F) P A
    (analyticSet_range_of_polishSpace (continuous_of_discreteTopology : Continuous F)) hgen fun k =>
      ⟨fun x => diracProba (x && decide (k = 0)),
        fun _ _ => by let _ : MeasurableSpace (ProbabilityMeasure Bool) := borel _; exact (measurable_of_countable _).aemeasurable,
        fun x => ⟨(x, decide (k = 0)), rfl⟩,
        fun B _ => by
          rw [fm, show P = _ from rfl, bernoulliMeasure_real_apply p (Set.to_countable _).measurableSet]
          by_cases hk : k = 0 <;> by_cases hf : false ∈ B <;> by_cases ht : true ∈ B <;>
            norm_num [A, hk, hf, ht, Measure.real, diracProba, Set.indicator, p]⟩
  obtain ⟨⟨s, t⟩, he⟩ := hq false
  obtain rfl : s = false := congrArg Prod.fst he
  have hq0 : q false = diracProba false := by simpa [F] using (congrArg Prod.snd he).symm
  have hc := hcond {false} (measurableSet_singleton _) {true} (measurableSet_singleton _)
  rw [fm, hq0] at hc
  simp [P, diracProba, Measure.real, Set.indicator, p] at hc
