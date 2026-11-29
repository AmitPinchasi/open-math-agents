import OMAStatements.S_mo_353752
import Mathlib

open OMA.S_mo_353752 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353752.main) := by
  intro H
  let E : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Submodule.span ℂ {1}
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have hE {M : Matrix (Fin 2) (Fin 2) ℂ} :
      {r : ℝ | ∃ X ∈ E, opNorm X = r ∧ (1 - M * X).det = 0} =
        {r : ℝ | ∃ c : ℂ, ‖c‖ = r ∧ (1 - M * (c • 1)).det = 0} := by
    ext r; simp only [Set.mem_ofPred, E, Submodule.mem_span_singleton]
    exact ⟨fun ⟨_, ⟨c, rfl⟩, h1, h2⟩ => ⟨c, by simpa [opNorm, norm_smul] using h1, h2⟩,
      fun ⟨c, h1, h2⟩ => ⟨c • 1, ⟨c, rfl⟩, by simpa [opNorm, norm_smul] using h1, h2⟩⟩
  have hA : mu E A = 0 := by
    rw [mu, hE, show {r : ℝ | ∃ c : ℂ, ‖c‖ = r ∧ (1 - A * (c • 1)).det = 0} = ∅ by
      ext r; simp [Matrix.det_fin_two, A], Real.sInf_empty, div_zero]
  have hB : mu E B = 0 := by
    rw [mu, hE, show {r : ℝ | ∃ c : ℂ, ‖c‖ = r ∧ (1 - B * (c • 1)).det = 0} = ∅ by
      ext r; simp [Matrix.det_fin_two, B], Real.sInf_empty, div_zero]
  have hAB : mu E (A + B) = 1 := by
    rw [mu, hE, show {r : ℝ | ∃ c : ℂ, ‖c‖ = r ∧ (1 - (A + B) * (c • 1)).det = 0} = {1} by
      ext r; simp only [Set.mem_ofPred, Set.mem_singleton_iff, Matrix.det_fin_two]
      refine ⟨fun ⟨c, hc1, hc2⟩ => ?_, fun hr => ⟨1, by simp [hr], by simp [A, B]⟩⟩
      simp [A, B, sub_eq_zero] at hc2
      have hn : ‖c‖ * ‖c‖ = 1 := by rw [← norm_mul, hc2.symm, norm_one]
      nlinarith [norm_nonneg c], csInf_singleton, div_one]
  have h := H 2 E A B
  rw [hAB, hA, hB] at h
  norm_num at h
