import OMAStatements.S_mo_144940
import Mathlib

open scoped TensorProduct
open OMA.S_mo_144940

theorem OMA.solution : type_of% @OMA.S_mo_144940.main := by
  intro N _ hN V _ _ ρ hρ f hf
  let g0 : Matrix.specialOrthogonalGroup (Fin N) ℝ := ⟨-1, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    exact ⟨by simp, by rw [Matrix.det_neg]; simp [hN.neg_one_pow]⟩⟩
  let T := ρ g0
  have hT2 (v : V) : T (T v) = v := by
    simpa [T, map_mul] using congrArg (· v) (congrArg ρ (show g0 * g0 = 1 by ext1; simp [g0]))
  have hTT : TensorProduct.map T T = .id := by
    rcases hρ.2 (LinearMap.ker (T - 1)) fun g v hv => by
        have hc := congrArg (· v) (congrArg ρ (show g0 * g = g * g0 by ext1; simp [g0]))
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv ⊢
        simpa [T, map_mul, hv] using hc with h | h
    · have hn : T = -.id := LinearMap.ext fun v => eq_neg_of_add_eq_zero_left <|
        (Submodule.mem_bot ℂ).1 <| h ▸ show T v + v ∈ LinearMap.ker (T - 1) by
          simp [LinearMap.mem_ker, hT2]; abel
      rw [hn]; exact TensorProduct.ext' fun x y => by simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    · have hid : T = .id := LinearMap.ext fun v => by
        have hm : v ∈ LinearMap.ker (T - 1) := by rw [h]; trivial
        exact sub_eq_zero.1 hm
      rw [hid]; exact TensorProduct.map_id
  refine LinearMap.ext fun v => ?_
  have h1 := hf g0 v
  have hm : ((-1 : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ)) = -1 := by
    ext a b; by_cases hab : a = b <;> simp [hab]
  rw [show ρ g0 = T from rfl, hTT, LinearMap.id_apply] at h1
  simp only [fundamental, g0, hm, Matrix.neg_mulVec, Matrix.one_mulVec, map_neg] at h1
  exact (smul_eq_zero.1 (show (2 : ℂ) • f v = 0 by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h1.symm)).resolve_left two_ne_zero
