import OMAStatements.S_mo_97530
import Mathlib

open OMA.S_mo_97530

theorem OMA.solution : type_of% @OMA.S_mo_97530.main := by
  have rG : t⁻¹ * y * t = y ^ 2 := by
    have h : PresentedGroup.mk relsG (ft⁻¹ * fy * ft * (fy ^ 2)⁻¹) = 1 := PresentedGroup.one_of_mem (by simp [relsG])
    simp only [map_mul, map_inv, map_pow] at h; exact mul_inv_eq_one.1 h
  have rB : (PresentedGroup.of 1 : BS)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 = (PresentedGroup.of 0) ^ 2 := by
    have h : PresentedGroup.mk relsBS (bt⁻¹ * by' * bt * (by' ^ 2)⁻¹) = 1 := PresentedGroup.one_of_mem (by simp [relsBS])
    simp only [map_mul, map_inv, map_pow] at h; exact mul_inv_eq_one.1 h
  let φ : BS →* G := PresentedGroup.toGroup (f := ![y, t]) (by rintro _ rfl; simp [bt, by', rG])
  let ψ : G →* BS := PresentedGroup.toGroup (f := ![1, PresentedGroup.of 0, PresentedGroup.of 1]) (by
    rintro _ (rfl | rfl | rfl) <;> simp [fx, fy, ft, rB])
  have hcomp : ψ.comp φ = .id BS := PresentedGroup.ext fun i => by fin_cases i <;> simp [φ, ψ, y, t]
  have hr : φ.range = Subgroup.closure ({y, t} : Set G) := by
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure]
    congr 1; ext g; simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i <;> simp [φ],
      by rintro (rfl | rfl); exacts [⟨_, ⟨0, rfl⟩, by simp [φ]⟩, ⟨_, ⟨1, rfl⟩, by simp [φ]⟩]⟩
  refine ⟨(MonoidHom.ofInjective fun a b h => ?_).trans (MulEquiv.subgroupCongr hr),
    by show φ (PresentedGroup.of 0) = y; simp [φ], by show φ (PresentedGroup.of 1) = t; simp [φ]⟩
  have h2 : (ψ.comp φ) a = (ψ.comp φ) b := congrArg ψ h
  rwa [hcomp] at h2
