import OMAStatements.S_mo_212017
import Mathlib

open OMA.S_mo_212017 MonoidAlgebra

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212017.main) := by
  intro h
  let G := Multiplicative (ZMod 2)
  let g : G := Multiplicative.ofAdd 1
  have ht := h G Group.fg_of_finite 1
    (fun x => by simp only [one_def, coeff_single, Finsupp.single_apply]; split_ifs <;> norm_num)
    (by simp [one_def]) g
  let f : MonoidAlgebra ℝ G := of ℝ G g - 1
  have hc : (fun n : ℕ => l1 (of ℝ G g * (1 : MonoidAlgebra ℝ G) ^ n - 1 ^ n)) = fun _ => l1 f := by
    funext n; simp [f]
  rw [hc, tendsto_const_nhds_iff] at ht
  have hf1 : f.coeff 1 = -1 := by
    simp [f, of_apply, one_def, show g ≠ 1 by decide]
  have hle : |f.coeff 1| ≤ l1 f :=
    Finset.single_le_sum (f := fun x => |f.coeff x|) (fun _ _ => abs_nonneg _)
      (Finsupp.mem_support_iff.2 (by rw [hf1]; norm_num))
  rw [ht, hf1, abs_neg, abs_one] at hle
  linarith
