import OMAStatements.S_mo_180613
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_180613.main := by
  intro Ω m0 μ _ ℱ X T N hX hT hTN
  let T' : Ω → ℕ∞ := fun ω => min (T ω) N
  have hT' : IsStoppingTime ℱ T' := hT.min_const N
  have hbd (ω) : T' ω ≤ N := min_le_right _ _
  rw [integral_congr_ae (by filter_upwards [hTN] with ω hω; simp [stoppedValue, T', min_eq_left hω] :
    (fun ω => |stoppedValue X T ω|) =ᵐ[μ] fun ω => |stoppedValue X T' ω|)]
  have hneg := hX.neg; have hY := hneg.pos
  have hXT := integrable_stoppedValue ℕ hT' hX.integrable hbd
  have hYT := integrable_stoppedValue ℕ hT' hY.integrable hbd
  have h1 := hneg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hT' (fun _ => bot_le) hbd
  have h2 := hY.expected_stoppedValue_mono hT' (isStoppingTime_const ℱ N) hbd fun _ => le_rfl
  rw [stoppedValue_const] at h1 h2
  change ∫ ω, -X 0 ω ∂μ ≤ ∫ ω, -stoppedValue X T' ω ∂μ at h1
  rw [integral_neg, integral_neg] at h1
  have hpt (ω) : |stoppedValue X T' ω| = stoppedValue X T' ω + 2 * stoppedValue ((-X)⁺) T' ω := by
    show |stoppedValue X T' ω| = stoppedValue X T' ω + 2 * max (-stoppedValue X T' ω) 0
    rcases le_total 0 (stoppedValue X T' ω) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
  simp_rw [hpt]; rw [integral_add hXT (hYT.const_mul 2), integral_const_mul]
  have a := integral_mono (hX.integrable 0) (hX.integrable 0).abs fun _ => le_abs_self _
  have b := integral_mono (hY.integrable N) (hX.integrable N).abs fun ω => max_le (neg_le_abs (X N ω)) (abs_nonneg _)
  have s0 := Finset.le_sup' (fun n => ∫ ω, |X n ω| ∂μ) (Finset.mem_range.2 (Nat.succ_pos N))
  have sN := Finset.le_sup' (fun n => ∫ ω, |X n ω| ∂μ) (Finset.mem_range.2 (Nat.lt_succ_self N))
  linarith
