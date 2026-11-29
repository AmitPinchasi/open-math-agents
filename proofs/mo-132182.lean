import OMAStatements.S_mo_132182

open OMA.S_mo_132182

theorem OMA.solution : type_of% @OMA.S_mo_132182.main := by
  refine ⟨⟨zero_le_one, fun x y z => ?_⟩, fun r ⟨hr, h⟩ => ?_⟩
  · let u := round x; let v := round y; let w := round z
    let a : ℝ := x - u; let b : ℝ := y - v; let c : ℝ := z - w
    have ha : |a| ≤ 1 / 2 := abs_sub_round x
    have hb : |b| ≤ 1 / 2 := abs_sub_round y
    have hc : |c| ≤ 1 / 2 := abs_sub_round z
    by_contra! hf
    have far (p q r : ℤ) (hp : (p + q + r) % 2 = 0) : 1 < (x - p) ^ 2 + (y - q) ^ 2 + (z - r) ^ 2 := by
      let i := -(p + q + r) / 2; let j := p + i; let k := -r
      have hi : -i + j = p ∧ -i - j + k = q ∧ -k = r := by omega
      have h1 := hf i j k
      rw [sqDist, hi.1, hi.2.1, hi.2.2] at h1; linarith
    by_cases he : (u + v + w) % 2 = 0
    · have hh := far u v w he
      have sm {d : ℝ} (hd : |d| ≤ 1 / 2) : d ^ 2 ≤ 1 / 4 := by rw [abs_le] at hd; nlinarith
      linarith [sm ha, sm hb, sm hc]
    · let s := a ^ 2 + b ^ 2 + c ^ 2
      have sh (p q r : ℤ) (hp : (u + p + (v + q) + (w + r)) % 2 = 0) : 1 < (a - p) ^ 2 + (b - q) ^ 2 + (c - r) ^ 2 := by
        convert far (u + p) (v + q) (w + r) hp using 1; push_cast; dsimp [a, b, c]; ring
      have bd {d : ℝ} (hd : |d| ≤ 1 / 2) (hp : 2 * d < s) (hm : -(2 * d) < s) : 4 * d ^ 2 < s := by
        rw [abs_le] at hd; rcases le_total 0 d with h0 | h0 <;> nlinarith
      have ea := bd ha (by have := sh 1 0 0 (by omega); norm_num at this; dsimp [s]; linarith)
        (by have := sh (-1) 0 0 (by omega); norm_num at this; dsimp [s]; linarith)
      have eb := bd hb (by have := sh 0 1 0 (by omega); norm_num at this; dsimp [s]; linarith)
        (by have := sh 0 (-1) 0 (by omega); norm_num at this; dsimp [s]; linarith)
      have ec := bd hc (by have := sh 0 0 1 (by omega); norm_num at this; dsimp [s]; linarith)
        (by have := sh 0 0 (-1) (by omega); norm_num at this; dsimp [s]; linarith)
      dsimp [s] at ea eb ec; linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · obtain ⟨i, j, k, hijk⟩ := h 1 0 0
    let p := 1 - (-i + j); let q := -(-i - j + k); let t := k
    have hnz : p ≠ 0 ∨ q ≠ 0 ∨ t ≠ 0 := by omega
    have hd : (1 : ℤ) ≤ p ^ 2 + q ^ 2 + t ^ 2 := by
      rcases hnz with h0 | h0 | h0 <;> nlinarith [sq_pos_of_ne_zero h0, sq_nonneg p, sq_nonneg q, sq_nonneg t]
    have hdr : (1 : ℝ) ≤ p ^ 2 + q ^ 2 + t ^ 2 := by exact_mod_cast hd
    dsimp [p, q, t] at hdr; push_cast at hdr
    unfold sqDist at hijk; push_cast at hijk; nlinarith
