import OMAStatements.S_mo_432151
import Mathlib

open OMA.S_mo_432151 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432151.main) := by
  intro h
  let q : MvPolynomial ℕ ℝ →+* Coefficients := Ideal.Quotient.mk squaredVariables
  have sn (r : MvPolynomial ℕ ℝ) : ∃ (c : ℝ) (d : Coefficients), IsNilpotent d ∧ q r = q (C c) + d :=
    MvPolynomial.induction_on (motive := fun r => ∃ (c : ℝ) (d : Coefficients), IsNilpotent d ∧ q r = q (C c) + d) r
      (fun c => ⟨c, 0, .zero, by simp⟩)
      (fun _ _ ⟨c, x, hx, h1⟩ ⟨d, y, hy, h2⟩ => ⟨c + d, x + y, (Commute.all _ _).isNilpotent_add hx hy, by simp [h1, h2]; abel⟩)
      fun r i _ => ⟨0, q r * q (X i), (Commute.all _ _).isNilpotent_mul_left
        ⟨2, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)⟩, by simp⟩
  have hu (y : Coefficients) : IsUnit (y ^ 2 + 1) := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, d, hd, hr⟩ := sn r
    convert ((Commute.all _ _).isNilpotent_mul_right hd (y := 2 * q (C c) + d)).isUnit_add_left_of_commute
      ((isUnit_iff_ne_zero.2 (by positivity : c ^ 2 + 1 ≠ 0)).map (q.comp C)) (Commute.all _ _) using 1
    change q r ^ 2 + 1 = _; simp only [hr, map_add, map_pow, map_one, RingHom.comp_apply]; ring
  let x : MvPolynomial (Fin 1) Coefficients := X 0
  let p := x * (x ^ 2 + 1)
  have hm := h 1 1 (fun _ => p) x (fun _ => by simp [p, x]) fun s hz => by
    have he : eval s x * (eval s x ^ 2 + 1) = 0 := by simpa [p] using hz 0
    exact (hu (eval s x)).mul_left_eq_zero.1 he
  let aug : Coefficients →+* ℝ := Ideal.Quotient.lift squaredVariables constantCoeff fun r hr =>
    Ideal.span_le (I := RingHom.ker constantCoeff).2 (by rintro _ ⟨i, rfl⟩; change constantCoeff (X i ^ 2 : MvPolynomial ℕ ℝ) = 0; simp) hr
  let φ : MvPolynomial (Fin 1) Coefficients →+* ℂ := eval₂Hom (Complex.ofRealHom.comp aug) fun _ => .I
  exact Complex.I_ne_zero (by simpa [φ, x] using Ideal.span_le (I := RingHom.ker φ).2 (by rintro _ ⟨_, rfl⟩; change φ p = 0; simp [φ, p, x, Complex.I_sq]) hm)
