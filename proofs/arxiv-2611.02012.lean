import OMAStatements.S_arxiv_2611_02012

-- Credit: @marcusbuffett

open OMA.S_arxiv_2611_02012 Filter MeasureTheory ProbabilityTheory
open scoped Topology

private noncomputable def av (f : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, f i) / n

private lemma lo_ev {f g : ℕ → ℝ} {q a : ℝ}
    (hf : Tendsto (av f) atTop (𝓝 q)) (h : ∀ᶠ i in atTop, f i ≤ g i) (ha : a < q) :
    ∀ᶠ n in atTop, a < av g n := by
  let d i := min (g i - f i) 0
  have hd : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.congr' (h.mono fun i hi => by
    simp [d, min_eq_right (sub_nonneg.mpr hi)])
  have hda : Tendsto (av d) atTop (𝓝 0) :=
    hd.cesaro.congr fun n => by simp [av, div_eq_inv_mul]
  filter_upwards [(by simpa using hf.add hda : Tendsto (fun n => av f n + av d n) atTop (𝓝 q)).eventually_const_lt ha]
    with n hn
  refine hn.trans_le ?_
  simp only [av, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => by linarith [min_le_left (g i - f i) 0]) (Nat.cast_nonneg _)

private lemma hi_ev {f g : ℕ → ℝ} {q a : ℝ}
    (hf : Tendsto (av f) atTop (𝓝 q)) (h : ∀ᶠ i in atTop, g i ≤ f i) (ha : q < a) :
    ∀ᶠ n in atTop, av g n < a := by
  have negav (v : ℕ → ℝ) (n : ℕ) : av (fun i => -v i) n = -av v n := by simp [av, neg_div]
  have hl : Tendsto (av fun i => -f i) atTop (𝓝 (-q)) := by simpa only [funext (negav f)] using hf.neg
  filter_upwards [lo_ev (g := fun i => -g i) hl (h.mono fun _ => neg_le_neg) (neg_lt_neg ha)] with n hn
  simpa [negav] using hn

private lemma grows {N : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ n : ℕ in atTop, a < (N n : ℝ) / n) : Tendsto N atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [h, ((tendsto_const_mul_atTop_of_pos ha).2 tendsto_natCast_atTop_atTop).eventually_ge_atTop (b : ℝ),
    eventually_gt_atTop 0] with n hn hb hp
  exact_mod_cast hb.trans ((lt_div_iff₀ (by exact_mod_cast hp)).mp hn).le

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02012.main := by
  intro Ω _ μ _ U M θ G m N _ _ mono inside cont law means count
  have uu : ∀ᵐ ω ∂μ, ∀ q : ℚ, 0 < q → q < 1 →
      Tendsto (av fun i => hit (U i ω) q) atTop (𝓝 (q : ℝ)) := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 < q ∧ q < 1
    · obtain ⟨hi, hp, hd, he⟩ := law q hq.1 hq.2
      exact (he ▸ strong_law_ae_real _ hi hp hd).mono fun _ hw _ _ => hw
    · exact Eventually.of_forall fun _ a b => (hq ⟨a, b⟩).elim
  filter_upwards [uu, means, count] with ω hu hm hc
  let p i := G (M true (m + N true i ω) ω - M false (m + N false i ω) ω)
  let sel i := hit (U i ω) (p i)
  have hs (n : ℕ) : av sel n = (N true n ω : ℝ) / n := congrArg (fun t : ℝ => t / n) (hc n).1.symm
  have hc' (n : ℕ) : (N true n ω : ℝ) + N false n ω = n := by exact_mod_cast (hc n).2
  have hh {a b u : ℝ} (h : a ≤ b) : hit u a ≤ hit u b := by simp only [hit]; split_ifs <;> linarith
  have hb (j : Bool) : ∃ L H, ∀ k, L ≤ M j k ω ∧ M j k ω ≤ H := by
    obtain ⟨L, hL⟩ := (hm j).bddBelow_range; obtain ⟨H, hH⟩ := (hm j).bddAbove_range
    exact ⟨L, H, fun k => ⟨hL ⟨k, rfl⟩, hH ⟨k, rfl⟩⟩⟩
  obtain ⟨Lt, Ht, hMt⟩ := hb true; obtain ⟨Lf, Hf, hMf⟩ := hb false
  obtain ⟨lo, h0, hlo⟩ := exists_rat_btwn (inside (Lt - Hf)).1
  obtain ⟨hi, hhi, h1⟩ := exists_rat_btwn (inside (Ht - Lf)).2
  have left := lo_ev (hu lo (by exact_mod_cast h0) (by exact_mod_cast hlo.trans (inside _).2))
    (g := sel) (Eventually.of_forall fun i => hh (hlo.le.trans (mono (sub_le_sub (hMt _).1 (hMf _).2))))
    (by linarith : (lo : ℝ) / 2 < lo)
  have right := hi_ev (hu hi (by exact_mod_cast (inside _).1.trans hhi) (by exact_mod_cast h1))
    (g := sel) (Eventually.of_forall fun i => hh ((mono (sub_le_sub (hMt _).2 (hMf _).1)).trans hhi.le))
    (by linarith : (hi : ℝ) < (hi + 1) / 2)
  have tA := grows (N := fun n => N true n ω) (by linarith : 0 < (lo : ℝ) / 2) (by simpa only [hs] using left)
  have tB : Tendsto (fun n => N false n ω) atTop atTop := by
    refine grows (a := (1 - (hi : ℝ)) / 2) (by linarith) ?_
    filter_upwards [right, eventually_gt_atTop 0] with n hn hn0
    have pos : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [hs, div_lt_iff₀ pos] at hn; exact (lt_div_iff₀ pos).2 (by linarith [hc' n])
  have plim : Tendsto p atTop (𝓝 (G (θ true - θ false))) :=
    cont.tendsto.comp (((hm true).comp (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tA)).sub
      ((hm false).comp (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tB)))
  let g := G (θ true - θ false); have gl := inside (θ true - θ false)
  have l : Tendsto (av sel) atTop (𝓝 g) := tendsto_order.2
    ⟨fun a ha => by
      obtain ⟨q, hq, qg⟩ := exists_rat_btwn (max_lt ha gl.1)
      exact lo_ev (hu q (by exact_mod_cast (max_lt_iff.mp hq).2) (by exact_mod_cast qg.trans gl.2))
        ((plim.eventually_const_lt qg).mono fun _ h => hh h.le) (max_lt_iff.mp hq).1,
     fun a ha => by
      obtain ⟨q, gq, hq⟩ := exists_rat_btwn (lt_min ha gl.2)
      exact hi_ev (hu q (by exact_mod_cast gl.1.trans gq) (by exact_mod_cast (lt_min_iff.mp hq).2))
        ((plim.eventually_lt_const gq).mono fun _ h => hh h.le) (lt_min_iff.mp hq).1⟩
  refine ⟨l.congr hs, (tendsto_const_nhds.sub l).congr' ?_, by linarith⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hs]; field_simp; linarith [hc' n]
