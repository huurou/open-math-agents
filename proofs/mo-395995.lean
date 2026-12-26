import OMAStatements.S_mo_395995

open MeasureTheory Set
open scoped ENNReal

private lemma master (e : ℝ → ℝ≥0∞) (g : ℝ → ℝ → ℝ≥0∞) (he : Measurable e)
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), e (x + y) * g x y
      = ∫⁻ s in Ioi (0 : ℝ), e s * ∫⁻ x in Ioo 0 s, g x (s - x) := by
  set F : ℝ → ℝ → ℝ≥0∞ := fun x s => {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}.indicator
    (fun p => e p.2 * g p.1 (p.2 - p.1)) (x, s) with hF
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hfm : Measurable (fun p : ℝ × ℝ => e p.2 * g p.1 (p.2 - p.1)) :=
    (he.comp measurable_snd).mul
      (hg.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst)))
  have hFm : Measurable (Function.uncurry F) := hfm.indicator hset
  have L : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), e (x + y) * g x y
      = ∫⁻ x, ∫⁻ s, F x s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_left_eq_self (fun s => F x s) x]
      refine lintegral_congr fun y => ?_
      by_cases hy : 0 < y
      · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
        simp only [hF]
        rw [indicator_of_mem]
        · simp
        · exact ⟨hx, by simpa using hy⟩
      · rw [indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
        simp only [hF]
        rw [indicator_of_notMem]
        intro h
        exact hy (by simpa using h.2)
    · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]
      symm
      have : ∀ s, F x s = 0 := by
        intro s
        simp only [hF]
        rw [indicator_of_notMem]
        exact fun h => hx h.1
      simp [this]
  have R : ∫⁻ s in Ioi (0 : ℝ), e s * ∫⁻ x in Ioo 0 s, g x (s - x)
      = ∫⁻ s, ∫⁻ x, F x s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    have hF' : (fun x => F x s) = (Ioo 0 s).indicator (fun x => e s * g x (s - x)) := by
      funext x
      simp only [hF]
      by_cases h : 0 < x ∧ x < s
      · rw [indicator_of_mem (by exact h), indicator_of_mem (show x ∈ Ioo 0 s from h)]
      · rw [indicator_of_notMem (by exact h), indicator_of_notMem (show x ∉ Ioo 0 s from h)]
    rw [hF', lintegral_indicator measurableSet_Ioo]
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs), lintegral_const_mul]
      exact hg.comp (measurable_id.prodMk (measurable_const.sub measurable_id))
    · rw [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs), Ioo_eq_empty hs]
      simp
  rw [L, R]
  exact lintegral_lintegral_swap hFm.aemeasurable

private lemma slice_exp (z1 z2 s : ℝ) (h : z1 ≠ z2) (hs : 0 ≤ s) :
    ∫⁻ x in Ioo 0 s, ENNReal.ofReal (Real.exp (-(z1 * x + z2 * (s - x))))
      = ENNReal.ofReal ((Real.exp (-(z2 * s)) - Real.exp (-(z1 * s))) / (z1 - z2)) := by
  have hd : z1 - z2 ≠ 0 := sub_ne_zero.2 h
  have hc : Continuous fun x : ℝ => Real.exp (-(z1 * x + z2 * (s - x))) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc (a := 0) (b := s)).mono_set Ioo_subset_Icc_self)
    (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs]
  have hderiv : ∀ x ∈ uIcc 0 s, HasDerivAt
      (fun x => -Real.exp (-(z1 * x + z2 * (s - x))) / (z1 - z2))
      (Real.exp (-(z1 * x + z2 * (s - x)))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => -(z1 * x + z2 * (s - x))) (-(z1 - z2)) x := by
      have := (((hasDerivAt_id x).const_mul z1).add
        (((hasDerivAt_id x).const_sub s).const_mul z2)).neg
      refine this.congr_deriv ?_
      ring
    have h2 := (h1.exp.neg).div_const (z1 - z2)
    refine h2.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
  have e1 : -(z1 * s + z2 * (s - s)) = -(z1 * s) := by ring
  have e2 : -(z1 * 0 + z2 * (s - 0)) = -(z2 * s) := by ring
  rw [e1, e2]
  ring

private lemma join (f : ℝ → ℝ) (hf : Measurable f) (h0 : ∀ s, 0 ≤ f s) (z1 z2 : ℝ)
    (h : z1 ≠ z2)
    (i1 : IntegrableOn (fun s => Real.exp (-(z1 * s)) * f s) (Ioi 0))
    (i2 : IntegrableOn (fun s => Real.exp (-(z2 * s)) * f s) (Ioi 0)) :
    ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(z1 * x + z2 * y))) * ENNReal.ofReal (f (x + y))
      = ENNReal.ofReal
          (-((∫ s in Ioi (0 : ℝ), Real.exp (-(z1 * s)) * f s)
            - ∫ s in Ioi (0 : ℝ), Real.exp (-(z2 * s)) * f s) / (z1 - z2)) := by
  have hm := master (fun s => ENNReal.ofReal (f s))
    (fun x y => ENNReal.ofReal (Real.exp (-(z1 * x + z2 * y))))
    hf.ennreal_ofReal
    (by
      refine Measurable.ennreal_ofReal ?_
      exact Continuous.measurable (by fun_prop))
  have hcomm : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(z1 * x + z2 * y))) * ENNReal.ofReal (f (x + y))
      = ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal (f (x + y)) * ENNReal.ofReal (Real.exp (-(z1 * x + z2 * y))) := by
    simp only [mul_comm]
  rw [hcomm, hm]
  have i3 : IntegrableOn (fun s =>
      (Real.exp (-(z2 * s)) * f s - Real.exp (-(z1 * s)) * f s) / (z1 - z2)) (Ioi 0) :=
    (Integrable.sub i2 i1).div_const _
  have hnn : ∀ s ∈ Ioi (0 : ℝ),
      0 ≤ (Real.exp (-(z2 * s)) * f s - Real.exp (-(z1 * s)) * f s) / (z1 - z2) := by
    intro s hs
    have hs' : 0 < s := hs
    rw [← sub_mul, mul_div_right_comm]
    refine mul_nonneg ?_ (h0 s)
    rcases lt_or_gt_of_ne h with hlt | hgt
    · refine div_nonneg_of_nonpos ?_ (by linarith)
      have : Real.exp (-(z2 * s)) ≤ Real.exp (-(z1 * s)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hlt.le hs'.le
        linarith
      linarith
    · refine div_nonneg ?_ (by linarith)
      have : Real.exp (-(z1 * s)) ≤ Real.exp (-(z2 * s)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hgt.le hs'.le
        linarith
      linarith
  have hval : -((∫ s in Ioi (0 : ℝ), Real.exp (-(z1 * s)) * f s)
        - ∫ s in Ioi (0 : ℝ), Real.exp (-(z2 * s)) * f s) / (z1 - z2)
      = ∫ s in Ioi (0 : ℝ),
        (Real.exp (-(z2 * s)) * f s - Real.exp (-(z1 * s)) * f s) / (z1 - z2) := by
    rw [integral_div, integral_sub i2 i1, neg_sub]
  rw [hval, ofReal_integral_eq_lintegral_ofReal i3
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnn))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  rw [slice_exp z1 z2 s h hs'.le, ← ENNReal.ofReal_mul (h0 s)]
  congr 1
  ring

private lemma mono (n : ℕ) (z : ℝ) (hz : 0 < z) :
    ∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-(z * x)) = (n.factorial : ℝ) / z ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := z)
    (by positivity) hz
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h, Real.Gamma_nat_eq_factorial]
  have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [this, Real.rpow_natCast, one_div, inv_pow]
  ring

private lemma beta_nat (a b : ℕ) (s : ℝ) (hs : 0 ≤ s) :
    ∫ x in (0 : ℝ)..s, x ^ a * (s - x) ^ b
      = (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) * s ^ (a + b + 1) := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp
  have h1 := Complex.betaIntegral_scaled ((a : ℂ) + 1) ((b : ℂ) + 1) hs'
  have h2 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ) + 1) (t := (b : ℂ) + 1)
    (by simp; positivity) (by simp; positivity)
  have h3 : (a : ℂ) + 1 + ((b : ℂ) + 1) = ((a + b + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [h3, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial] at h2
  have h4 : ((a + b + 1 : ℕ) : ℂ) + 1 - 1 = ((a + b + 1 : ℕ) : ℂ) := by ring
  rw [h3, h4, Complex.cpow_natCast] at h1
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at h1
  have h5 : ((∫ x in (0 : ℝ)..s, x ^ a * (s - x) ^ b : ℝ) : ℂ)
      = ∫ x in (0 : ℝ)..s, (x : ℂ) ^ a * ((s : ℂ) - x) ^ b := by
    rw [← intervalIntegral.integral_ofReal]
    push_cast
    rfl
  have h6 : (((a + b + 1).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero _)
  have h7 : Complex.betaIntegral ((a : ℂ) + 1) ((b : ℂ) + 1)
      = (a.factorial * b.factorial : ℂ) / ((a + b + 1).factorial : ℂ) := by
    rw [eq_div_iff h6, h2, mul_comm]
  rw [h7] at h1
  apply Complex.ofReal_injective
  rw [h5, h1]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_395995.main := by
  refine ⟨master, ?_, join, mono, beta_nat⟩
  intro g hg z
  rw [← master (fun s => ENNReal.ofReal (Real.exp (-(z * s)))) g
    (by
      refine Measurable.ennreal_ofReal ?_
      exact Continuous.measurable (by fun_prop)) hg]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [mul_add]
