import OMAStatements.S_mo_314877

open OMA.S_mo_314877 Filter Topology

private lemma q_pos_real (q : ℕ) (hq : 2 ≤ q) : (0 : ℝ) < q := by
  exact_mod_cast (by omega : 0 < q)

private lemma q_sub_one_pos (q : ℕ) (hq : 2 ≤ q) : (0 : ℝ) < (q : ℝ) - 1 := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

private lemma projPoints_geom (q : ℕ) (hq : 2 ≤ q) (g : ℕ) :
    ((q : ℝ) - 1) * (projPoints q g : ℝ) = (q : ℝ) ^ g - 1 := by
  unfold projPoints
  push_cast
  have h := geom_sum_mul (q : ℝ) g
  linarith

private lemma mean_eq (q : ℕ) (hq : 2 ≤ q) (g : ℕ) (hg : 2 ≤ g) :
    (projPoints q g : ℝ) * pointProb q g = poissonMean q * (1 - 1 / (q : ℝ) ^ g) := by
  have hq0 : (q : ℝ) ≠ 0 := (q_pos_real q hq).ne'
  have hq1 : (q : ℝ) - 1 ≠ 0 := (q_sub_one_pos q hq).ne'
  have hgeom := projPoints_geom q hq g
  have hN : (projPoints q g : ℝ) = ((q : ℝ) ^ g - 1) / ((q : ℝ) - 1) := by
    field_simp [hq1]
    linarith
  have hpow : (q : ℝ) ^ g = (q : ℝ) ^ 2 * (q : ℝ) ^ (g - 2) := by
    rw [← pow_add]
    congr 1
    omega
  unfold pointProb poissonMean
  rw [hN, hpow]
  field_simp [hq0, hq1]

private lemma tendsto_inv_q_pow (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun g : ℕ => 1 / (q : ℝ) ^ g) atTop (nhds 0) := by
  have hinv_lt : (1 / (q : ℝ)) < 1 := by
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_lt_one (by linarith)]
    linarith
  have hinv_nn : 0 ≤ (1 / (q : ℝ)) := by positivity
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nn hinv_lt
  simpa [one_div_pow] using h

private lemma tendsto_pointProb (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun g : ℕ => pointProb q g) atTop (nhds 0) := by
  have h := (tendsto_inv_q_pow q hq).comp (tendsto_sub_atTop_nat 2)
  simpa [pointProb, Function.comp_def] using h

private lemma tendsto_projPoints_atTop (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun g : ℕ => (projPoints q g : ℝ)) atTop atTop := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hge : ∀ g : ℕ, (g : ℝ) ≤ (projPoints q g : ℝ) := by
    intro g
    unfold projPoints
    push_cast
    calc (g : ℝ) = ∑ _i ∈ Finset.range g, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range g, (q : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        exact one_le_pow₀ (by linarith)
  exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop

private lemma tendsto_falling_ratio (q : ℕ) (hq : 2 ≤ q) (k : ℕ) :
    Tendsto (fun g : ℕ => (Nat.descFactorial (projPoints q g) k : ℝ) * (pointProb q g) ^ k)
      atTop (nhds ((poissonMean q) ^ k)) := by
  have hmean : Tendsto (fun g : ℕ => (projPoints q g : ℝ) * pointProb q g)
      atTop (nhds (poissonMean q)) := by
    have h0 := tendsto_inv_q_pow q hq
    have h1 : Tendsto (fun g : ℕ => poissonMean q * (1 - 1 / (q : ℝ) ^ g))
        atTop (nhds (poissonMean q * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simp only [sub_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with g hg
    exact (mean_eq q hq g hg).symm
  have hp0 : Tendsto (fun g : ℕ => pointProb q g) atTop (nhds 0) := tendsto_pointProb q hq
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep : Tendsto
        (fun g : ℕ =>
          ((Nat.descFactorial (projPoints q g) k : ℝ) * (pointProb q g) ^ k) *
          ((projPoints q g : ℝ) * pointProb q g - (k : ℝ) * pointProb q g))
        atTop (nhds ((poissonMean q) ^ k * (poissonMean q - (k : ℝ) * 0))) :=
      ih.mul (hmean.sub (tendsto_const_nhds.mul hp0))
    simp only [mul_zero, sub_zero, ← pow_succ] at hstep
    refine hstep.congr' ?_
    filter_upwards [tendsto_projPoints_atTop q hq |>.eventually_ge_atTop (k : ℝ)] with g hg
    have hkN : k ≤ projPoints q g := by exact_mod_cast hg
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkN, pow_succ]
    ring

private lemma tendsto_one_sub_p_pow (q : ℕ) (hq : 2 ≤ q) (k : ℕ) :
    Tendsto (fun g : ℕ => (1 - pointProb q g) ^ (projPoints q g - k))
      atTop (nhds (Real.exp (-poissonMean q))) := by
  have hmean : Tendsto (fun g : ℕ => (projPoints q g : ℝ) * pointProb q g)
      atTop (nhds (poissonMean q)) := by
    have h0 := tendsto_inv_q_pow q hq
    have h1 : Tendsto (fun g : ℕ => poissonMean q * (1 - 1 / (q : ℝ) ^ g))
        atTop (nhds (poissonMean q * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simp only [sub_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with g hg
    exact (mean_eq q hq g hg).symm
  have hp0 : Tendsto (fun g : ℕ => pointProb q g) atTop (nhds 0) := tendsto_pointProb q hq
  -- Use log((1 - p)^{N - k}) = (N - k) * log(1 - p) -> -lam
  have hlog : Tendsto (fun g : ℕ => ((projPoints q g - k : ℕ) : ℝ) * Real.log (1 - pointProb q g))
      atTop (nhds (-poissonMean q)) := by
    have hratio : Tendsto (fun x : ℝ => if x = 0 then (1 : ℝ) else Real.log (1 + x) / x)
        (nhds 0) (nhds 1) := by
      have hd : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 (0 : ℝ) := by
        have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add 1
        have hlog1 : HasDerivAt Real.log 1 (1 + (0 : ℝ)) := by
          simpa using Real.hasDerivAt_log (by norm_num : (1 + (0 : ℝ)) ≠ 0)
        simpa [Function.comp_def] using hlog1.comp (0 : ℝ) hlin
      have hslope : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        have := hd.tendsto_slope_zero
        simpa [slope_def_field, div_eq_inv_mul] using this
      rw [Metric.tendsto_nhds] at hslope ⊢
      intro ε hε
      have h := hslope ε hε
      rw [eventually_nhdsWithin_iff] at h
      filter_upwards [h] with x hx
      by_cases hx0 : x = 0
      · simp [hx0, hε]
      · simpa [hx0] using hx hx0
    have hneg_p : Tendsto (fun g : ℕ => -pointProb q g) atTop (nhds 0) := by
      simpa using hp0.neg
    have hlog_ratio : Tendsto
        (fun g : ℕ => Real.log (1 - pointProb q g) / (-pointProb q g))
        atTop (nhds 1) := by
      have hcomp := hratio.comp hneg_p
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with g _
      have hp_pos : (0 : ℝ) < pointProb q g := by
        unfold pointProb
        have := q_pos_real q hq
        positivity
      have hne : -pointProb q g ≠ 0 := by linarith
      simp [hne, sub_eq_add_neg]
    have hNk_p : Tendsto (fun g : ℕ => ((projPoints q g - k : ℕ) : ℝ) * (-pointProb q g))
        atTop (nhds (-poissonMean q)) := by
      have h1 : Tendsto (fun g : ℕ => -((projPoints q g : ℝ) * pointProb q g) + (k : ℝ) * pointProb q g)
          atTop (nhds (-poissonMean q + (k : ℝ) * 0)) :=
        hmean.neg.add (tendsto_const_nhds.mul hp0)
      simp only [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [(tendsto_projPoints_atTop q hq).eventually_ge_atTop (k : ℝ)] with g hg
      have hkN : k ≤ projPoints q g := by exact_mod_cast hg
      rw [Nat.cast_sub hkN]
      ring
    have hprod := hNk_p.mul hlog_ratio
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with g _
    have hp_pos : (0 : ℝ) < pointProb q g := by
      unfold pointProb
      have := q_pos_real q hq
      positivity
    have hne : -pointProb q g ≠ 0 := by linarith
    field_simp [hne]
  have hexp := Real.continuous_exp.tendsto (-poissonMean q) |>.comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with g hg
  have hp_lt_one : pointProb q g < 1 := by
    unfold pointProb
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have hpow : (1 : ℝ) < (q : ℝ) ^ (g - 2) := one_lt_pow₀ (by linarith) (by omega)
    rw [div_lt_one (by linarith)]
    exact hpow
  have h1p_pos : 0 < 1 - pointProb q g := by linarith
  change Real.exp (((projPoints q g - k : ℕ) : ℝ) * Real.log (1 - pointProb q g)) =
    (1 - pointProb q g) ^ (projPoints q g - k)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1p_pos]
  ring_nf

theorem OMA.solution : type_of% @OMA.S_mo_314877.main := by
  intro q hq
  have hq0 : (q : ℝ) ≠ 0 := (q_pos_real q hq).ne'
  have hq1 : (q : ℝ) - 1 ≠ 0 := (q_sub_one_pos q hq).ne'
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hmean : Tendsto (fun g : ℕ => (projPoints q g : ℝ) * pointProb q g)
      atTop (nhds (poissonMean q)) := by
    have h0 := tendsto_inv_q_pow q hq
    have h1 : Tendsto (fun g : ℕ => poissonMean q * (1 - 1 / (q : ℝ) ^ g))
        atTop (nhds (poissonMean q * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub h0)
    simp only [sub_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with g hg
    exact (mean_eq q hq g hg).symm
  refine ⟨?_, ?_, projPoints_geom q hq, mean_eq q hq, ?_, hmean, ?_, ?_⟩
  · -- (1) Plane curve mean
    field_simp [hq0]
  · -- (2) Series expansion of poissonMean
    constructor
    · have hinv_lt : (1 / (q : ℝ)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have hinv_nn : 0 ≤ (1 / (q : ℝ)) := by positivity
      have hgeom := hasSum_geometric_of_lt_one hinv_nn hinv_lt
      have hmul := hgeom.mul_left (1 / (q : ℝ))
      have heq_sum : (1 / (q : ℝ)) * (1 - 1 / (q : ℝ))⁻¹ = 1 / ((q : ℝ) - 1) := by
        field_simp [hq0, hq1]
      rw [heq_sum] at hmul
      refine hmul.congr_fun ?_
      intro i
      rw [one_div_pow, pow_succ]
      ring
    · unfold poissonMean
      field_simp [hq1]
      ring
  · -- Variance strictly less than mean for g >= 2
    intro g hg
    have hN_pos : (0 : ℝ) < projPoints q g := by
      unfold projPoints
      push_cast
      have hmem : 0 ∈ Finset.range g := Finset.mem_range.mpr (by omega)
      calc (0 : ℝ) < (q : ℝ) ^ 0 := by norm_num
        _ ≤ ∑ i ∈ Finset.range g, (q : ℝ) ^ i :=
          Finset.single_le_sum (fun i _ => by positivity) hmem
    have hp_pos : (0 : ℝ) < pointProb q g := by
      unfold pointProb
      have := q_pos_real q hq
      positivity
    have hmul_pos : (0 : ℝ) < (projPoints q g : ℝ) * pointProb q g * pointProb q g :=
      mul_pos (mul_pos hN_pos hp_pos) hp_pos
    linarith
  · -- Variance limit
    have hp0 := tendsto_pointProb q hq
    have h1 : Tendsto (fun g : ℕ => ((projPoints q g : ℝ) * pointProb q g) * (1 - pointProb q g))
        atTop (nhds (poissonMean q * (1 - 0))) :=
      hmean.mul (tendsto_const_nhds.sub hp0)
    simpa using h1
  · -- (4) Exact Poisson limit
    intro k
    have hfall := tendsto_falling_ratio q hq k
    have hexp := tendsto_one_sub_p_pow q hq k
    have hlim : Tendsto
        (fun g : ℕ =>
          ((Nat.descFactorial (projPoints q g) k : ℝ) * (pointProb q g) ^ k) /
            (Nat.factorial k : ℝ) *
          (1 - pointProb q g) ^ (projPoints q g - k))
        atTop (nhds ((poissonMean q) ^ k / (Nat.factorial k : ℝ) * Real.exp (-poissonMean q))) :=
      (hfall.div_const _).mul hexp
    have htarget : (poissonMean q) ^ k / (Nat.factorial k : ℝ) * Real.exp (-poissonMean q) =
        poissonPMF (poissonMean q) k := by
      unfold poissonPMF; ring
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [(tendsto_projPoints_atTop q hq).eventually_ge_atTop (k : ℝ)] with g hg
    unfold binomPMF
    have hchoose : (Nat.choose (projPoints q g) k : ℝ) =
        (Nat.descFactorial (projPoints q g) k : ℝ) / (Nat.factorial k : ℝ) := by
      have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [eq_div_iff hfac_ne]
      exact_mod_cast ((mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose (projPoints q g) k).symm)
    rw [hchoose]
    ring
