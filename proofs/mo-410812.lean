import OMAStatements.S_mo_410812
import Mathlib

open OMA.S_mo_410812

theorem OMA.solution : type_of% @OMA.S_mo_410812.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) 2D fundamental solution G_2(r) = -(1/(2π)) log r
    intro r hr
    have hd1_all : ∀ s : ℝ, 0 < s → deriv green2 s = -1 / (2 * Real.pi * s) := fun s hs => by
      unfold green2
      have h := (Real.hasDerivAt_log hs.ne').const_mul (-(1 / (2 * Real.pi)))
      rw [h.deriv]; field_simp [Real.pi_pos.ne', hs.ne']
    have hd1 : deriv green2 r = -1 / (2 * Real.pi * r) := hd1_all r hr
    have hfd1 : deriv green2 =ᶠ[nhds r] fun s : ℝ => -1 / (2 * Real.pi * s) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      exact hd1_all s hs
    have hd2 : deriv (deriv green2) r = 1 / (2 * Real.pi * r ^ 2) := by
      rw [hfd1.deriv_eq]
      have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) r := by
        simpa using (hasDerivAt_id' r).const_mul (2 * Real.pi)
      have h := (hasDerivAt_const r (-1 : ℝ)).fun_div hlin (by positivity)
      rw [h.deriv]; field_simp [Real.pi_pos.ne', hr.ne']; ring
    have hharm : deriv (deriv green2) r + r⁻¹ * deriv green2 r = 0 := by
      rw [hd2, hd1]; field_simp [Real.pi_pos.ne', hr.ne']; ring
    have hflux : (∫ _θ in (0 : ℝ)..(2 * Real.pi), (-deriv green2 r) * r) = 1 := by
      rw [hd1, intervalIntegral.integral_const, smul_eq_mul]
      field_simp [Real.pi_pos.ne', hr.ne']; ring
    exact ⟨hd1, hharm, hflux⟩
  · -- (2) 2D asymptotics: +∞ as r → 0⁺, -∞ as r → +∞
    unfold green2
    constructor
    · exact Filter.Tendsto.const_mul_atBot_of_neg (neg_neg_of_pos (by positivity) : -(1 / (2 * Real.pi)) < 0)
        Real.tendsto_log_nhdsGT_zero
    · exact Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity) : -(1 / (2 * Real.pi)) < 0)
        Real.tendsto_log_atTop
  · -- (3) Higher-dimensional G_d(r) = r^(2-d) for d ≥ 3
    intro d hd
    have hdm2 : (d : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hdm2_pos : 0 < (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hd1_all : ∀ s : ℝ, 0 < s →
        deriv (greenD d) s = (2 - (d : ℝ)) * s ^ (1 - (d : ℤ)) := fun s hs => by
      unfold greenD
      have h := hasDerivAt_zpow (2 - (d : ℤ)) s (Or.inl hs.ne')
      rw [h.deriv]
      push_cast; congr 1; congr 1; omega
    have hharm : ∀ r : ℝ, 0 < r →
        deriv (deriv (greenD d)) r + (((d : ℝ) - 1) / r) * deriv (greenD d) r = 0 := fun r hr => by
      have hfd1 : deriv (greenD d) =ᶠ[nhds r] fun s : ℝ => (2 - (d : ℝ)) * s ^ (1 - (d : ℤ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
        exact hd1_all s hs
      have hd2 : deriv (deriv (greenD d)) r =
          (2 - (d : ℝ)) * (1 - (d : ℝ)) * r ^ (-(d : ℤ)) := by
        rw [hfd1.deriv_eq]
        have h := (hasDerivAt_zpow (1 - (d : ℤ)) r (Or.inl hr.ne')).const_mul (2 - (d : ℝ))
        rw [h.deriv]
        have hexp : (1 - (d : ℤ)) - 1 = -(d : ℤ) := by omega
        rw [hexp]; push_cast; ring
      rw [hd2, hd1_all r hr]
      have hpow : r ^ (1 - (d : ℤ)) / r = r ^ (-(d : ℤ)) := by
        rw [div_eq_mul_inv, ← zpow_sub_one₀ hr.ne']; congr 1; omega
      calc (2 - (d : ℝ)) * (1 - (d : ℝ)) * r ^ (-(d : ℤ)) +
            ((d : ℝ) - 1) / r * ((2 - (d : ℝ)) * r ^ (1 - (d : ℤ)))
          = (2 - (d : ℝ)) * (1 - (d : ℝ)) * r ^ (-(d : ℤ)) +
            ((d : ℝ) - 1) * (2 - (d : ℝ)) * (r ^ (1 - (d : ℤ)) / r) := by ring
        _ = 0 := by rw [hpow]; ring
    have h0 : Filter.Tendsto (greenD d) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
      unfold greenD
      have hfn : ∀ r : ℝ, r ^ (2 - (d : ℤ)) = (r ^ (d - 2))⁻¹ := fun r => by
        rw [show (2 - (d : ℤ)) = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      simp_rw [hfn]
      have hp : Filter.Tendsto (fun r : ℝ => r ^ (d - 2)) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun r : ℝ => r ^ (d - 2)) := by fun_prop
          simpa [zero_pow (by omega : d - 2 ≠ 0)] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact pow_pos (show 0 < r from hr) _
      exact tendsto_inv_nhdsGT_zero.comp hp
    have hinf : Filter.Tendsto (greenD d) Filter.atTop (nhds 0) := by
      unfold greenD
      have hfn : ∀ r : ℝ, r ^ (2 - (d : ℤ)) = (r ^ (d - 2))⁻¹ := fun r => by
        rw [show (2 - (d : ℤ)) = -((d - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      simp_rw [hfn]
      exact tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (by omega : d - 2 ≠ 0))
    exact ⟨hharm, h0, hinf⟩
  · -- (4) 1D uniformly elliptic Dirichlet uniqueness
    intro x0 x1 lam a u hx hlam ha hu0 hu1 hdiff hca hcdu x hxmem
    have hprod : ∀ t ∈ Set.uIcc x0 x1,
        HasDerivAt (fun s => u s * (a s * deriv u s)) (a t * (deriv u t) ^ 2) t := fun t ht => by
      obtain ⟨hdu, hda, hdiv⟩ := hdiff t ht
      have h := hdu.hasDerivAt.fun_mul hda.hasDerivAt
      rw [hdiv] at h
      have hv : deriv u t * (a t * deriv u t) + u t * 0 = a t * (deriv u t) ^ 2 := by ring
      rwa [hv] at h
    have hftc : (∫ t in x0..x1, a t * (deriv u t) ^ 2) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hca.intervalIntegrable, hu0, hu1]
      ring
    have hnn : ∀ t ∈ Set.Icc x0 x1, 0 ≤ a t * (deriv u t) ^ 2 := fun t ht => by
      have hmem : t ∈ Set.uIcc x0 x1 := by rwa [Set.uIcc_of_le hx]
      exact mul_nonneg (by linarith [ha t hmem]) (sq_nonneg _)
    have hzero_on : ∀ t ∈ Set.Ioo x0 x1, deriv u t = 0 := fun t ht => by
      by_contra hne
      have hpos : 0 < a t * (deriv u t) ^ 2 := by
        have hmem : t ∈ Set.uIcc x0 x1 := by rw [Set.uIcc_of_le hx]; exact ⟨ht.1.le, ht.2.le⟩
        exact mul_pos (by linarith [ha t hmem]) (sq_pos_of_ne_zero hne)
      have hlt_int : 0 < ∫ s in x0..x1, a s * (deriv u s) ^ 2 :=
        intervalIntegral.integral_pos (by linarith [ht.1, ht.2])
          (hca.mono (by rw [Set.uIcc_of_le hx])) (fun t ht => hnn t ⟨ht.1.le, ht.2⟩) ⟨t, ⟨ht.1.le, ht.2.le⟩, hpos⟩
      linarith
    by_cases hx1 : x = x1
    · rw [hx1]; exact hu1
    have hxlt : x < x1 := lt_of_le_of_ne hxmem.2 hx1
    have hsub : Set.uIcc x0 x ⊆ Set.uIcc x0 x1 := by
      rw [Set.uIcc_of_le hxmem.1, Set.uIcc_of_le hx]
      exact Set.Icc_subset_Icc_right hxmem.2
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (hdiff t (hsub ht)).1.hasDerivAt)
      (hcdu.mono hsub).intervalIntegrable
    have hiu0 : (∫ t in x0..x, deriv u t) = 0 := by
      rw [intervalIntegral.integral_of_le hxmem.1]
      exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
        hzero_on t ⟨ht.1, lt_of_le_of_lt ht.2 hxlt⟩
    linarith
