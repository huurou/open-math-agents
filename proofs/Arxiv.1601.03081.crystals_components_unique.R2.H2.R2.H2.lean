import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2

/-!
# Proof of `Arxiv.1601.03081.crystals_components_unique.R2.H2.R2.H2`

We rule out crystal collisions where the smaller cofactor `m = p^e` is an odd composite
prime power satisfying `p ∣ k + 1` or `¬ p ∣ Q`.

1. If `¬ p ∣ Q`, coprimality forces `m = p^e ∣ k(k + 1)`, so `m ∣ k` or `m ∣ k + 1`,
   contradicting the non-divisibility hypotheses.
2. Otherwise `p ∣ Q` and `p ∣ k + 1 = 2 R T`. Since `m` is odd and `R^2 + Q T^2 = Q R T + 1`,
   `p` is an odd prime coprime to `2`, `k`, and `R`, forcing `Q ≥ 5`, `p ∣ T`, `T ≠ Q - 2`,
   and `m ∣ Q T`, hence `m ≤ Q T`.
3. Comparing `N = q m (m + 1) < m^3 ≤ Q^3 T^3` (using `m ≥ 9` and `2 q ≤ m + 3`) against
   `N = Q (2 R T - 1) (2 R T) > 3 Q R^2 T^2` yields `3 R^2 < Q^2 T`.
4. However, a one-step Vieta analysis of `R^2 + Q T^2 = Q R T + 1` with `Q ≥ 5`, `1 < T < R`,
   and `T ≠ Q - 2` proves `Q^2 T ≤ 3 R^2`, contradiction.
-/

namespace OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H2

/-- Parabola bounds for any solution of `R^2 + Q T^2 = Q R T + 1` with `Q ≥ 5` and `1 < T < R`. -/
private lemma crystal_parabola {Q R T : ℕ} (hQ : 5 ≤ Q) (hT : 2 ≤ T) (hTR : T < R)
    (hC : R ^ 2 + Q * T ^ 2 = Q * R * T + 1) :
    R < (Q - 1) * T ∧
      (R < 2 * T ∨ (Q - 2) * T < R) ∧
      Q - 2 ≤ T := by
  have hQi : (5 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hTi : (2 : ℤ) ≤ T := by exact_mod_cast hT
  have hTRi : (T : ℤ) < R := by exact_mod_cast hTR
  have hCi : (R : ℤ) ^ 2 + Q * T ^ 2 = Q * R * T + 1 := by exact_mod_cast hC
  have hR_hi : (R : ℤ) < (Q - 1) * T := by
    by_contra! hge
    have hprod : ((R : ℤ) - (Q - 1) * T) * (R - T) ≥ 0 := by nlinarith
    have hT2 : (T : ℤ) ^ 2 > 1 := by nlinarith
    nlinarith
  have hR_gap : (R : ℤ) < 2 * T ∨ ((Q : ℤ) - 2) * T < R := by
    by_contra! hmid
    rcases hmid with ⟨hlo, hhi⟩
    have hprod : ((R : ℤ) - 2 * T) * (((Q : ℤ) - 2) * T - R) ≥ 0 := by nlinarith only [hlo, hhi]
    have hQT2 : ((Q : ℤ) - 4) * T ^ 2 ≥ 1 := by nlinarith only [hQi, hTi]
    nlinarith only [hCi, hprod, hQT2]
  have hT_lo : (Q : ℤ) - 2 ≤ T := by
    have h1 : (T : ℤ) + 1 ≤ R := by omega
    have h2 : (R : ℤ) ≤ (Q - 1) * T - 1 := by omega
    have hprod : ((R : ℤ) - (T + 1)) * ((Q - 1) * T - 1 - R) ≥ 0 := by nlinarith
    have hTsq : ((Q : ℤ) - 2) * T ≤ T ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · zify [show 1 ≤ Q by omega]; exact hR_hi
  · rcases hR_gap with h1 | h2
    · exact Or.inl (by exact_mod_cast h1)
    · right; zify [show 2 ≤ Q by omega]; exact h2
  · zify [show 2 ≤ Q by omega]; exact hT_lo

end OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H2

open OMA.Proof_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2_H2 in
theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R2_H2_R2.H2 := by
  intro N q r t m Q R T k hr ht _htr hR hT hTR _hc hC hm hk hQ4 _hQq hqr hm3 _hmk hN1 hN2
    _hnsq hmdk hmdk1 hmnp ⟨p, e, hp, hme, hbranch⟩
  have he1 : 1 ≤ e := by
    by_contra! he0
    have : e = 0 := by omega
    subst this
    simp at hme
    omega
  have he2 : 2 ≤ e := by
    by_contra! he_lt
    have : e = 1 := by omega
    subst this
    simp at hme
    exact hmnp (hme ▸ hp)
  have hpm : p ∣ m := hme ▸ dvd_pow_self p (by omega)
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    rcases hpm with ⟨c, hc⟩
    have hpar : 2 * c + 1 = 2 * (r * t) := by rw [← hc, hm]; ring
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hm9 : 9 ≤ m := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
      _ = m := hme.symm
  have hdivN : m ∣ Q * k * (k + 1) :=
    ⟨q * (m + 1), by rw [← hN2, hN1]; ring⟩
  have hpQ : p ∣ Q := by
    by_contra hnpQ
    have hcopQ : Nat.Coprime (p ^ e) Q := (hp.coprime_iff_not_dvd.mpr hnpQ).pow_left e
    have hdiv_prod : p ^ e ∣ Q * (k * (k + 1)) := by
      rw [← hme, ← mul_assoc]
      exact hdivN
    have hdiv_kk1 : p ^ e ∣ k * (k + 1) := hcopQ.dvd_of_dvd_mul_left hdiv_prod
    by_cases hpk : p ∣ k
    · have hnpk1 : ¬ p ∣ k + 1 := by
        intro hpk1
        have h1 : p ∣ (k + 1) - k := Nat.dvd_sub hpk1 hpk
        simp at h1
        exact hp.ne_one h1
      have hcopk1 : Nat.Coprime (p ^ e) (k + 1) :=
        (hp.coprime_iff_not_dvd.mpr hnpk1).pow_left e
      exact hmdk (hme ▸ hcopk1.dvd_of_dvd_mul_right hdiv_kk1)
    · have hcopk : Nat.Coprime (p ^ e) k := (hp.coprime_iff_not_dvd.mpr hpk).pow_left e
      exact hmdk1 (hme ▸ hcopk.dvd_of_dvd_mul_left hdiv_kk1)
  have hpk1 : p ∣ k + 1 := hbranch.resolve_right (not_not.mpr hpQ)
  have hQ5 : 5 ≤ Q := by
    by_contra! hQle
    have hQeq : Q = 4 := by omega
    rw [hQeq] at hpQ
    have h22 : (4 : ℕ) = 2 * 2 := by norm_num
    rw [h22] at hpQ
    have hp2 : p ∣ 2 := (hp.dvd_mul.mp hpQ).elim id id
    have := Nat.le_of_dvd (by decide) hp2
    omega
  have hnp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hnpk : ¬ p ∣ k := by
    intro hpk
    have h1 : p ∣ (k + 1) - k := Nat.dvd_sub hpk1 hpk
    simp at h1
    exact hp.ne_one h1
  have hnpR : ¬ p ∣ R := by
    intro hpR
    have h1 : p ∣ R ^ 2 + Q * T ^ 2 :=
      dvd_add (dvd_pow hpR (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_left hpQ _)
    have h2 : p ∣ Q * R * T := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpQ R) T
    have h3 : p ∣ (R ^ 2 + Q * T ^ 2) - Q * R * T := Nat.dvd_sub h1 h2
    rw [hC, Nat.add_sub_cancel_left] at h3
    exact hp.not_dvd_one h3
  have hcop_all : Nat.Coprime (p ^ e) (2 * R * k) :=
    (((hp.coprime_iff_not_dvd.mpr hnp2).pow_left e).mul_right
      ((hp.coprime_iff_not_dvd.mpr hnpR).pow_left e)).mul_right
      ((hp.coprime_iff_not_dvd.mpr hnpk).pow_left e)
  have hdiv_rearr : p ^ e ∣ (2 * R * k) * (Q * T) := by
    have heq : (2 * R * k) * (Q * T) = Q * k * (k + 1) := by
      rw [hk]; ring
    rw [heq, ← hme]
    exact hdivN
  have hm_dvd_QT : m ∣ Q * T := hme ▸ hcop_all.dvd_of_dvd_mul_left hdiv_rearr
  have hm_le_QT : m ≤ Q * T := Nat.le_of_dvd (by positivity) hm_dvd_QT
  have h2q : 2 * q ≤ m + 3 := by
    have h2r : 2 * r ≤ 2 * r * t := Nat.le_mul_of_pos_right (2 * r) ht
    omega
  have hN_lt : N < Q ^ 3 * T ^ 3 := by
    have hN_lt_m3 : N < m ^ 3 := by
      have h1 : 2 * N = (2 * q) * (m * (m + 1)) := by rw [hN1]; ring
      have h2 : (2 * q) * (m * (m + 1)) ≤ (m + 3) * (m * (m + 1)) :=
        Nat.mul_le_mul_right _ h2q
      have h3 : (m + 3) * (m * (m + 1)) < 2 * m ^ 3 := by
        have hsq : (m + 3) * (m + 1) < 2 * m ^ 2 := by nlinarith only [hm9]
        calc (m + 3) * (m * (m + 1)) = (m + 3) * (m + 1) * m := by ring
          _ < 2 * m ^ 2 * m := Nat.mul_lt_mul_of_pos_right hsq (by omega)
          _ = 2 * m ^ 3 := by ring
      omega
    have hm3_le : m ^ 3 ≤ (Q * T) ^ 3 := Nat.pow_le_pow_left hm_le_QT 3
    have hmul : (Q * T) ^ 3 = Q ^ 3 * T ^ 3 := mul_pow Q T 3
    omega
  have hN_gt : 3 * Q * R ^ 2 * T ^ 2 < N := by
    have hRT : 6 ≤ R * T := by nlinarith only [hR, hT]
    have h1 : 3 * R ^ 2 * T ^ 2 < k * (k + 1) := by
      have hki : (k : ℤ) + 1 = 2 * R * T := by exact_mod_cast hk
      have hRTi : (6 : ℤ) ≤ R * T := by exact_mod_cast hRT
      zify
      nlinarith only [hki, hRTi]
    calc 3 * Q * R ^ 2 * T ^ 2 = Q * (3 * R ^ 2 * T ^ 2) := by ring
      _ < Q * (k * (k + 1)) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = N := by rw [hN2]; ring
  have h3R2_lt : 3 * R ^ 2 < Q ^ 2 * T := by
    have hmul : (Q * T ^ 2) * (3 * R ^ 2) < (Q * T ^ 2) * (Q ^ 2 * T) := by
      have h1 : (Q * T ^ 2) * (3 * R ^ 2) = 3 * Q * R ^ 2 * T ^ 2 := by ring
      have h2 : (Q * T ^ 2) * (Q ^ 2 * T) = Q ^ 3 * T ^ 3 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpT : p ∣ T := by
    rw [hk] at hpk1
    rcases hp.dvd_mul.mp hpk1 with h2R | hT'
    · rcases hp.dvd_mul.mp h2R with h2 | hR'
      · exact False.elim (hnp2 h2)
      · exact False.elim (hnpR hR')
    · exact hT'
  have hT_ne : T ≠ Q - 2 := by
    intro hTeq
    have hsub : Q - T = 2 := by omega
    have hp2 : p ∣ 2 := hsub ▸ Nat.dvd_sub hpQ hpT
    exact hnp2 hp2
  obtain ⟨_, hR_gap, _⟩ := crystal_parabola hQ5 hT hTR hC
  have hQ2T_le : Q ^ 2 * T ≤ 3 * R ^ 2 := by
    rcases hR_gap with hR_small | hR_large
    · set T' := R - T
      have hT'pos : 1 ≤ T' := by omega
      have hT'lt : T' < T := by omega
      have hC' : R ^ 2 + Q * T' ^ 2 = Q * R * T' + 1 := by
        have hT'i : (T' : ℤ) = R - T := by dsimp only [T']; omega
        have hCi : (R : ℤ) ^ 2 + Q * T ^ 2 = Q * R * T + 1 := by exact_mod_cast hC
        zify
        rw [hT'i]
        linear_combination hCi
      have hT'2 : 2 ≤ T' := by
        by_contra! hle
        have hT'1 : T' = 1 := by omega
        rw [hT'1] at hC'
        have hReq : R = T + 1 := by omega
        rw [hReq] at hC
        have : T = Q - 2 := by
          zify [show 2 ≤ Q by omega]
          have hCi : ((T : ℤ) + 1) ^ 2 + Q * T ^ 2 = Q * (T + 1) * T + 1 := by exact_mod_cast hC
          have hTi : (2 : ℤ) ≤ T := by exact_mod_cast hT
          nlinarith only [hCi, hTi]
        exact hT_ne this
      have h2T'lt : 2 * T' < R := by omega
      obtain ⟨hR_lt', hR_gap', _⟩ := crystal_parabola hQ5 hT'2 (by omega) hC'
      have hR_large' : (Q - 2) * T' < R := hR_gap'.resolve_left (by omega)
      set R' := Q * T' - R
      have hR_le_QT' : R ≤ Q * T' := by
        have : (Q - 1) * T' ≤ Q * T' := Nat.mul_le_mul_right T' (by omega)
        omega
      have hT'R' : T' < R' := by
        have hsub : (Q - 1) * T' + T' = Q * T' := by
          zify [show 1 ≤ Q by omega]; ring
        omega
      have hC'' : R' ^ 2 + Q * T' ^ 2 = Q * R' * T' + 1 := by
        have hR'i : (R' : ℤ) = Q * T' - R := by dsimp only [R']; omega
        have hCi' : (R : ℤ) ^ 2 + Q * T' ^ 2 = Q * R * T' + 1 := by exact_mod_cast hC'
        zify
        nlinarith only [hCi', hR'i]
      obtain ⟨_, _, hT'_lo⟩ := crystal_parabola hQ5 hT'2 hT'R' hC''
      have hR_sq_lo : (Q - 2) ^ 2 < R := by
        calc (Q - 2) ^ 2 = (Q - 2) * (Q - 2) := sq (Q - 2)
          _ ≤ (Q - 2) * T' := Nat.mul_le_mul_left _ hT'_lo
          _ < R := hR_large'
      zify
      have hQi : (5 : ℤ) ≤ Q := by exact_mod_cast hQ5
      have hTi : (2 : ℤ) ≤ T := by exact_mod_cast hT
      have hTRi : (T : ℤ) < R := by exact_mod_cast hTR
      have hRlo : ((Q : ℤ) - 2) ^ 2 < R := by
        have hcast : (((Q - 2) ^ 2 : ℕ) : ℤ) < R := by exact_mod_cast hR_sq_lo
        have hqsub : ((Q - 2 : ℕ) : ℤ) = (Q : ℤ) - 2 := by omega
        simpa [hqsub] using hcast
      have h3Q : (Q : ℤ) ^ 2 ≤ 3 * ((Q : ℤ) - 2) ^ 2 := by nlinarith only [hQi]
      have hstep1 : (Q : ℤ) ^ 2 * T ≤ 3 * ((Q : ℤ) - 2) ^ 2 * T :=
        mul_le_mul_of_nonneg_right h3Q (by omega)
      have hstep2 : 3 * ((Q : ℤ) - 2) ^ 2 * T ≤ 3 * R * T := by nlinarith only [hRlo, hTi]
      have hstep3 : 3 * R * T ≤ 3 * R ^ 2 := by nlinarith only [hTRi, hTi]
      linarith only [hstep1, hstep2, hstep3]
    · zify
      have hQi : (5 : ℤ) ≤ Q := by exact_mod_cast hQ5
      have hTi : (2 : ℤ) ≤ T := by exact_mod_cast hT
      have hRlo : ((Q : ℤ) - 2) * T < R := by
        have hcast : (((Q - 2) * T : ℕ) : ℤ) < R := by exact_mod_cast hR_large
        have hqsub : ((Q - 2 : ℕ) : ℤ) = (Q : ℤ) - 2 := by omega
        simpa [hqsub] using hcast
      have h3Q : (Q : ℤ) ^ 2 ≤ 3 * ((Q : ℤ) - 2) ^ 2 := by nlinarith only [hQi]
      have hstep1 : (Q : ℤ) ^ 2 * T ≤ 3 * ((Q : ℤ) - 2) ^ 2 * T :=
        mul_le_mul_of_nonneg_right h3Q (by omega)
      have hTle : (T : ℤ) ≤ T ^ 2 := by nlinarith only [hTi]
      have hstep2 : 3 * ((Q : ℤ) - 2) ^ 2 * T ≤ 3 * (((Q : ℤ) - 2) * T) ^ 2 := by
        have hnn : 0 ≤ 3 * ((Q : ℤ) - 2) ^ 2 := by positivity
        calc 3 * ((Q : ℤ) - 2) ^ 2 * T ≤ 3 * ((Q : ℤ) - 2) ^ 2 * T ^ 2 :=
              mul_le_mul_of_nonneg_left hTle hnn
          _ = 3 * (((Q : ℤ) - 2) * T) ^ 2 := by ring
      have hstep3 : 3 * (((Q : ℤ) - 2) * T) ^ 2 ≤ 3 * R ^ 2 := by
        have hnn : 0 ≤ ((Q : ℤ) - 2) * T := by nlinarith only [hQi, hTi]
        nlinarith only [hRlo, hnn]
      linarith only [hstep1, hstep2, hstep3]
  omega
