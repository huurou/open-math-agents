import OMAStatements.S_mo_328561

open OMA.S_mo_328561

private lemma pochQ_one (k : ℕ) : pochQ 1 k = (Nat.factorial k : ℚ) := by
  induction k with
  | zero => simp [pochQ]
  | succ k ih =>
    rw [pochQ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma gauss_mul (m k : ℕ) (hm : 0 < m) :
    (m : ℚ) ^ (m * k) * (∏ j ∈ Finset.range m, pochQ (((j : ℚ) + 1) / (m : ℚ)) k) =
      (Nat.factorial (m * k) : ℚ) := by
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  induction k with
  | zero =>
    simp [pochQ]
  | succ k ih =>
    have hprod_step :
        ∏ j ∈ Finset.range m, pochQ (((j : ℚ) + 1) / (m : ℚ)) (k + 1) =
          (∏ j ∈ Finset.range m, pochQ (((j : ℚ) + 1) / (m : ℚ)) k) *
          (∏ j ∈ Finset.range m, (((j : ℚ) + 1) / (m : ℚ) + (k : ℚ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro j _
      rfl
    have htail :
        (m : ℚ) ^ m * (∏ j ∈ Finset.range m, (((j : ℚ) + 1) / (m : ℚ) + (k : ℚ))) =
          ∏ j ∈ Finset.range m, (((m * k + j + 1 : ℕ) : ℚ)) := by
      have : (m : ℚ) ^ m = ∏ _j ∈ Finset.range m, (m : ℚ) := by simp
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro j _
      field_simp [hm0]
      push_cast
      ring
    have hfac_step : ∀ n : ℕ,
        (Nat.factorial (m * k) : ℚ) * (∏ j ∈ Finset.range n, ((m * k + j + 1 : ℕ) : ℚ)) =
          (Nat.factorial (m * k + n) : ℚ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.prod_range_succ, ← mul_assoc, ihn]
        have hadd : m * k + (n + 1) = (m * k + n) + 1 := by omega
        rw [hadd, Nat.factorial_succ]
        push_cast
        ring
    have hmul_eq : m * (k + 1) = m * k + m := by ring
    rw [hprod_step, hmul_eq, pow_add]
    calc (m : ℚ) ^ (m * k) * (m : ℚ) ^ m *
          ((∏ j ∈ Finset.range m, pochQ (((j : ℚ) + 1) / (m : ℚ)) k) *
           (∏ j ∈ Finset.range m, (((j : ℚ) + 1) / (m : ℚ) + (k : ℚ))))
        = ((m : ℚ) ^ (m * k) * (∏ j ∈ Finset.range m, pochQ (((j : ℚ) + 1) / (m : ℚ)) k)) *
          ((m : ℚ) ^ m * (∏ j ∈ Finset.range m, (((j : ℚ) + 1) / (m : ℚ) + (k : ℚ)))) := by ring
      _ = (Nat.factorial (m * k) : ℚ) * (∏ j ∈ Finset.range m, ((m * k + j + 1 : ℕ) : ℚ)) := by
          rw [ih, htail]
      _ = (Nat.factorial (m * k + m) : ℚ) := hfac_step m

private lemma gauss2 (k : ℕ) :
    pochQ (1 / 2) k = (Nat.factorial (2 * k) : ℚ) / ((2 : ℚ) ^ (2 * k) * (Nat.factorial k : ℚ)) := by
  have h := gauss_mul 2 k (by norm_num)
  push_cast at h
  have hprod : ∏ j ∈ Finset.range 2, pochQ (((j : ℚ) + 1) / 2) k =
      pochQ (1 / 2) k * pochQ 1 k := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    norm_num
  rw [hprod, pochQ_one] at h
  have hne : ((2 : ℚ) ^ (2 * k) * (Nat.factorial k : ℚ)) ≠ 0 := by
    have : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    positivity
  rw [eq_div_iff hne]
  linarith

private lemma gauss3 (k : ℕ) :
    pochQ (1 / 3) k * pochQ (2 / 3) k =
      (Nat.factorial (3 * k) : ℚ) / ((3 : ℚ) ^ (3 * k) * (Nat.factorial k : ℚ)) := by
  have h := gauss_mul 3 k (by norm_num)
  push_cast at h
  have hprod : ∏ j ∈ Finset.range 3, pochQ (((j : ℚ) + 1) / 3) k =
      pochQ (1 / 3) k * pochQ (2 / 3) k * pochQ 1 k := by
    simp [Finset.prod_range_succ]
    norm_num
  rw [hprod, pochQ_one] at h
  have hne : ((3 : ℚ) ^ (3 * k) * (Nat.factorial k : ℚ)) ≠ 0 := by
    have : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    positivity
  rw [eq_div_iff hne]
  linarith

private lemma gauss4 (k : ℕ) :
    pochQ (1 / 4) k * pochQ (3 / 4) k =
      (Nat.factorial (4 * k) : ℚ) / ((2 : ℚ) ^ (6 * k) * (Nat.factorial (2 * k) : ℚ)) := by
  have h := gauss_mul 4 k (by norm_num)
  push_cast at h
  have hprod : ∏ j ∈ Finset.range 4, pochQ (((j : ℚ) + 1) / 4) k =
      pochQ (1 / 4) k * pochQ (1 / 2) k * pochQ (3 / 4) k * pochQ 1 k := by
    simp [Finset.prod_range_succ]
    norm_num
  rw [hprod, pochQ_one, gauss2] at h
  have hfk : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hf2k : (Nat.factorial (2 * k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
  have h2k : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
  have h6k : (2 : ℚ) ^ (6 * k) ≠ 0 := by positivity
  have hpow4 : (4 : ℚ) ^ (4 * k) = (2 : ℚ) ^ (6 * k) * (2 : ℚ) ^ (2 * k) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  rw [hpow4] at h
  field_simp [hfk, hf2k, h2k, h6k] at h ⊢
  linarith

private lemma gauss6 (k : ℕ) :
    pochQ (1 / 6) k * pochQ (5 / 6) k =
      ((Nat.factorial (6 * k) * Nat.factorial k : ℕ) : ℚ) /
        ((2 : ℚ) ^ (4 * k) * (3 : ℚ) ^ (3 * k) *
          (Nat.factorial (3 * k) : ℚ) * (Nat.factorial (2 * k) : ℚ)) := by
  have h := gauss_mul 6 k (by norm_num)
  push_cast at h
  have hprod : ∏ j ∈ Finset.range 6, pochQ (((j : ℚ) + 1) / 6) k =
      (pochQ (1 / 6) k * pochQ (5 / 6) k) *
      (pochQ (1 / 3) k * pochQ (2 / 3) k) *
      pochQ (1 / 2) k * pochQ 1 k := by
    simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have h1 : (0 + 1 : ℚ) / 6 = 1 / 6 := by norm_num
    have h2 : (1 + 1 : ℚ) / 6 = 1 / 3 := by norm_num
    have h3 : (2 + 1 : ℚ) / 6 = 1 / 2 := by norm_num
    have h4 : (3 + 1 : ℚ) / 6 = 2 / 3 := by norm_num
    have h5 : (4 + 1 : ℚ) / 6 = 5 / 6 := by norm_num
    have h6 : (5 + 1 : ℚ) / 6 = 1 := by norm_num
    rw [h1, h2, h3, h4, h5, h6]
    ring
  rw [hprod, pochQ_one, gauss3, gauss2] at h
  have hfk : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hf2k : (Nat.factorial (2 * k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
  have hf3k : (Nat.factorial (3 * k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (3 * k)
  have h2k : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
  have h3k : (3 : ℚ) ^ (3 * k) ≠ 0 := by positivity
  have hpow6 : (6 : ℚ) ^ (6 * k) =
      (2 : ℚ) ^ (4 * k) * (2 : ℚ) ^ (2 * k) * ((3 : ℚ) ^ (3 * k) * (3 : ℚ) ^ (3 * k)) := by
    rw [show (6 : ℚ) = 2 * 3 by norm_num, mul_pow, ← pow_add, ← pow_add]
    congr 1 <;> congr 1 <;> omega
  rw [hpow6] at h
  push_cast
  field_simp [hfk, hf2k, hf3k, h2k, h3k] at h ⊢
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_328561.main := by
  refine ⟨gauss_mul, ?_, ?_, ?_⟩
  · -- (2a) coeffA
    intro k
    unfold coeffA
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hf2k : (Nat.factorial (2 * k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
    have hf3k : (Nat.factorial (3 * k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (3 * k)
    have h2 : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
    have h3 : (3 : ℚ) ^ (3 * k) ≠ 0 := by positivity
    have h4 : (2 : ℚ) ^ (4 * k) ≠ 0 := by positivity
    have h6 : (2 : ℚ) ^ (6 * k) ≠ 0 := by positivity
    have h12 : (3 : ℚ) ^ (12 * k) ≠ 0 := by positivity
    have hbase : (4 / 729 : ℚ) ^ k = (2 : ℚ) ^ (2 * k) / (3 : ℚ) ^ (6 * k) := by
      rw [div_pow, show (4 : ℚ) = 2 ^ 2 by norm_num, show (729 : ℚ) = 3 ^ 6 by norm_num,
        ← pow_mul, ← pow_mul]
    have h3_12 : (3 : ℚ) ^ (12 * k) = (3 : ℚ) ^ (3 * k) * (3 : ℚ) ^ (3 * k) * (3 : ℚ) ^ (6 * k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2_6 : (2 : ℚ) ^ (6 * k) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (4 * k) := by
      rw [← pow_add]; congr 1; omega
    have hrwA :
        pochQ (1 / 3) k * pochQ (2 / 3) k * pochQ (1 / 4) k * pochQ (3 / 4) k *
          pochQ (1 / 6) k * pochQ (5 / 6) k /
          (pochQ 1 k ^ 5 * pochQ (1 / 2) k) * (4 / 729 : ℚ) ^ k =
        (pochQ (1 / 3) k * pochQ (2 / 3) k) * (pochQ (1 / 4) k * pochQ (3 / 4) k) *
          (pochQ (1 / 6) k * pochQ (5 / 6) k) /
          (pochQ 1 k ^ 5 * pochQ (1 / 2) k) * (4 / 729 : ℚ) ^ k := by
      ring
    rw [hrwA]
    calc (pochQ (1 / 3) k * pochQ (2 / 3) k) * (pochQ (1 / 4) k * pochQ (3 / 4) k) *
          (pochQ (1 / 6) k * pochQ (5 / 6) k) /
          (pochQ 1 k ^ 5 * pochQ (1 / 2) k) * (4 / 729 : ℚ) ^ k
        = ((Nat.factorial (3 * k) : ℚ) / ((3 : ℚ) ^ (3 * k) * (Nat.factorial k : ℚ))) *
          ((Nat.factorial (4 * k) : ℚ) / ((2 : ℚ) ^ (6 * k) * (Nat.factorial (2 * k) : ℚ))) *
          (((Nat.factorial (6 * k) * Nat.factorial k : ℕ) : ℚ) /
            ((2 : ℚ) ^ (4 * k) * (3 : ℚ) ^ (3 * k) *
              (Nat.factorial (3 * k) : ℚ) * (Nat.factorial (2 * k) : ℚ))) /
          ((Nat.factorial k : ℚ) ^ 5 *
            ((Nat.factorial (2 * k) : ℚ) / ((2 : ℚ) ^ (2 * k) * (Nat.factorial k : ℚ)))) *
          ((2 : ℚ) ^ (2 * k) / (3 : ℚ) ^ (6 * k)) := by
            rw [gauss3, gauss4, gauss6, pochQ_one, gauss2, hbase]
      _ = ((Nat.factorial (6 * k) * Nat.factorial (4 * k) : ℕ) : ℚ) /
            ((Nat.factorial k ^ 4 * Nat.factorial (2 * k) ^ 3 : ℕ) : ℚ) *
            (1 / ((2 : ℚ) ^ (6 * k) * (3 : ℚ) ^ (12 * k))) := by
            push_cast
            rw [h3_12]
            have h2_eq : (2 : ℚ) ^ (4 * k) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * k) := by
              rw [← pow_add]; congr 1; omega
            rw [h2_eq]
            field_simp [hfk, hf2k, hf3k, h2, h3, h6]
  · -- (2b) coeffB
    intro k
    unfold coeffB
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hf2k : (Nat.factorial (2 * k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
    have hf3k : (Nat.factorial (3 * k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (3 * k)
    have hf6k : (Nat.factorial (6 * k) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (6 * k)
    have h2 : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
    have h3 : (3 : ℚ) ^ (3 * k) ≠ 0 := by positivity
    have hbase : (-1 / 4 : ℚ) ^ k = (-1 : ℚ) ^ k / (2 : ℚ) ^ (2 * k) := by
      rw [div_pow, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h2_4 : (2 : ℚ) ^ (4 * k) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have hrw :
        pochQ (1 / 2) k * pochQ (1 / 3) k ^ 2 * pochQ (2 / 3) k ^ 2 /
          (pochQ 1 k ^ 3 * pochQ (1 / 6) k * pochQ (5 / 6) k) * (-1 / 4 : ℚ) ^ k =
        pochQ (1 / 2) k * (pochQ (1 / 3) k * pochQ (2 / 3) k) ^ 2 /
          (pochQ 1 k ^ 3 * (pochQ (1 / 6) k * pochQ (5 / 6) k)) * (-1 / 4 : ℚ) ^ k := by
      ring
    rw [hrw]
    calc pochQ (1 / 2) k * (pochQ (1 / 3) k * pochQ (2 / 3) k) ^ 2 /
          (pochQ 1 k ^ 3 * (pochQ (1 / 6) k * pochQ (5 / 6) k)) * (-1 / 4 : ℚ) ^ k
        = ((Nat.factorial (2 * k) : ℚ) / ((2 : ℚ) ^ (2 * k) * (Nat.factorial k : ℚ))) *
          ((Nat.factorial (3 * k) : ℚ) / ((3 : ℚ) ^ (3 * k) * (Nat.factorial k : ℚ))) ^ 2 /
          ((Nat.factorial k : ℚ) ^ 3 *
            (((Nat.factorial (6 * k) * Nat.factorial k : ℕ) : ℚ) /
              ((2 : ℚ) ^ (4 * k) * (3 : ℚ) ^ (3 * k) *
                (Nat.factorial (3 * k) : ℚ) * (Nat.factorial (2 * k) : ℚ)))) *
          ((-1 : ℚ) ^ k / (2 : ℚ) ^ (2 * k)) := by
            rw [gauss2, gauss3, pochQ_one, gauss6, hbase]
      _ = ((-1 : ℚ) ^ k * ((Nat.factorial (3 * k) ^ 3 * Nat.factorial (2 * k) ^ 2 : ℕ) : ℚ)) /
            ((Nat.factorial (6 * k) * Nat.factorial k ^ 7 : ℕ) : ℚ) *
            (1 / (3 : ℚ) ^ (3 * k)) := by
            push_cast
            rw [h2_4]
            field_simp [hfk, hf2k, hf3k, hf6k, h2, h3]
  · -- (3) Degree balance and smoothness
    decide
