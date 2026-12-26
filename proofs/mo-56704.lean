import OMAStatements.S_mo_56704

open OMA.S_mo_56704
open PowerSeries Filter Topology

namespace OMA.P56704

section formal

variable {K : Type} [NontriviallyNormedField K]

theorem coeff_zero_mul (h : PowerSeries K) : coeff 0 ((1 + X) * h) = coeff 0 h := by
  rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero]

theorem coeff_succ_mul (h : PowerSeries K) (n : ℕ) :
    coeff (n + 1) ((1 + X) * h) = coeff (n + 1) h + coeff n h := by
  rw [add_mul, one_mul, map_add, coeff_succ_X_mul]

theorem rec_of_horizontal {a : K} {f : PowerSeries K} (h : IsHorizontal a f) (n : ℕ) :
    ((n : K) + 1) * coeff (n + 1) f = (a - n) * coeff n f := by
  have e := congrArg (coeff n) h.2
  rw [coeff_C_mul] at e
  cases n with
  | zero =>
    rw [coeff_zero_mul, coeff_derivative] at e
    push_cast at e ⊢
    linear_combination e
  | succ m =>
    rw [coeff_succ_mul, coeff_derivative, coeff_derivative] at e
    push_cast at e ⊢
    linear_combination e

theorem horizontal_of_rec {a : K} {f : PowerSeries K} (h0 : constantCoeff f = 1)
    (h : ∀ n : ℕ, ((n : K) + 1) * coeff (n + 1) f = (a - n) * coeff n f) : IsHorizontal a f := by
  refine ⟨h0, ?_⟩
  ext n
  rw [coeff_C_mul]
  cases n with
  | zero =>
    have e := h 0
    rw [coeff_zero_mul, coeff_derivative]
    push_cast at e ⊢
    linear_combination e
  | succ m =>
    have e := h (m + 1)
    rw [coeff_succ_mul, coeff_derivative, coeff_derivative]
    push_cast at e ⊢
    linear_combination e

theorem prod_form {a : K} {f : PowerSeries K} (h : IsHorizontal a f) (n : ℕ) :
    (n.factorial : K) * coeff n f = ∏ j ∈ Finset.range n, (a - j) := by
  induction n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, h.1]
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    linear_combination (n.factorial : K) * rec_of_horizontal h n

theorem deriv_C_mul (c : K) (f : PowerSeries K) : derivative K (C c * f) = C c * derivative K f := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

theorem deriv_one_add : derivative K (1 + X : PowerSeries K) = 1 := by
  rw [map_add, derivative_X, Derivation.map_one_eq_zero, zero_add]

theorem deriv_pow_mul (n : ℕ) (g : PowerSeries K) : (1 + X) * derivative K ((1 + X) ^ n * g) =
    (1 + X) ^ (n + 1) * derivative K g + (n : PowerSeries K) * ((1 + X) ^ n * g) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, deriv_one_add]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel]
    ring

theorem iter_ode {a : K} {f : PowerSeries K} (h : IsHorizontal a f) (n : ℕ) :
    (1 + X) ^ n * (derivative K)^[n] f = C (∏ j ∈ Finset.range n, (a - j)) * f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := deriv_pow_mul n ((derivative K)^[n] f)
    rw [ih, deriv_C_mul] at e
    have h2 := h.2
    have hc : (C (a - (n : K)) : PowerSeries K) = C a - (n : PowerSeries K) := by rw [map_sub, map_natCast]
    rw [Function.iterate_succ_apply', Finset.prod_range_succ, map_mul, hc]
    linear_combination C (∏ j ∈ Finset.range n, (a - j)) * h2 - e

end formal

section norms

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

variable (p K) in
include p in
theorem char_zero : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective

theorem norm_alg (x : ℚ_[p]) : ‖algebraMap ℚ_[p] K x‖ = ‖x‖ := norm_algebraMap' K x

variable (p K) in
include p in
theorem norm_nat (n : ℕ) : ‖(n : K)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← norm_alg (K := K), map_natCast]

variable (p K) in
include p in
theorem norm_nat_inv (n : ℕ) (hn : n ≠ 0) : ‖(n : K)‖⁻¹ ≤ n := by
  have hn' : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [norm_nat p K, Padic.norm_eq_zpow_neg_valuation hn', Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) pow_padicValNat_dvd

variable [IsUltrametricDist K]

theorem bound_mul {r B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hB : 0 ≤ B) (h : PowerSeries K)
    (hh : ∀ m, ‖coeff m h‖ * r ^ m ≤ B) (m : ℕ) : ‖coeff m ((1 + X) * h)‖ * r ^ m ≤ B := by
  cases m with
  | zero => rw [coeff_zero_mul]; exact hh 0
  | succ m =>
    rw [coeff_succ_mul]
    have h1 := hh (m + 1)
    have h2 : ‖coeff m h‖ * r ^ (m + 1) ≤ B := by
      have h3 := mul_le_mul_of_nonneg_left hr1.le (mul_nonneg (norm_nonneg (coeff m h)) (pow_nonneg hr0.le m))
      have h4 := hh m
      rw [pow_succ]
      linarith
    have hp : 0 ≤ r ^ (m + 1) := pow_nonneg hr0.le _
    calc ‖coeff (m + 1) h + coeff m h‖ * r ^ (m + 1)
        ≤ max ‖coeff (m + 1) h‖ ‖coeff m h‖ * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hp
      _ ≤ B := by
          rcases max_choice ‖coeff (m + 1) h‖ ‖coeff m h‖ with e | e <;> rw [e]
          · exact h1
          · exact h2

theorem bound_pow {r B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hB : 0 ≤ B) (h : PowerSeries K)
    (hh : ∀ m, ‖coeff m h‖ * r ^ m ≤ B) (n : ℕ) : ∀ m, ‖coeff m ((1 + X) ^ n * h)‖ * r ^ m ≤ B := by
  induction n with
  | zero => rw [pow_zero, one_mul]; exact hh
  | succ n ih =>
    have e : (1 + X : PowerSeries K) ^ (n + 1) * h = (1 + X) * ((1 + X) ^ n * h) := by ring
    rw [e]
    exact bound_mul hr0 hr1 hB _ ih

/-- The Gauss norm estimate at one radius. -/
theorem prod_le_radius {a : K} {f : PowerSeries K} (h : IsHorizontal a f) (hc : ConvergesOnDisc f) (n : ℕ)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ‖∏ j ∈ Finset.range n, (a - (j : K))‖ * r ^ n ≤ ‖(n.factorial : K)‖ := by
  have ht := hc r hr0 hr1
  have u0 : ‖coeff 0 f‖ * r ^ 0 = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, h.1, norm_one, pow_zero, mul_one]
  obtain ⟨M, hM⟩ : ∃ M, ∀ m, ‖coeff m f‖ * r ^ m ≤ ‖coeff M f‖ * r ^ M := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨M, -, hM⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun m => ‖coeff m f‖ * r ^ m)
      ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    refine ⟨M, fun m => ?_⟩
    by_cases hm : m < N + 1
    · exact hM m (Finset.mem_range.2 hm)
    · have h1 := hN m (by omega)
      have h2 := hM 0 (Finset.mem_range.2 (Nat.succ_pos N))
      rw [u0] at h2
      exact h1.le.trans h2
  have hU : 0 < ‖coeff M f‖ * r ^ M := by
    have := hM 0
    rw [u0] at this
    linarith
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have hD : ∀ m, ‖coeff m ((derivative K)^[n] f)‖ * r ^ m ≤
      ‖(n.factorial : K)‖ * (‖coeff M f‖ * r ^ M) / r ^ n := by
    intro m
    rw [le_div_iff₀ hrn, coeff_iterate_derivative, norm_mul]
    obtain ⟨t, ht⟩ := Nat.factorial_dvd_ascFactorial (m + 1) n
    have h1 : ‖(((m + 1).ascFactorial n : ℕ) : K)‖ ≤ ‖(n.factorial : K)‖ := by
      rw [ht, Nat.cast_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K t)
    calc ‖(((m + 1).ascFactorial n : ℕ) : K)‖ * ‖coeff (m + n) f‖ * r ^ m * r ^ n
        = ‖(((m + 1).ascFactorial n : ℕ) : K)‖ * (‖coeff (m + n) f‖ * r ^ (m + n)) := by rw [pow_add]; ring
      _ ≤ ‖(n.factorial : K)‖ * (‖coeff M f‖ * r ^ M) :=
          mul_le_mul h1 (hM (m + n)) (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) (norm_nonneg _)
  have key := bound_pow hr0 hr1 (by positivity) _ hD n M
  rw [iter_ode h n, coeff_C_mul, norm_mul, le_div_iff₀ hrn] at key
  refine le_of_mul_le_mul_right ?_ hU
  calc ‖∏ j ∈ Finset.range n, (a - (j : K))‖ * r ^ n * (‖coeff M f‖ * r ^ M)
      = ‖∏ j ∈ Finset.range n, (a - (j : K))‖ * ‖coeff M f‖ * r ^ M * r ^ n := by ring
    _ ≤ _ := key

theorem prod_le {a : K} {f : PowerSeries K} (h : IsHorizontal a f) (hc : ConvergesOnDisc f) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, (a - (j : K))‖ ≤ ‖(n.factorial : K)‖ := by
  have hcont : Continuous fun r : ℝ => ‖∏ j ∈ Finset.range n, (a - (j : K))‖ * r ^ n := by fun_prop
  have ht : Tendsto (fun r : ℝ => ‖∏ j ∈ Finset.range n, (a - (j : K))‖ * r ^ n) (𝓝[<] 1)
      (𝓝 (‖∏ j ∈ Finset.range n, (a - (j : K))‖ * 1 ^ n)) := (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow, mul_one] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact prod_le_radius h hc n r hr.1 hr.2

variable (p) in
include p in
/-- A parameter with bounded binomial coefficients is close to integers. -/
theorem near_nat {a : K} (h : ∀ n : ℕ, ‖∏ j ∈ Finset.range n, (a - (j : K))‖ ≤ ‖(n.factorial : K)‖) (q : ℕ)
    (hq : 0 < q) : ∃ j : ℕ, ‖a - j‖ ≤ ‖(q : K)‖ := by
  haveI := char_zero p K
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.range q) (fun j : ℕ => ‖a - (j : K)‖)
    ⟨0, Finset.mem_range.2 hq⟩
  obtain ⟨s, rfl⟩ : ∃ s, q = j + 1 + s := ⟨q - (j + 1), by have := Finset.mem_range.1 hj; omega⟩
  refine ⟨j, ?_⟩
  have low : ∀ i, i < j + 1 + s → ‖(j : K) - i‖ ≤ ‖a - i‖ := by
    intro i hi
    have h1 := hmin i (Finset.mem_range.2 hi)
    have e : (j : K) - i = (a - i) + -(a - j) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le le_rfl h1
  have P1 : ‖(j.factorial : K)‖ ≤ ∏ i ∈ Finset.range j, ‖a - (i : K)‖ := by
    have e : (j.factorial : K) = ∏ i ∈ Finset.range j, ((j : K) - i) := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Nat.cast_sub (Finset.mem_range.1 hi).le]
    rw [e, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => low i ?_
    have := Finset.mem_range.1 hi
    omega
  have P2 : ‖(s.factorial : K)‖ ≤ ∏ i ∈ Finset.range s, ‖a - ((j + 1 + i : ℕ) : K)‖ := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => ?_
    have h1 := low (j + 1 + i) (by have := Finset.mem_range.1 hi; omega)
    refine le_trans (le_of_eq ?_) h1
    rw [← norm_neg]
    congr 1
    push_cast
    ring
  have hP := h (j + 1 + s)
  rw [norm_prod, Finset.prod_range_add, Finset.prod_range_succ] at hP
  have hf : ((j + 1 + s).factorial : K) = ((j + 1 + s : ℕ) : K) * (((j + s).choose j : ℕ) : K) *
      ((j.factorial : K) * (s.factorial : K)) := by
    have e1 : j + 1 + s = (j + s) + 1 := by ring
    rw [e1, Nat.factorial_succ, ← Nat.add_choose_mul_factorial_mul_factorial j s, Nat.choose_symm_add]
    push_cast
    ring
  rw [hf, norm_mul, norm_mul, norm_mul (j.factorial : K)] at hP
  have n1 : 0 < ‖(j.factorial : K)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 j.factorial_ne_zero)
  have n2 : 0 < ‖(s.factorial : K)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 s.factorial_ne_zero)
  have h1 : ‖(((j + s).choose j : ℕ) : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _
  refine le_of_mul_le_mul_right ?_ (mul_pos n1 n2)
  calc ‖a - (j : K)‖ * (‖(j.factorial : K)‖ * ‖(s.factorial : K)‖)
      ≤ ‖a - (j : K)‖ * ((∏ i ∈ Finset.range j, ‖a - (i : K)‖) * ∏ i ∈ Finset.range s, ‖a - ((j + 1 + i : ℕ) : K)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul P1 P2 n2.le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
          (norm_nonneg _)
    _ = (∏ i ∈ Finset.range j, ‖a - (i : K)‖) * ‖a - (j : K)‖ * ∏ i ∈ Finset.range s, ‖a - ((j + 1 + i : ℕ) : K)‖ := by
        ring
    _ ≤ ‖((j + 1 + s : ℕ) : K)‖ * ‖(((j + s).choose j : ℕ) : K)‖ * (‖(j.factorial : K)‖ * ‖(s.factorial : K)‖) := hP
    _ ≤ ‖((j + 1 + s : ℕ) : K)‖ * (‖(j.factorial : K)‖ * ‖(s.factorial : K)‖) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) h1) (mul_pos n1 n2).le

variable (p K) in
include p in
theorem norm_p_lt : ‖(p : K)‖ < 1 := by
  rw [norm_nat p K]
  exact Padic.norm_p_lt_one

theorem forward {a : K} (h : Convergent a) : ∃ x : ℤ_[p], a = algebraMap ℚ_[p] K x := by
  obtain ⟨f, hf, hc⟩ := h
  have hcont : Continuous fun x : ℤ_[p] => algebraMap ℚ_[p] K x :=
    (continuous_algebraMap ℚ_[p] K).comp continuous_subtype_val
  have hcl : IsClosed (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] K x) := (isCompact_range hcont).isClosed
  have hm : a ∈ closure (Set.range fun x : ℤ_[p] => algebraMap ℚ_[p] K x) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hε (norm_p_lt p K)
    obtain ⟨j, hj⟩ := near_nat p (prod_le hf hc) (p ^ s) (pow_pos (Fact.out : p.Prime).pos s)
    refine ⟨_, ⟨(j : ℤ_[p]), rfl⟩, ?_⟩
    have e : algebraMap ℚ_[p] K ((j : ℤ_[p]) : ℚ_[p]) = (j : K) := by
      rw [PadicInt.coe_natCast, map_natCast]
    change dist a (algebraMap ℚ_[p] K ((j : ℤ_[p]) : ℚ_[p])) < ε
    rw [e, dist_eq_norm]
    refine lt_of_le_of_lt hj ?_
    rw [Nat.cast_pow, norm_pow]
    exact hs
  rw [hcl.closure_eq] at hm
  obtain ⟨x, hx⟩ := hm
  exact ⟨x, hx.symm⟩

theorem norm_prod_int (x : ℤ_[p]) (n : ℕ) :
    ‖∏ j ∈ Finset.range n, (algebraMap ℚ_[p] K x - (j : K))‖ = ‖(ascPochhammer ℤ_[p] n).eval (-x)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, norm_mul, ih, ascPochhammer_succ_eval, norm_mul]
    congr 1
    have e : algebraMap ℚ_[p] K x - (n : K) = algebraMap ℚ_[p] K ((x - n : ℤ_[p]) : ℚ_[p]) := by
      rw [PadicInt.coe_sub, PadicInt.coe_natCast, map_sub, map_natCast]
    rw [e, norm_alg, ← PadicInt.norm_def, ← norm_neg]
    congr 1
    ring

theorem backward (x : ℤ_[p]) : Convergent (algebraMap ℚ_[p] K x) := by
  haveI := char_zero p K
  set a := algebraMap ℚ_[p] K x with ha
  let f : PowerSeries K := PowerSeries.mk fun n => (∏ j ∈ Finset.range n, (a - (j : K))) / (n.factorial : K)
  have hfac : ∀ n : ℕ, (n.factorial : K) ≠ 0 := fun n => Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hle : ∀ n, ‖coeff n f‖ ≤ 1 := by
    intro n
    rw [coeff_mk, norm_div]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [ha, norm_prod_int, norm_nat p K]
    refine (PadicInt.norm_ascPochhammer_le n (-x)).trans (le_of_eq ?_)
    rw [PadicInt.norm_def, PadicInt.coe_natCast]
  refine ⟨f, horizontal_of_rec ?_ ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  · intro n
    have h1 := hfac n
    have h2 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [coeff_mk, coeff_mk, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
  · intro r hr0 hr1
    refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
    exact mul_le_of_le_one_left (pow_nonneg hr0.le _) (hle n)

variable (p K) in
include p in
theorem pow_tendsto : Tendsto (fun n : ℕ => (p : K) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt p K)

theorem no_disc (hs : ¬ Function.Surjective (algebraMap ℚ_[p] K)) {a : K} (ha : Convergent a) :
    ¬ {b : K | Convergent b} ∈ 𝓝 a := by
  haveI := char_zero p K
  intro hU
  obtain ⟨x, hx⟩ := forward (p := p) ha
  apply hs
  intro z
  have ht : Tendsto (fun n : ℕ => a + (p : K) ^ n * z) atTop (𝓝 a) := by
    have := (tendsto_const_nhds (x := a)).add ((pow_tendsto p K).mul_const z)
    rwa [zero_mul, add_zero] at this
  obtain ⟨n, hn⟩ := (ht.eventually hU).exists
  obtain ⟨y, hy⟩ := forward (p := p) hn
  have hp : (p : K) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨((y : ℚ_[p]) - x) / (p : ℚ_[p]) ^ n, ?_⟩
  rw [map_div₀, map_sub, map_pow, map_natCast, ← hy, ← hx]
  field_simp
  ring

variable (p) in
include p in
theorem no_equations {a : K} (ha : Convergent a) (F : K → K) (hF : AnalyticAt K F a)
    (h0 : ∀ᶠ b in 𝓝 a, Convergent b → F b = 0) : ∀ᶠ b in 𝓝 a, F b = 0 := by
  haveI := char_zero p K
  rcases hF.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx⟩ := forward (p := p) ha
    have ht : Tendsto (fun n : ℕ => a + (p : K) ^ n) atTop (𝓝 a) := by
      have := (tendsto_const_nhds (x := a)).add (pow_tendsto p K)
      rwa [add_zero] at this
    rw [eventually_nhdsWithin_iff] at h
    obtain ⟨n, h1, h2⟩ := ((ht.eventually h0).and (ht.eventually h)).exists
    have hp : (p : K) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    refine h2 ?_ (h1 ?_)
    · intro he
      exact hp (add_eq_left.1 he)
    · have e : a + (p : K) ^ n = algebraMap ℚ_[p] K ((x + (p : ℤ_[p]) ^ n : ℤ_[p]) : ℚ_[p]) := by
        rw [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_natCast, map_add, map_pow, map_natCast, hx]
      rw [e]
      exact backward _

/-- The logarithm of 1 + t. -/
noncomputable def logSeries (K : Type) [NontriviallyNormedField K] : PowerSeries K :=
  PowerSeries.mk fun n => -(-1) ^ n / (n : K)

variable (p K) in
include p in
theorem log_deriv : (1 + X) * derivative K (logSeries K) = 1 := by
  haveI := char_zero p K
  have h : ∀ n, coeff n (derivative K (logSeries K)) = (-1) ^ n := by
    intro n
    have h2 : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [coeff_derivative, logSeries, coeff_mk]
    push_cast
    rw [div_mul_cancel₀ _ h2]
    ring
  ext n
  cases n with
  | zero => rw [coeff_zero_mul, h, coeff_zero_one, pow_zero]
  | succ n =>
    rw [coeff_succ_mul, h, h, coeff_one, if_neg (Nat.succ_ne_zero n)]
    ring

variable (p) in
include p in
theorem deform {a : K} {f : PowerSeries K} (h : IsHorizontal a f) (hc : ConvergesOnDisc f) (b : K) :
    ∃ g : PowerSeries K, constantCoeff g = 0 ∧ (1 + X) * derivative K g = C a * g + C b * f ∧
      ConvergesOnDisc g := by
  haveI := char_zero p K
  have hf1 : ∀ n, ‖coeff n f‖ ≤ 1 := by
    intro n
    have h1 := prod_le h hc n
    rw [← prod_form h n, norm_mul] at h1
    have n1 : 0 < ‖(n.factorial : K)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 n.factorial_ne_zero)
    exact le_of_mul_le_mul_left (by rwa [mul_one]) n1
  have hL : ∀ n : ℕ, ‖coeff n (logSeries K)‖ ≤ n := by
    intro n
    rw [logSeries, coeff_mk, norm_div, norm_neg, norm_pow, norm_neg, norm_one, one_pow, one_div]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp
    · exact norm_nat_inv p K n h0.ne'
  have hLf : ∀ n : ℕ, ‖coeff n (logSeries K * f)‖ ≤ n := by
    intro n
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Nat.cast_nonneg n) fun q hq => ?_
    rw [norm_mul]
    have h1 := hL q.1
    have h2 : ((q.1 : ℕ) : ℝ) ≤ n := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      exact_mod_cast (by omega : q.1 ≤ n)
    calc ‖coeff q.1 (logSeries K)‖ * ‖coeff q.2 f‖ ≤ ‖coeff q.1 (logSeries K)‖ * 1 :=
          mul_le_mul_of_nonneg_left (hf1 _) (norm_nonneg _)
      _ ≤ n := by linarith
  refine ⟨C b * (logSeries K * f), ?_, ?_, ?_⟩
  · have : constantCoeff (logSeries K) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, logSeries, coeff_mk]
      simp
    rw [map_mul, map_mul, this, zero_mul, mul_zero]
  · rw [deriv_C_mul, Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination C b * f * log_deriv p K + C b * logSeries K * h.2
  · intro r hr0 hr1
    have ht : Tendsto (fun n : ℕ => ‖b‖ * ((n : ℝ) * r ^ n)) atTop (𝓝 0) := by
      have := (tendsto_self_mul_const_pow_of_lt_one hr0.le hr1).const_mul ‖b‖
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) (fun n => ?_) ht
    rw [coeff_C_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hLf n) (pow_nonneg hr0.le _)) (norm_nonneg _)

end norms

end OMA.P56704

open OMA.P56704 in
theorem OMA.solution : type_of% @OMA.S_mo_56704.main := by
  intro p _ K _ _ _
  refine ⟨fun a => ⟨fun h => forward h, ?_⟩, fun hs a ha => no_disc hs ha,
    fun a ha F hF h0 => no_equations p ha F hF h0, fun a f h hc b => deform p h hc b⟩
  rintro ⟨x, rfl⟩
  exact backward x
