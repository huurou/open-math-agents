import OMAStatements.S_mo_144438
import Mathlib

open OMA.S_mo_144438

theorem OMA.solution : type_of% @OMA.S_mo_144438.main := by
  have hcoeff : ∀ n : ℕ, PowerSeries.coeff n eulerSeries = (n.factorial : ℂ) := by
    intro n
    simp [eulerSeries]
  have hnot_sum : ∀ z : ℂ, z ≠ 0 → ¬ Summable (fun n : ℕ => (n.factorial : ℂ) * z ^ n) := by
    intro z hz hsum
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let N : ℕ := Nat.ceil (‖z‖⁻¹) + 1
    have hNz : 1 ≤ (N : ℝ) * ‖z‖ := by
      have h1 : ‖z‖⁻¹ ≤ (N : ℝ) := by
        have := Nat.le_ceil (‖z‖⁻¹)
        push_cast [N]
        linarith
      calc
        (1 : ℝ) = ‖z‖⁻¹ * ‖z‖ := (inv_mul_cancel₀ hzpos.ne').symm
        _ ≤ (N : ℝ) * ‖z‖ := mul_le_mul_of_nonneg_right h1 hzpos.le
    have hmono : ∀ m : ℕ, ‖(N.factorial : ℂ) * z ^ N‖ ≤
        ‖((N + m).factorial : ℂ) * z ^ (N + m)‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        refine ih.trans ?_
        have hstep : N + (m + 1) = (N + m) + 1 := by omega
        rw [hstep, Nat.factorial_succ, pow_succ, Nat.cast_mul]
        simp only [norm_mul, norm_pow, Complex.norm_natCast]
        have hge : 1 ≤ ((N + m + 1 : ℕ) : ℝ) * ‖z‖ := by
          have hle : (N : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + m + 1)
          exact hNz.trans (mul_le_mul_of_nonneg_right hle hzpos.le)
        calc
          ((N + m).factorial : ℝ) * ‖z‖ ^ (N + m)
              = 1 * (((N + m).factorial : ℝ) * ‖z‖ ^ (N + m)) := (one_mul _).symm
          _ ≤ (((N + m + 1 : ℕ) : ℝ) * ‖z‖) * (((N + m).factorial : ℝ) * ‖z‖ ^ (N + m)) :=
              mul_le_mul_of_nonneg_right hge (by positivity)
          _ = ((N + m + 1 : ℕ) : ℝ) * ((N + m).factorial : ℝ) * (‖z‖ ^ (N + m) * ‖z‖) := by ring
    have hbase_pos : 0 < ‖(N.factorial : ℂ) * z ^ N‖ := by
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (pow_pos hzpos N)
    have hzero := hsum.tendsto_atTop_zero.norm
    rw [Metric.tendsto_atTop] at hzero
    obtain ⟨M, hM⟩ := hzero (‖(N.factorial : ℂ) * z ^ N‖) hbase_pos
    have hlt := hM (N + M) (by omega)
    rw [Real.dist_eq, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact (hmono M).not_gt hlt
  refine ⟨hcoeff, hnot_sum, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, hr, hconv⟩
    have hz : ((r / 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith : r / 2 ≠ 0)
    have hnorm : ‖((r / 2 : ℝ) : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    exact hnot_sum _ hz (hconv _ hnorm)
  · ext n
    simp only [map_add, map_sub, map_zero, sub_mul, one_mul]
    have hX : ∀ (f : PowerSeries ℂ) (k : ℕ),
        PowerSeries.coeff k (PowerSeries.X * f) = if k = 0 then 0 else PowerSeries.coeff (k - 1) f := by
      intro f k
      cases k with
      | zero => simp [PowerSeries.coeff_zero_X_mul]
      | succ k => simp [PowerSeries.coeff_succ_X_mul]
    have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 * formalDeriv eulerSeries) =
        if n < 2 then 0 else PowerSeries.coeff (n - 2) (formalDeriv eulerSeries) := by
      rw [sq, mul_assoc, hX]
      cases n with
      | zero => simp
      | succ n =>
        rw [hX]
        cases n with
        | zero => simp
        | succ n => simp
    rw [hX2, hX, hcoeff]
    have h1 : PowerSeries.coeff n (1 : PowerSeries ℂ) = if n = 0 then 1 else 0 :=
      PowerSeries.coeff_one n
    rw [h1]
    cases n with
    | zero =>
      simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte, zero_add, hcoeff]
      simp
    | succ n =>
      cases n with
      | zero =>
        simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, zero_add,
          show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, hcoeff]
        simp
      | succ n =>
        simp only [show ¬ n + 2 < 2 by omega, ↓reduceIte, show n + 2 ≠ 0 by omega,
          show n + 2 - 1 = n + 1 by omega]
        simp only [formalDeriv, PowerSeries.coeff_mk, hcoeff]
        rw [show n + 1 + 1 - 2 + 1 = n + 1 by omega,
          show (n + 1 + 1).factorial = (n + 1 + 1) * (n + 1).factorial from Nat.factorial_succ (n + 1)]
        push_cast
        ring
  · intro p z
    refine summable_of_ne_finset_zero (s := p.support) fun n hn => ?_
    rw [Polynomial.notMem_support_iff.mp hn, zero_mul]
  · rintro ⟨p, hp⟩
    have h := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
    rw [Polynomial.coeff_coe, hcoeff] at h
    have hz : p.coeff (p.natDegree + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
    rw [hz] at h
    have hne : ((p.natDegree + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact hne h.symm
