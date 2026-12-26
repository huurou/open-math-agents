import OMAReductions.R_oeis_a370488_R1_H1_R1
import Mathlib

open Filter Finset
open scoped Topology

namespace OMA.P_oeis_a370488_R1_H1_R1_H1

private def w (i : ℕ) : ℝ := 12 * ((i : ℝ) + 1) ^ 2 + 2

private lemma w_pos (i : ℕ) : 0 < w i := by
  unfold w
  positivity

private lemma w_eq_diff (i : ℕ) :
    w i = (((i + 1 : ℕ) : ℝ) + 1) ^ 4 - ((i + 1 : ℕ) : ℝ) ^ 4 -
      ((((i : ℕ) : ℝ) + 1) ^ 4 - ((i : ℕ) : ℝ) ^ 4) := by
  unfold w
  push_cast
  ring

private lemma abel_sum (h : ℕ → ℝ) (k : ℕ) :
    let T : ℕ → ℝ := fun n => ∑ i ∈ range n, (h (i + 1) - h i) / w i
    h k - h 0 = w k * T k - ∑ i ∈ range k, (w (i + 1) - w i) * T (i + 1) := by
  intro T
  induction k with
  | zero =>
    simp [T]
  | succ k ih =>
    have hstep : h (k + 1) - h k = w k * (T (k + 1) - T k) := by
      have hT : T (k + 1) - T k = (h (k + 1) - h k) / w k := by
        simp [T, sum_range_succ]
      rw [hT, mul_div_cancel₀ _ (w_pos k).ne']
    rw [sum_range_succ]
    linarith

private lemma solve_zero (h : ℕ → ℝ)
    (hT : Tendsto (fun n : ℕ => (∑ i ∈ range n, (h (i + 1) - h i) / w i) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, h k) / (n : ℝ) ^ 4) atTop (𝓝 0) := by
  let T : ℕ → ℝ := fun n => ∑ i ∈ range n, (h (i + 1) - h i) / w i
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 100
  have hδ : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hT) δ hδ
  set C : ℝ := ∑ j ∈ range (M + 1), |T j|
  have hC_nonneg : 0 ≤ C := sum_nonneg fun j _ => abs_nonneg _
  have hT_bound : ∀ j : ℕ, |T j| ≤ C + δ * (j : ℝ) := by
    intro j
    by_cases hj : j ≤ M
    · have hmem : j ∈ range (M + 1) := mem_range.mpr (by omega)
      have hle : |T j| ≤ C := single_le_sum (f := fun i => |T i|) (fun i _ => abs_nonneg _) hmem
      have hδj : 0 ≤ δ * (j : ℝ) := by positivity
      linarith
    · push Not at hj
      have hjM : M ≤ j := by omega
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hdist := hM j hjM
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hj_pos, div_lt_iff₀ hj_pos] at hdist
      linarith
  have hh_bound : ∀ k : ℕ, |h k| ≤ |h 0| + 50 * C * ((k : ℝ) + 1) ^ 2 + 50 * δ * ((k : ℝ) + 1) ^ 3 := by
    intro k
    have habel := abel_sum h k
    have hhk : h k = h 0 + w k * T k - ∑ i ∈ range k, (w (i + 1) - w i) * T (i + 1) := by
      linarith
    have hw_le : w k ≤ 14 * ((k : ℝ) + 1) ^ 2 := by
      unfold w
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have h1 : |w k * T k| ≤ 14 * C * ((k : ℝ) + 1) ^ 2 + 14 * δ * ((k : ℝ) + 1) ^ 3 := by
      rw [abs_mul, abs_of_pos (w_pos k)]
      have hTk := hT_bound k
      have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hmul : w k * |T k| ≤ (14 * ((k : ℝ) + 1) ^ 2) * (C + δ * ((k : ℝ) + 1)) := by
        apply mul_le_mul hw_le _ (abs_nonneg _) (by positivity)
        linarith
      nlinarith
    have h2 : |∑ i ∈ range k, (w (i + 1) - w i) * T (i + 1)| ≤
        36 * C * ((k : ℝ) + 1) ^ 2 + 36 * δ * ((k : ℝ) + 1) ^ 3 := by
      calc |∑ i ∈ range k, (w (i + 1) - w i) * T (i + 1)|
          ≤ ∑ i ∈ range k, |(w (i + 1) - w i) * T (i + 1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ range k, (36 * ((k : ℝ) + 1) * (C + δ * ((k : ℝ) + 1))) := by
            apply sum_le_sum
            intro i hi
            have hik : (i : ℝ) + 1 ≤ (k : ℝ) + 1 := by
              have : i < k := mem_range.mp hi
              exact_mod_cast (by omega : i + 1 ≤ k + 1)
            have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
            have hdw_pos : 0 ≤ w (i + 1) - w i := by
              unfold w; push_cast; nlinarith
            have hdw_le : w (i + 1) - w i ≤ 36 * ((k : ℝ) + 1) := by
              unfold w; push_cast; nlinarith
            rw [abs_mul, abs_of_nonneg hdw_pos]
            apply mul_le_mul hdw_le _ (abs_nonneg _) (by positivity)
            have hTi := hT_bound (i + 1)
            push_cast at hTi
            nlinarith
        _ = (k : ℝ) * (36 * ((k : ℝ) + 1) * (C + δ * ((k : ℝ) + 1))) := by
            simp [sum_const]
        _ ≤ ((k : ℝ) + 1) * (36 * ((k : ℝ) + 1) * (C + δ * ((k : ℝ) + 1))) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 36 * C * ((k : ℝ) + 1) ^ 2 + 36 * δ * ((k : ℝ) + 1) ^ 3 := by ring
    have htri : |h k| ≤ |h 0| + |w k * T k| + |∑ i ∈ range k, (w (i + 1) - w i) * T (i + 1)| := by
      rw [hhk]
      calc |h 0 + w k * T k - ∑ i ∈ range k, (w (i + 1) - w i) * T (i + 1)|
          ≤ |h 0 + w k * T k| + |∑ i ∈ range k, (w (i + 1) - w i) * T (i + 1)| := abs_sub _ _
        _ ≤ |h 0| + |w k * T k| + |∑ i ∈ range k, (w (i + 1) - w i) * T (i + 1)| := by
            linarith [abs_add_le (h 0) (w k * T k)]
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((|h 0| + 50 * C) / (ε / 2))
  refine ⟨max N0 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N0 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsum_bound : |∑ k ∈ range n, h k| ≤
      (|h 0| + 50 * C) * (n : ℝ) ^ 3 + 50 * δ * (n : ℝ) ^ 4 := by
    calc |∑ k ∈ range n, h k|
        ≤ ∑ k ∈ range n, |h k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range n, (|h 0| + 50 * C * (n : ℝ) ^ 2 + 50 * δ * (n : ℝ) ^ 3) := by
          apply sum_le_sum
          intro k hk
          have hkn : (k : ℝ) + 1 ≤ (n : ℝ) := by
            have : k < n := mem_range.mp hk
            exact_mod_cast (by omega : k + 1 ≤ n)
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hsq : ((k : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
          have hcu : ((k : ℝ) + 1) ^ 3 ≤ (n : ℝ) ^ 3 := by nlinarith
          have hbk := hh_bound k
          nlinarith
      _ = (n : ℝ) * (|h 0| + 50 * C * (n : ℝ) ^ 2 + 50 * δ * (n : ℝ) ^ 3) := by
          simp [sum_const]; ring
      _ ≤ (|h 0| + 50 * C) * (n : ℝ) ^ 3 + 50 * δ * (n : ℝ) ^ 4 := by
          have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          have h0nn : 0 ≤ |h 0| := abs_nonneg _
          have h12 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have h13 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
          have hmul0 : |h 0| * (n : ℝ) ≤ |h 0| * (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left h13 h0nn
          linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (pow_pos hn_pos 4),
      div_lt_iff₀ (pow_pos hn_pos 4)]
  have hN0_le : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N0 1) hn
  have hlt : (|h 0| + 50 * C) < (ε / 2) * (n : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp (lt_of_lt_of_le hN0 hN0_le)
    linarith
  have hpow3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hmul : (|h 0| + 50 * C) * (n : ℝ) ^ 3 < (ε / 2) * (n : ℝ) ^ 4 := by
    have := mul_lt_mul_of_pos_right hlt hpow3
    linarith
  have h50 : 50 * δ * (n : ℝ) ^ 4 = (ε / 2) * (n : ℝ) ^ 4 := by unfold δ; ring
  linarith

end OMA.P_oeis_a370488_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a370488_R1_H1_R1.H1 := by
  open OMA.P_oeis_a370488_R1_H1_R1_H1 in
  intro f d hf
  let h : ℕ → ℝ := fun k => f k - d * (((k : ℝ) + 1) ^ 4 - (k : ℝ) ^ 4)
  have hT : Tendsto (fun n : ℕ => (∑ i ∈ range n, (h (i + 1) - h i) / w i) / (n : ℝ))
      atTop (𝓝 0) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (∑ i ∈ range n, (h (i + 1) - h i) / w i) / (n : ℝ) =
        (∑ i ∈ range n, (f (i + 1) - f i) / (12 * ((i : ℝ) + 1) ^ 2 + 2)) / (n : ℝ) - d := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hterm : ∀ i : ℕ, (h (i + 1) - h i) / w i =
          (f (i + 1) - f i) / w i - d := by
        intro i
        have hdiff : h (i + 1) - h i = (f (i + 1) - f i) - d * w i := by
          simp only [h, w_eq_diff]
          ring
        rw [hdiff, sub_div, mul_div_cancel_right₀ d (w_pos i).ne']
      simp_rw [hterm, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ d hn_ne, w]
    have hsub : Tendsto (fun n : ℕ =>
        (∑ i ∈ range n, (f (i + 1) - f i) / (12 * ((i : ℝ) + 1) ^ 2 + 2)) / (n : ℝ) - d)
        atTop (𝓝 (d - d)) := hf.sub tendsto_const_nhds
    rw [sub_self] at hsub
    exact hsub.congr' (heq.mono fun _ h => h.symm)
  have hz := solve_zero h hT
  have heq2 : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ range n, f k) / (n : ℝ) ^ 4 = (∑ k ∈ range n, h k) / (n : ℝ) ^ 4 + d := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn4_ne : (n : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (by exact_mod_cast (by omega : n ≠ 0))
    have hsum_f : ∑ k ∈ range n, f k =
        (∑ k ∈ range n, h k) + d * ∑ k ∈ range n, (((k : ℝ) + 1) ^ 4 - (k : ℝ) ^ 4) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      simp only [h]
      ring
    have htele : ∑ k ∈ range n, (((k : ℝ) + 1) ^ 4 - (k : ℝ) ^ 4) = (n : ℝ) ^ 4 := by
      have := sum_range_sub (fun k : ℕ => (k : ℝ) ^ 4) n
      simpa using this
    rw [hsum_f, htele, add_div, mul_div_cancel_right₀ d hn4_ne]
  have hadd : Tendsto (fun n : ℕ => (∑ k ∈ range n, h k) / (n : ℝ) ^ 4 + d) atTop (𝓝 (0 + d)) :=
    hz.add tendsto_const_nhds
  rw [zero_add] at hadd
  exact hadd.congr' (heq2.mono fun _ h => h.symm)
