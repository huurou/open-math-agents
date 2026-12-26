import OMAReductions.R_oeis_a242085_R1_H2_R1
import Mathlib

open Filter Finset
open scoped Topology

-- Step oeis-a242085.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a242085.R1.H2.R1
-- Credit: @chrisneeley

private lemma partial_summation (f : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Icc 1 n, f j / (j : ℝ) =
      (∑ i ∈ range n, f (i + 1)) / (n : ℝ) +
      ∑ k ∈ Icc 1 (n - 1), (∑ i ∈ range k, f (i + 1)) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc1 : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot1 : m + 1 ∉ Icc 1 m := by simp
    rw [hIcc1, sum_insert hnot1, ih]
    have hm1 : m + 1 - 1 = m := by omega
    rw [hm1]
    have hIcc2 : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot2 : m ∉ Icc 1 (m - 1) := by simp; omega
    rw [hIcc2, sum_insert hnot2, sum_range_succ]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    push_cast
    field_simp
    ring

private lemma cesaro_mean {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 (n - 1), a k) / (n : ℝ)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := ha (ε / 2) (by linarith)
  let C : ℝ := ∑ k ∈ Icc 1 M, |a k - L|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((C + |L|) / (ε / 2))
  refine ⟨max (M + 1) (max N₁ 1), fun n hn => ?_⟩
  have hnM : M + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq]
  have hcard : (Icc 1 (n - 1)).card = n - 1 := by simp
  have hrew : (∑ k ∈ Icc 1 (n - 1), a k) / (n : ℝ) - L =
      ((∑ k ∈ Icc 1 (n - 1), (a k - L)) - L) / (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hsub]
    field_simp
    ring
  rw [hrew, abs_div, abs_of_pos hn_pos]
  have hsplit : ∑ k ∈ Icc 1 (n - 1), (a k - L) =
      (∑ k ∈ Icc 1 M, (a k - L)) + (∑ k ∈ Icc (M + 1) (n - 1), (a k - L)) := by
    have hunion : Icc 1 (n - 1) = Icc 1 M ∪ Icc (M + 1) (n - 1) := by
      ext x
      simp only [mem_Icc, mem_union]
      omega
    have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) (n - 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Icc] at hx1 hx2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have htail_le : |∑ k ∈ Icc (M + 1) (n - 1), (a k - L)| ≤ (n : ℝ) * (ε / 2) := by
    calc
      |∑ k ∈ Icc (M + 1) (n - 1), (a k - L)|
          ≤ ∑ k ∈ Icc (M + 1) (n - 1), |a k - L| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Icc (M + 1) (n - 1), (ε / 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkM : M ≤ k := by
              have := (Finset.mem_Icc.mp hk).1
              omega
            have := hM k hkM
            rw [Real.dist_eq] at this
            exact le_of_lt this
      _ = ((Icc (M + 1) (n - 1)).card : ℝ) * (ε / 2) := by simp
      _ ≤ (n : ℝ) * (ε / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            have hcle : (Icc (M + 1) (n - 1)).card ≤ n := by
              simp only [Nat.card_Icc]
              omega
            exact_mod_cast hcle
  have hhead_le : |∑ k ∈ Icc 1 M, (a k - L)| ≤ C :=
    Finset.abs_sum_le_sum_abs _ _
  have hnum_le : |(∑ k ∈ Icc 1 (n - 1), (a k - L)) - L| ≤ C + |L| + (n : ℝ) * (ε / 2) := by
    rw [hsplit]
    have h1 : |(∑ k ∈ Icc 1 M, (a k - L)) + (∑ k ∈ Icc (M + 1) (n - 1), (a k - L)) - L| ≤
        |∑ k ∈ Icc 1 M, (a k - L)| + |∑ k ∈ Icc (M + 1) (n - 1), (a k - L)| + |L| := by
      calc
        _ = |((∑ k ∈ Icc 1 M, (a k - L)) + (∑ k ∈ Icc (M + 1) (n - 1), (a k - L))) + (-L)| := by rw [sub_eq_add_neg]
        _ ≤ |(∑ k ∈ Icc 1 M, (a k - L)) + (∑ k ∈ Icc (M + 1) (n - 1), (a k - L))| + |-L| := abs_add_le _ _
        _ ≤ |∑ k ∈ Icc 1 M, (a k - L)| + |∑ k ∈ Icc (M + 1) (n - 1), (a k - L)| + |L| := by
            rw [abs_neg]; linarith [abs_add_le (∑ k ∈ Icc 1 M, (a k - L)) (∑ k ∈ Icc (M + 1) (n - 1), (a k - L))]
    linarith
  have hCL_lt : C + |L| < (n : ℝ) * (ε / 2) := by
    have h1 : (C + |L|) / (ε / 2) < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast hnN₁)
    rwa [div_lt_iff₀ (by linarith)] at h1
  rw [div_lt_iff₀ hn_pos]
  linarith

theorem OMA.solution : OMA.R_oeis_a242085_R1_H2_R1.H1 := by
  intro f hf
  let a : ℕ → ℝ := fun k => ((∑ i ∈ range k, f (i + 1)) / (k : ℝ) ^ 2) * ((k : ℝ) / ((k : ℝ) + 1))
  have hratio : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp
    ring
  have ha : Tendsto a atTop (𝓝 (1 / 2)) := by
    simpa [a] using hf.mul hratio
  have hces : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 (n - 1), a k) / (n : ℝ)) atTop (𝓝 (1 / 2)) :=
    cesaro_mean ha
  have hsum : Tendsto (fun n : ℕ =>
      (∑ i ∈ range n, f (i + 1)) / (n : ℝ) ^ 2 + (∑ k ∈ Icc 1 (n - 1), a k) / (n : ℝ))
      atTop (𝓝 (1 / 2 + 1 / 2)) := hf.add hces
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [hhalf] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [partial_summation f n hn, add_div]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (∑ i ∈ range n, f (i + 1)) / (n : ℝ) / (n : ℝ) = (∑ i ∈ range n, f (i + 1)) / (n : ℝ) ^ 2 := by
    rw [div_div, sq]
  rw [h1]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  dsimp [a]
  field_simp
