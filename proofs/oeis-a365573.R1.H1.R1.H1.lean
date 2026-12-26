import OMAReductions.R_oeis_a365573_R1_H1_R1
import Mathlib

namespace OMA.P_oeis_a365573_R1_H1_R1_H1

open Filter Finset
open scoped BigOperators Topology

private lemma mul_half_pow_le (k m : ℕ) (hm : k + 2 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    (m : ℝ) * t ^ (m - (k + 2)) ≤ (k : ℝ) + 2 := by
  have h1 : (m : ℝ) * t ^ (m - (k + 2)) ≤ (m : ℝ) * ((1 : ℝ) / 2) ^ (m - (k + 2)) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht _) (Nat.cast_nonneg m)
  refine le_trans h1 ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub : k + 2 + d - (k + 2) = d := by omega
  rw [hsub]
  clear hm h1 hsub
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ((k + 2 + (d + 1) : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (d + 1) ≤
        ((k + 2 + d : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ d := by
      rw [pow_succ]
      have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ d := by positivity
      have hlin : ((k + 2 + (d + 1) : ℕ) : ℝ) * (1 / 2) ≤ ((k + 2 + d : ℕ) : ℝ) := by
        push_cast
        linarith
      nlinarith
    exact le_trans hstep ih

private lemma sum_decomp (u : ℕ → ℕ) (N k : ℕ) (t : ℝ) :
    (∑ i ∈ Icc 1 N, ((u i : ℝ) * t ^ (u i - 1) - t ^ (u i))) =
    (∑ j ∈ range (k + 1),
      ((((j : ℝ) + 1) * (((Icc 1 N).filter fun i => u i = j + 1).card : ℝ) -
        (((Icc 1 N).filter fun i => u i = j).card : ℝ)) * t ^ j)) +
    (∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) -
    (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) := by
  have hsplit1 : (∑ i ∈ Icc 1 N, ((u i : ℝ) * t ^ (u i - 1) - t ^ (u i))) =
      (∑ i ∈ Icc 1 N, (u i : ℝ) * t ^ (u i - 1)) - (∑ i ∈ Icc 1 N, t ^ (u i)) :=
    Finset.sum_sub_distrib _ _
  rw [hsplit1]
  have hA : (∑ i ∈ Icc 1 N, (u i : ℝ) * t ^ (u i - 1)) =
      (∑ j ∈ range (k + 1), ((j : ℝ) + 1) * (((Icc 1 N).filter fun i => u i = j + 1).card : ℝ) * t ^ j) +
      (∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun i => u i ≤ k + 1)]
    congr 1
    · have hpart : (∑ i ∈ (Icc 1 N).filter (fun i => u i ≤ k + 1), (u i : ℝ) * t ^ (u i - 1)) =
          ∑ m ∈ range (k + 2), ∑ i ∈ ((Icc 1 N).filter (fun i => u i ≤ k + 1)).filter (fun i => u i = m),
            (u i : ℝ) * t ^ (u i - 1) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to ?_ _
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      rw [hpart, Finset.sum_range_succ']
      have h0 : (∑ i ∈ ((Icc 1 N).filter (fun i => u i ≤ k + 1)).filter (fun i => u i = 0),
          (u i : ℝ) * t ^ (u i - 1)) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        simp [hi.2]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < k + 1 := Finset.mem_range.mp hj
      have hfilt : ((Icc 1 N).filter (fun i => u i ≤ k + 1)).filter (fun i => u i = j + 1) =
          (Icc 1 N).filter (fun i => u i = j + 1) := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
      rw [hfilt]
      have hcongr : (∑ i ∈ (Icc 1 N).filter (fun i => u i = j + 1), (u i : ℝ) * t ^ (u i - 1)) =
          ∑ _i ∈ (Icc 1 N).filter (fun i => u i = j + 1), ((j : ℝ) + 1) * t ^ j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        rw [hi.2]
        simp
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      ring
    · congr 1; ext i; simp only [Finset.mem_filter, not_le]
  have hB : (∑ i ∈ Icc 1 N, t ^ (u i)) =
      (∑ j ∈ range (k + 1), (((Icc 1 N).filter fun i => u i = j).card : ℝ) * t ^ j) +
      (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun i => u i ≤ k)]
    congr 1
    · have hpart : (∑ i ∈ (Icc 1 N).filter (fun i => u i ≤ k), t ^ (u i)) =
          ∑ j ∈ range (k + 1), ∑ i ∈ ((Icc 1 N).filter (fun i => u i ≤ k)).filter (fun i => u i = j),
            t ^ (u i) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to ?_ _
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      rw [hpart]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < k + 1 := Finset.mem_range.mp hj
      have hfilt : ((Icc 1 N).filter (fun i => u i ≤ k)).filter (fun i => u i = j) =
          (Icc 1 N).filter (fun i => u i = j) := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
      rw [hfilt]
      have hcongr : (∑ i ∈ (Icc 1 N).filter (fun i => u i = j), t ^ (u i)) =
          ∑ _i ∈ (Icc 1 N).filter (fun i => u i = j), t ^ j := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        rw [hi.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    · congr 1; ext i; simp only [Finset.mem_filter, not_le]
  rw [hA, hB]
  have hsub : (∑ j ∈ range (k + 1),
      ((((j : ℝ) + 1) * (((Icc 1 N).filter fun i => u i = j + 1).card : ℝ) -
        (((Icc 1 N).filter fun i => u i = j).card : ℝ)) * t ^ j)) =
      (∑ j ∈ range (k + 1), ((j : ℝ) + 1) * (((Icc 1 N).filter fun i => u i = j + 1).card : ℝ) * t ^ j) -
      (∑ j ∈ range (k + 1), (((Icc 1 N).filter fun i => u i = j).card : ℝ) * t ^ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub]
  ring

end OMA.P_oeis_a365573_R1_H1_R1_H1

open OMA.P_oeis_a365573_R1_H1_R1_H1 Filter Finset in
open scoped BigOperators Topology in
theorem OMA.solution : OMA.R_oeis_a365573_R1_H1_R1.H1 := by
  intro u hu p k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let d : ℕ → ℕ → ℝ := fun j N => ((j : ℝ) + 1) * p (j + 1) N - p j N
    change Tendsto (fun N => d k N) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let t : ℝ := min (1 / 2) (ε / (2 * ((k : ℝ) + 3)))
    have ht0 : 0 < t := by
      dsimp [t]
      exact lt_min (by norm_num) (by positivity)
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_eps : ((k : ℝ) + 3) * t ≤ ε / 2 := by
      have h1 : t ≤ ε / (2 * ((k : ℝ) + 3)) := min_le_right _ _
      have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hk3)
      have h3 : ((k : ℝ) + 3) * (ε / (2 * ((k : ℝ) + 3))) = ε / 2 := by
        field_simp [ne_of_gt hk3]
      linarith
    have hS : Tendsto (fun N : ℕ =>
        ((∑ i ∈ Icc 1 N, ((u i : ℝ) * t ^ (u i - 1) - t ^ (u i))) / N) / t ^ k)
        atTop (𝓝 0) := by
      simpa using (hu t ht0 ht_half).div_const (t ^ k)
    have hprev : Tendsto (fun N : ℕ =>
        ∑ j ∈ range k, d j N * t ^ j / t ^ k) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ range k, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum (range k) fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hdj : Tendsto (fun N => d j N) atTop (𝓝 0) := ih j hjk
      simpa using (hdj.mul_const (t ^ j)).div_const (t ^ k)
    have hcomb : Tendsto (fun N : ℕ =>
        ((∑ i ∈ Icc 1 N, ((u i : ℝ) * t ^ (u i - 1) - t ^ (u i))) / N) / t ^ k -
          ∑ j ∈ range k, d j N * t ^ j / t ^ k) atTop (𝓝 0) := by
      simpa using hS.sub hprev
    rw [Metric.tendsto_atTop] at hcomb
    obtain ⟨N₀, hN₀⟩ := hcomb (ε / 2) (by linarith)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have htk_pos : 0 < t ^ k := pow_pos ht0 k
    have htk_ne : t ^ k ≠ 0 := ne_of_gt htk_pos
    have hmain := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [Real.dist_eq, sub_zero] at hmain ⊢
    -- Algebraic identity from sum_decomp
    have hdecomp := sum_decomp u N k t
    have hd_eq : d k N =
        (((∑ i ∈ Icc 1 N, ((u i : ℝ) * t ^ (u i - 1) - t ^ (u i))) / N) / t ^ k -
          ∑ j ∈ range k, d j N * t ^ j / t ^ k) -
        ((∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ) -
         (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)) / t ^ k := by
      have hsum_d : (∑ j ∈ range (k + 1),
          ((((j : ℝ) + 1) * (((Icc 1 N).filter fun i => u i = j + 1).card : ℝ) -
            (((Icc 1 N).filter fun i => u i = j).card : ℝ)) * t ^ j)) / (N : ℝ) =
          (∑ j ∈ range k, d j N * t ^ j) + d k N * t ^ k := by
        rw [Finset.sum_div, Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [d, p]
          ring
        · dsimp [d, p]
          ring
      have h1 : (∑ i ∈ Icc 1 N, ((u i : ℝ) * t ^ (u i - 1) - t ^ (u i))) / (N : ℝ) =
          ((∑ j ∈ range k, d j N * t ^ j) + d k N * t ^ k) +
          ((∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ) -
           (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)) := by
        rw [hdecomp, sub_div, add_div, hsum_d]
        ring
      have h2 : (∑ j ∈ range k, d j N * t ^ j) / t ^ k =
          ∑ j ∈ range k, d j N * t ^ j / t ^ k := Finset.sum_div _ _ _
      rw [h1, add_div, add_div, h2]
      field_simp [htk_ne]
      ring
    -- Bound the tail
    have htail1 : |∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)| ≤
        (N : ℝ) * (((k : ℝ) + 2) * t * t ^ k) := by
      have hnonneg : 0 ≤ ∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1) :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [abs_of_nonneg hnonneg]
      have hterm : ∀ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i),
          (u i : ℝ) * t ^ (u i - 1) ≤ ((k : ℝ) + 2) * t * t ^ k := by
        intro i hi
        simp only [Finset.mem_filter] at hi
        have hm : k + 2 ≤ u i := by omega
        have hexp : u i - 1 = (u i - (k + 2)) + 1 + k := by omega
        rw [hexp, pow_add, pow_add, pow_one]
        have hle := mul_half_pow_le k (u i) hm (le_of_lt ht0) ht_half
        calc (u i : ℝ) * (t ^ (u i - (k + 2)) * t * t ^ k)
            = ((u i : ℝ) * t ^ (u i - (k + 2))) * (t * t ^ k) := by ring
          _ ≤ ((k : ℝ) + 2) * (t * t ^ k) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = ((k : ℝ) + 2) * t * t ^ k := by ring
      have hcard : (((Icc 1 N).filter (fun i => k + 1 < u i)).card : ℝ) ≤ (N : ℝ) := by
        have h1 : ((Icc 1 N).filter (fun i => k + 1 < u i)).card ≤ (Icc 1 N).card :=
          Finset.card_filter_le _ _
        have h2 : (Icc 1 N).card = N := by simp
        exact_mod_cast (h2 ▸ h1)
      calc (∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1))
          ≤ ∑ _i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), ((k : ℝ) + 2) * t * t ^ k :=
            Finset.sum_le_sum hterm
        _ = (((Icc 1 N).filter (fun i => k + 1 < u i)).card : ℝ) * (((k : ℝ) + 2) * t * t ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (((k : ℝ) + 2) * t * t ^ k) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
    have htail2 : |∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)| ≤
        (N : ℝ) * (t * t ^ k) := by
      have hnonneg : 0 ≤ ∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i) :=
        Finset.sum_nonneg fun _ _ => by positivity
      rw [abs_of_nonneg hnonneg]
      have hterm : ∀ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i) ≤ t * t ^ k := by
        intro i hi
        simp only [Finset.mem_filter] at hi
        have hle : k + 1 ≤ u i := by omega
        calc t ^ (u i) ≤ t ^ (k + 1) := pow_le_pow_of_le_one (le_of_lt ht0) (by linarith) hle
          _ = t * t ^ k := by rw [pow_succ, mul_comm]
      have hcard : (((Icc 1 N).filter (fun i => k < u i)).card : ℝ) ≤ (N : ℝ) := by
        have h1 : ((Icc 1 N).filter (fun i => k < u i)).card ≤ (Icc 1 N).card :=
          Finset.card_filter_le _ _
        have h2 : (Icc 1 N).card = N := by simp
        exact_mod_cast (h2 ▸ h1)
      calc (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i))
          ≤ ∑ _i ∈ (Icc 1 N).filter (fun i => k < u i), t * t ^ k := Finset.sum_le_sum hterm
        _ = (((Icc 1 N).filter (fun i => k < u i)).card : ℝ) * (t * t ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (t * t ^ k) := mul_le_mul_of_nonneg_right hcard (by positivity)
    have htail : |((∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ) -
        (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)) / t ^ k| ≤ ε / 2 := by
      rw [abs_div, abs_of_pos htk_pos, div_le_iff₀ htk_pos]
      have htri : |(∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ) -
          (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)| ≤
          |∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)| / (N : ℝ) +
          |∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)| / (N : ℝ) := by
        calc |(∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ) -
              (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)|
            ≤ |(∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ)| +
              |(∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)| := abs_sub _ _
          _ = _ := by rw [abs_div, abs_div, abs_of_pos hNpos]
      have hb1 : |∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)| / (N : ℝ) ≤
          ((k : ℝ) + 2) * t * t ^ k := by
        rw [div_le_iff₀ hNpos]; linarith
      have hb2 : |∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)| / (N : ℝ) ≤ t * t ^ k := by
        rw [div_le_iff₀ hNpos]; linarith
      calc |(∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ) -
            (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)|
          ≤ ((k : ℝ) + 2) * t * t ^ k + t * t ^ k := by linarith
        _ = (((k : ℝ) + 3) * t) * t ^ k := by ring
        _ ≤ (ε / 2) * t ^ k := mul_le_mul_of_nonneg_right ht_eps (le_of_lt htk_pos)
    rw [hd_eq]
    calc |(((∑ i ∈ Icc 1 N, ((u i : ℝ) * t ^ (u i - 1) - t ^ (u i))) / (N : ℝ)) / t ^ k -
            ∑ j ∈ range k, d j N * t ^ j / t ^ k) -
          ((∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ) -
           (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)) / t ^ k|
        ≤ |(((∑ i ∈ Icc 1 N, ((u i : ℝ) * t ^ (u i - 1) - t ^ (u i))) / (N : ℝ)) / t ^ k -
            ∑ j ∈ range k, d j N * t ^ j / t ^ k)| +
          |((∑ i ∈ (Icc 1 N).filter (fun i => k + 1 < u i), (u i : ℝ) * t ^ (u i - 1)) / (N : ℝ) -
           (∑ i ∈ (Icc 1 N).filter (fun i => k < u i), t ^ (u i)) / (N : ℝ)) / t ^ k| := abs_sub _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
