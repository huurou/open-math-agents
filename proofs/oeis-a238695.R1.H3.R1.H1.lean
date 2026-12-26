import OMAReductions.R_oeis_a238695_R1_H3_R1
import Mathlib

open Filter Finset
open scoped Topology

-- Step oeis-a238695.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a238695.R1.H3.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_oeis_a238695_R1_H3_R1.H1 := by
  intro f d hbdd hcorr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (ε ^ 2))
  have hKpos : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hK_nat : 1 ≤ K := by
    have : (0 : ℕ) < K := by exact_mod_cast hKpos
    omega
  have hdiag_lt : (1 : ℝ) / K < ε ^ 2 / 2 := by
    rw [div_lt_iff₀ hKpos]
    have h1 := (div_lt_iff₀ (show (0 : ℝ) < ε ^ 2 by positivity)).mp hK
    linarith
  let offDiag : Finset (ℕ × ℕ) := (range K ×ˢ range K).filter fun p => p.1 ≠ p.2
  have hoff_tendsto :
      Tendsto (fun N : ℕ =>
        (∑ p ∈ offDiag,
          (∑ i : Fin (N + 1),
            f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
            ((N + 1 : ℕ) : ℝ)) / ((K : ℝ) ^ 2))
        atTop (𝓝 0) := by
    have hsum : Tendsto (fun N : ℕ =>
        ∑ p ∈ offDiag,
          (∑ i : Fin (N + 1),
            f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
            ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 (∑ _p ∈ offDiag, (0 : ℝ))) :=
      tendsto_finset_sum offDiag fun p hp => hcorr p.1 p.2 (Finset.mem_filter.mp hp).2
    simpa using hsum.div_const ((K : ℝ) ^ 2)
  rw [Metric.tendsto_atTop] at hoff_tendsto
  obtain ⟨N₀, hN₀⟩ := hoff_tendsto (ε ^ 2 / 2) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  let S : ℝ := (∑ i : Fin (N + 1), f N i) / ((N + 1 : ℕ) : ℝ)
  have hshift : ∀ a : ℕ,
      ∑ i : Fin (N + 1), f N (i + Fin.ofNat (N + 1) (a * d)) = ∑ i : Fin (N + 1), f N i := by
    intro a
    exact Fintype.sum_equiv (Equiv.addRight (Fin.ofNat (N + 1) (a * d))) _ _ (fun _ => rfl)
  have hK_sum : (K : ℝ) * (∑ i : Fin (N + 1), f N i) =
      ∑ i : Fin (N + 1), ∑ a ∈ range K, f N (i + Fin.ofNat (N + 1) (a * d)) := by
    rw [Finset.sum_comm]
    calc
      (K : ℝ) * (∑ i : Fin (N + 1), f N i)
          = ∑ _a ∈ range K, ∑ i : Fin (N + 1), f N i := by simp
      _ = ∑ a ∈ range K, ∑ i : Fin (N + 1), f N (i + Fin.ofNat (N + 1) (a * d)) :=
          Finset.sum_congr rfl fun a _ => (hshift a).symm
  have hcs : ((K : ℝ) * (∑ i : Fin (N + 1), f N i)) ^ 2 ≤
      ((N + 1 : ℕ) : ℝ) *
        ∑ i : Fin (N + 1), (∑ a ∈ range K, f N (i + Fin.ofNat (N + 1) (a * d))) ^ 2 := by
    rw [hK_sum]
    simpa [Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1))))
        (f := fun i : Fin (N + 1) => ∑ a ∈ range K, f N (i + Fin.ofNat (N + 1) (a * d))))
  have hexpand :
      ∑ i : Fin (N + 1), (∑ a ∈ range K, f N (i + Fin.ofNat (N + 1) (a * d))) ^ 2 =
        ∑ p ∈ range K ×ˢ range K,
          ∑ i : Fin (N + 1),
            f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d)) := by
    calc
      ∑ i : Fin (N + 1), (∑ a ∈ range K, f N (i + Fin.ofNat (N + 1) (a * d))) ^ 2
          = ∑ i : Fin (N + 1), ∑ a ∈ range K, ∑ b ∈ range K,
              f N (i + Fin.ofNat (N + 1) (a * d)) * f N (i + Fin.ofNat (N + 1) (b * d)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul_sum]
      _ = ∑ a ∈ range K, ∑ b ∈ range K, ∑ i : Fin (N + 1),
              f N (i + Fin.ofNat (N + 1) (a * d)) * f N (i + Fin.ofNat (N + 1) (b * d)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ p ∈ range K ×ˢ range K, ∑ i : Fin (N + 1),
              f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d)) := by
            rw [Finset.sum_product]
  have hS_sq : S ^ 2 ≤
      (∑ p ∈ range K ×ˢ range K,
        (∑ i : Fin (N + 1),
          f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
          ((N + 1 : ℕ) : ℝ)) / ((K : ℝ) ^ 2) := by
    rw [← Finset.sum_div, div_div]
    rw [le_div_iff₀ (by positivity)]
    have h1 : S ^ 2 * (((N + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2) =
        ((K : ℝ) * (∑ i : Fin (N + 1), f N i)) ^ 2 / ((N + 1 : ℕ) : ℝ) := by
      dsimp [S]
      field_simp
    rw [h1, div_le_iff₀ hNpos, ← hexpand]
    linarith [hcs]
  have hsplit :
      ∑ p ∈ range K ×ˢ range K,
        (∑ i : Fin (N + 1),
          f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
          ((N + 1 : ℕ) : ℝ) =
      (∑ p ∈ (range K ×ˢ range K).filter (fun p => p.1 = p.2),
        (∑ i : Fin (N + 1),
          f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
          ((N + 1 : ℕ) : ℝ)) +
      (∑ p ∈ offDiag,
        (∑ i : Fin (N + 1),
          f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
          ((N + 1 : ℕ) : ℝ)) := by
    have := (Finset.sum_filter_add_sum_filter_not (range K ×ˢ range K) (fun p => p.1 = p.2)
      (fun p => (∑ i : Fin (N + 1),
        f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
        ((N + 1 : ℕ) : ℝ))).symm
    simpa [offDiag] using this
  have hdiag_le :
      (∑ p ∈ (range K ×ˢ range K).filter (fun p => p.1 = p.2),
        (∑ i : Fin (N + 1),
          f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
          ((N + 1 : ℕ) : ℝ)) / ((K : ℝ) ^ 2) ≤ (1 : ℝ) / K := by
    have hcard_diag : ((range K ×ˢ range K).filter (fun p => p.1 = p.2)).card = K := by
      have himg : (range K).image (fun a => (a, a)) = (range K ×ˢ range K).filter (fun p => p.1 = p.2) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
        constructor
        · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    have hterm_le : ∀ p ∈ (range K ×ˢ range K).filter (fun p => p.1 = p.2),
        (∑ i : Fin (N + 1),
          f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
          ((N + 1 : ℕ) : ℝ) ≤ 1 := by
      intro p hp
      rw [div_le_one hNpos]
      have hpeq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      rw [hpeq]
      calc
        ∑ i : Fin (N + 1), f N (i + Fin.ofNat (N + 1) (p.2 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))
            ≤ ∑ _i : Fin (N + 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := hbdd N (i + Fin.ofNat (N + 1) (p.2 * d))
              nlinarith [sq_abs (f N (i + Fin.ofNat (N + 1) (p.2 * d))), abs_nonneg (f N (i + Fin.ofNat (N + 1) (p.2 * d)))]
        _ = ((N + 1 : ℕ) : ℝ) := by simp
    have hsum_le :
        ∑ p ∈ (range K ×ˢ range K).filter (fun p => p.1 = p.2),
          (∑ i : Fin (N + 1),
            f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
            ((N + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      calc
        _ ≤ ∑ _p ∈ (range K ×ˢ range K).filter (fun p => p.1 = p.2), (1 : ℝ) :=
            Finset.sum_le_sum hterm_le
        _ = (K : ℝ) := by simp [hcard_diag]
    rw [div_le_div_iff₀ (by positivity) hKpos]
    nlinarith
  have hoff_lt :
      (∑ p ∈ offDiag,
        (∑ i : Fin (N + 1),
          f N (i + Fin.ofNat (N + 1) (p.1 * d)) * f N (i + Fin.ofNat (N + 1) (p.2 * d))) /
          ((N + 1 : ℕ) : ℝ)) / ((K : ℝ) ^ 2) < ε ^ 2 / 2 := by
    have h := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hS_sq_lt : S ^ 2 < ε ^ 2 := by
    rw [hsplit, add_div] at hS_sq
    linarith
  have habs_sq : |S| ^ 2 < ε ^ 2 := by simpa [sq_abs] using hS_sq_lt
  nlinarith [abs_nonneg S]
