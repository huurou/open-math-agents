import OMAReductions.R_oeis_a400414_R1_H2_R1

open OMA.S_oeis_a400414

private lemma sInf_prime_gt_eq {b q : ℕ} (hq : q.Prime) (hbq : b < q)
    (hnone : ∀ m : ℕ, b < m → m < q → ¬ m.Prime) :
    sInf {r : ℕ | r.Prime ∧ b < r} = q := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨hq, hbq⟩
  · have hne : ({r : ℕ | r.Prime ∧ b < r}).Nonempty := ⟨q, hq, hbq⟩
    apply le_csInf hne
    rintro r ⟨hrp, hbr⟩
    by_contra hlt
    exact hnone r hbr (Nat.lt_of_not_le hlt) hrp

private lemma count_prime_eq (n : ℕ) :
    Nat.count Nat.Prime n = ((Finset.range n).filter Nat.Prime).card := by
  rw [Nat.count_eq_card_filter_range]

private lemma advance_two : advance 2 = 5 := by
  unfold advance
  have hc : Nat.count Nat.Prime 2 = 0 := by rw [count_prime_eq]; decide
  have hodd : Odd (0 + 1 : ℕ) := ⟨0, rfl⟩
  simp only [hc, if_pos hodd]
  exact sInf_prime_gt_eq (by decide) (by decide) (by intro m hm1 hm2; omega)

private lemma advance_three : advance 3 = 2 := by
  unfold advance
  have hc : Nat.count Nat.Prime 3 = 1 := by rw [count_prime_eq]; decide
  have hnodd : ¬ Odd (1 + 1 : ℕ) := by decide
  simp only [hc, if_neg hnodd]
  exact sInf_prime_gt_eq (by decide) (by decide) (by intro m hm1 hm2; omega)

private lemma advance_five : advance 5 = 11 := by
  unfold advance
  have hc : Nat.count Nat.Prime 5 = 2 := by rw [count_prime_eq]; decide
  have hodd : Odd (2 + 1 : ℕ) := ⟨1, rfl⟩
  simp only [hc, if_pos hodd]
  exact sInf_prime_gt_eq (by decide) (by decide) (by intro m hm1 hm2; omega)

private lemma advance_seven : advance 7 = 5 := by
  unfold advance
  have hc : Nat.count Nat.Prime 7 = 3 := by rw [count_prime_eq]; decide
  have hnodd : ¬ Odd (3 + 1 : ℕ) := by decide
  simp only [hc, if_neg hnodd]
  refine sInf_prime_gt_eq (by decide) (by decide) (fun m hm1 hm2 => ?_)
  have hm4 : m = 4 := by omega
  subst hm4
  decide

private lemma advance_thirteen : advance 13 = 7 := by
  unfold advance
  have hc : Nat.count Nat.Prime 13 = 5 := by rw [count_prime_eq]; decide
  have hnodd : ¬ Odd (5 + 1 : ℕ) := by decide
  simp only [hc, if_neg hnodd]
  exact sInf_prime_gt_eq (by decide) (by decide) (by intro m hm1 hm2; omega)

theorem OMA.solution : OMA.R_oeis_a400414_R1_H2_R1.H1 := by
  intro p hp hle
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact ⟨2, by simp [Function.iterate_succ_apply', advance_two, advance_five]⟩
  · exact ⟨3, by simp [Function.iterate_succ_apply', advance_three, advance_two, advance_five]⟩
  · exfalso; revert hp; decide
  · exact ⟨1, by simp [advance_five]⟩
  · exfalso; revert hp; decide
  · exact ⟨2, by simp [Function.iterate_succ_apply', advance_seven, advance_five]⟩
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exfalso; revert hp; decide
  · exact ⟨0, rfl⟩
  · exfalso; revert hp; decide
  · exact ⟨3, by simp [Function.iterate_succ_apply', advance_thirteen, advance_seven, advance_five]⟩
