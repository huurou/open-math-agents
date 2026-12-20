import OMAReductions.R_oeis_a365059_R1

-- Step oeis-a365059.R1.H1: hypothesis H1 of reduction oeis-a365059.R1
-- Credit: @huurou
-- H1 := Set.MapsTo a {n : ℕ | 1 ≤ n} {m : ℕ | 2 ≤ m}

open OMA.S_oeis_a365059

private theorem sopf_lower (m : ℕ) (hm : 2 ≤ m) : 2 ≤ sopf m := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  have hmem : p ∈ m.primeFactors := hp.mem_primeFactors hpd (by omega)
  unfold sopf
  exact hp.two_le.trans (Finset.single_le_sum (fun q _ => Nat.zero_le q) hmem)

private theorem admissible_next (l : List ℕ) (hl : 2 ≤ l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ sopf (l.headD 0) ∣ next l := by
  have hd : 0 < sopf (l.headD 0) := by
    have := sopf_lower _ hl
    omega
  have hlarge : l.sum < sopf (l.headD 0) * (l.sum + 1) :=
    (Nat.lt_succ_self l.sum).trans_le (Nat.le_mul_of_pos_left _ hd)
  unfold next
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ sopf (l.headD 0) ∣ m})
  refine ⟨sopf (l.headD 0) * (l.sum + 1), by omega, ?_, dvd_mul_right _ _⟩
  intro hmem
  exact (not_le_of_gt hlarge) (List.le_sum_of_mem hmem)

private theorem terms_lower (n : ℕ) :
    2 ≤ (terms n).headD 0 ∧ ∀ x ∈ terms n, 2 ≤ x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have hadd := admissible_next (terms n) ih.1
    have hnext := (sopf_lower _ ih.1).trans (Nat.le_of_dvd hadd.1 hadd.2.2)
    rw [terms]
    simp only [List.headD_cons, List.mem_cons]
    refine ⟨hnext, ?_⟩
    intro x hx
    rcases hx with h | h
    · subst x
      exact hnext
    · exact ih.2 x h

private theorem terms_length (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

theorem OMA.solution : OMA.R_oeis_a365059_R1.H1 := by
  intro n hn
  change 2 ≤ a n
  unfold a
  have hindex : n - 1 < (terms n).reverse.length := by
    rw [List.length_reverse, terms_length]
    omega
  rw [List.getD_eq_getElem (terms n).reverse 0 hindex]
  apply (terms_lower n).2
  simpa only [List.mem_reverse] using (List.getElem_mem hindex)
