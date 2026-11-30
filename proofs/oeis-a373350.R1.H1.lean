import OMAReductions.R_oeis_a373350_R1

-- Step oeis-a373350.R1.H1: hypothesis H1 of reduction oeis-a373350.R1
-- Credit: @huurou

namespace A373350Proof

open OMA.S_oeis_a373350

private theorem exists_admissible {n : ℕ} (f : Fin n → ℕ) (c d : ℕ) :
    ∃ k : ℕ, 0 < k ∧ (∀ i, k ≠ f i) ∧ k.primeFactors.card ≠ c ∧ k.primeFactors.card ≠ d := by
  obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes ((Finset.univ.sup f) + 4)
  have large (i : Fin n) : f i < q := by
    have h := Finset.le_sup (f := f) (Finset.mem_univ i)
    omega
  have q_ne_two : q ≠ 2 := by omega
  have q_ne_three : q ≠ 3 := by omega
  have count_q : q.primeFactors.card = 1 := by simp [prime.primeFactors]
  have count_two_q : (2 * q).primeFactors.card = 2 := by
    rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) prime.ne_zero,
      Nat.prime_two.primeFactors, prime.primeFactors]
    rw [show ({2} : Finset ℕ) ∪ {q} = {2, q} by ext i; simp]
    simp [Finset.card_insert_of_notMem, Ne.symm q_ne_two]
  have count_six_q : (6 * q).primeFactors.card = 3 := by
    rw [Nat.primeFactors_mul (by decide : 6 ≠ 0) prime.ne_zero,
      show (6 : ℕ).primeFactors = {2, 3} by decide +kernel, prime.primeFactors]
    rw [show ({2, 3} : Finset ℕ) ∪ {q} = {2, 3, q} by ext i; simp]
    simp [Finset.card_insert_of_notMem, Ne.symm q_ne_two, Ne.symm q_ne_three]
  have witness (k : ℕ) (hk : q ≤ k)
      (hc : k.primeFactors.card ≠ c ∧ k.primeFactors.card ≠ d) :
      0 < k ∧ (∀ i, k ≠ f i) ∧ k.primeFactors.card ≠ c ∧ k.primeFactors.card ≠ d :=
    ⟨by omega, fun i ↦ (lt_of_lt_of_le (large i) hk).ne.symm, hc⟩
  by_cases h1 : 1 ≠ c ∧ 1 ≠ d
  · exact ⟨q, witness q le_rfl (by rwa [count_q])⟩
  by_cases h2 : 2 ≠ c ∧ 2 ≠ d
  · exact ⟨2 * q, witness (2 * q) (by omega) (by rwa [count_two_q])⟩
  refine ⟨6 * q, witness (6 * q) (by omega) ?_⟩
  rw [count_six_q]
  omega

private theorem injective_of_candidates
    (hc : ∀ n : ℕ, 2 ≤ n →
      ∃ k : ℕ, 0 < k ∧ (∀ i : Fin n, k ≠ a i.val) ∧
        primeCount k ≠ primeCount (a (n - 1)) ∧ primeCount k ≠ primeCount (a (n - 2))) :
    Function.Injective a := by
  have initial (k : ℕ) (hk : k < 2) : a k = k + 1 := by
    rw [a, dif_pos hk]
  have fresh (i j : ℕ) (hij : i < j) : a i ≠ a j := by
    by_cases hj : j < 2
    · rw [initial i (by omega), initial j hj]
      omega
    · have hmin := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ (∀ t : Fin j, k ≠ a t.val) ∧
          primeCount k ≠ primeCount (a (j - 1)) ∧ primeCount k ≠ primeCount (a (j - 2))})
          (hc j (by omega))
      apply Ne.symm
      conv_lhs => rw [a, dif_neg hj]
      exact hmin.2.1 ⟨i, hij⟩
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (fresh i j h he).elim
  · exact h
  · exact (fresh j i h he.symm).elim

private theorem injective : Function.Injective a := by
  apply injective_of_candidates
  intro n _
  exact exists_admissible (fun i : Fin n ↦ a i.val)
    (primeCount (a (n - 1))) (primeCount (a (n - 2)))

end A373350Proof

theorem OMA.solution : OMA.R_oeis_a373350_R1.H1 :=
  A373350Proof.injective

