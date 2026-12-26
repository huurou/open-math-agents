import OMAReductions.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `oeis-a083396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
by verified 2-digit prime brilliant-number pairs for all `k ∈ (1200, 1350]`.
-/

namespace A083396Proof

open OMA.S_oeis_a083396

private def noDivOdd10 (n : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => decide (n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0) && noDivOdd10 n j

private theorem noDivOdd10_sound (n : ℕ) :
    ∀ k, noDivOdd10 n k = true → ∀ j, j < k → n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0
  | 0, _, _, hj => by omega
  | k + 1, h, j, hj => by
      simp only [noDivOdd10, Bool.and_eq_true, decide_eq_true_eq] at h
      by_cases hjk : j = k
      · subst hjk; exact h.1
      · exact noDivOdd10_sound n k h.2 j (by omega)

private def isTwoDigitPrime (n : ℕ) : Bool :=
  decide (10 ≤ n) && decide (n < 100) && decide (n % 2 ≠ 0) && noDivOdd10 n 4

private theorem isTwoDigitPrime_prime (n : ℕ) (h : isTwoDigitPrime n = true) :
    n.Prime ∧ 10 ≤ n ∧ n < 100 := by
  simp only [isTwoDigitPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlo, hhi⟩, hodd⟩, hnd⟩
  refine ⟨?_, hlo, hhi⟩
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt_n : n.minFac < n := by nlinarith
  have hmf_lt : n.minFac < 11 := by nlinarith
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 4 := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivOdd10_sound n 4 hnd j hj_lt
  rw [hj_eq] at hndj
  rcases hndj with hne | hmod
  · omega
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private theorem digits_len_two (n : ℕ) (hlo : 10 ≤ n) (hhi : n < 100) :
    (Nat.digits 10 n).length = 2 := by
  rw [Nat.digits_def' (by omega) (by omega)]
  rw [Nat.digits_def' (by omega) (by omega)]
  have h0 : n / 10 / 10 = 0 := by omega
  rw [h0]
  simp

private def checkOne (base : ℕ) (w : Array (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) : Bool :=
  if 50 ≤ i then true
  else
    let k := base + i
    let t := w.getD i (0, 0, 0, 0)
    isTwoDigitPrime t.1 && isTwoDigitPrime t.2.1 &&
    isTwoDigitPrime t.2.2.1 && isTwoDigitPrime t.2.2.2 &&
    decide (t.1 * t.2.1 + 2 * k = t.2.2.1 * t.2.2.2)

private def checkChunk (base : ℕ) (w : Array (ℕ × ℕ × ℕ × ℕ)) (lo : ℕ) : ℕ → Bool
  | 0 => checkOne base w lo
  | d + 1 => checkChunk base w lo d && checkChunk base w (lo + 2 ^ d) d

private theorem checkChunk_sound (base : ℕ) (w : Array (ℕ × ℕ × ℕ × ℕ)) :
    ∀ d lo, checkChunk base w lo d = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → checkOne base w i = true
  | 0, lo, h, i, hlo, hhi => by
      have : i = lo := by omega
      subst this; exact h
  | d + 1, lo, h, i, hlo, hhi => by
      simp only [checkChunk, Bool.and_eq_true] at h
      by_cases hmid : i < lo + 2 ^ d
      · exact checkChunk_sound base w d lo h.1 i hlo hmid
      · exact checkChunk_sound base w d (lo + 2 ^ d) h.2 i (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem solveChunk (base : ℕ) (w : Array (ℕ × ℕ × ℕ × ℕ))
    (hchk : checkChunk base w 0 6 = true)
    (k : ℕ) (hlo : base ≤ k) (hhi : k < base + 50) :
    ∃ n : ℕ, IsBrilliant n ∧ IsBrilliant (n + 2 * k) := by
  set i := k - base
  have hnot50 : ¬ 50 ≤ i := by omega
  have hk : base + i = k := by omega
  have hc := checkChunk_sound base w 6 0 hchk i (Nat.zero_le i) (by omega)
  simp only [checkOne, hnot50, ↓reduceIte, hk, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨hp1, hq1⟩, hp2⟩, hq2⟩, heq⟩
  obtain ⟨hp1', hp1lo, hp1hi⟩ := isTwoDigitPrime_prime _ hp1
  obtain ⟨hq1', hq1lo, hq1hi⟩ := isTwoDigitPrime_prime _ hq1
  obtain ⟨hp2', hp2lo, hp2hi⟩ := isTwoDigitPrime_prime _ hp2
  obtain ⟨hq2', hq2lo, hq2hi⟩ := isTwoDigitPrime_prime _ hq2
  refine ⟨(w.getD i (0, 0, 0, 0)).1 * (w.getD i (0, 0, 0, 0)).2.1, ?_, ?_⟩
  · exact ⟨_, _, hp1', hq1', rfl, by rw [digits_len_two _ hp1lo hp1hi, digits_len_two _ hq1lo hq1hi]⟩
  · exact ⟨_, _, hp2', hq2', heq, by rw [digits_len_two _ hp2lo hp2hi, digits_len_two _ hq2lo hq2hi]⟩

private def w0 : Array (ℕ × ℕ × ℕ × ℕ) := #[(37, 11, 53, 53), (59, 11, 71, 43), (31, 11, 67, 41), (43, 11, 67, 43), (53, 11, 73, 41), (67, 11, 67, 47), (19, 11, 61, 43), (11, 11, 59, 43), (19, 11, 71, 37), (79, 17, 71, 53), (59, 11, 83, 37), (53, 11, 97, 31), (31, 23, 73, 43), (29, 11, 67, 41), (13, 11, 83, 31), (31, 11, 59, 47), (43, 13, 73, 41), (17, 11, 61, 43), (13, 11, 89, 29), (17, 11, 71, 37), (37, 13, 79, 37), (61, 17, 59, 59), (61, 13, 79, 41), (23, 11, 73, 37), (43, 11, 79, 37), (11, 11, 83, 31), (29, 11, 59, 47), (61, 11, 59, 53), (71, 11, 79, 41), (11, 11, 89, 29), (61, 47, 73, 73), (31, 13, 61, 47), (59, 13, 61, 53), (31, 11, 53, 53), (53, 11, 71, 43), (31, 11, 97, 29), (37, 11, 67, 43), (47, 11, 73, 41), (59, 11, 59, 53), (13, 11, 61, 43), (73, 13, 73, 47), (13, 11, 71, 37), (19, 17, 53, 53), (53, 11, 83, 37), (29, 11, 53, 53), (19, 11, 73, 37), (23, 11, 67, 41), (67, 11, 61, 53), (37, 17, 59, 53), (59, 11, 67, 47)]
private def w1 : Array (ℕ × ℕ × ℕ × ℕ) := #[(11, 11, 61, 43), (37, 11, 71, 41), (11, 11, 71, 37), (31, 13, 71, 41), (23, 13, 53, 53), (71, 11, 89, 37), (17, 11, 73, 37), (37, 11, 79, 37), (83, 11, 73, 47), (23, 11, 59, 47), (97, 11, 97, 37), (79, 13, 67, 53), (31, 11, 61, 47), (79, 11, 79, 43), (53, 17, 73, 47), (97, 11, 61, 59), (43, 11, 97, 31), (47, 11, 71, 43), (19, 11, 67, 41), (31, 11, 67, 43), (41, 11, 73, 41), (53, 11, 59, 53), (29, 13, 79, 37), (29, 11, 61, 47), (19, 11, 89, 31), (17, 13, 59, 47), (47, 11, 83, 37), (23, 11, 53, 53), (13, 11, 73, 37), (17, 11, 67, 41), (29, 11, 67, 43), (19, 11, 59, 47), (53, 11, 67, 47), (61, 11, 79, 41), (31, 11, 71, 41), (17, 11, 89, 31), (67, 17, 79, 47), (29, 19, 59, 53), (13, 13, 67, 41), (11, 11, 73, 37), (31, 11, 79, 37), (59, 11, 61, 53), (17, 11, 59, 47), (17, 13, 53, 53), (59, 11, 79, 41), (29, 11, 71, 41), (73, 11, 79, 43), (41, 17, 89, 37), (43, 11, 83, 37), (19, 11, 53, 53)]
private def w2 : Array (ℕ × ℕ × ℕ × ℕ) := #[(41, 11, 71, 43), (13, 11, 67, 41), (41, 13, 73, 43), (97, 13, 73, 53), (47, 11, 59, 53), (79, 11, 59, 59), (23, 11, 61, 47), (13, 11, 89, 31), (41, 19, 79, 43), (41, 11, 83, 37), (17, 11, 53, 53), (23, 13, 79, 37), (11, 11, 67, 41), (23, 11, 67, 43), (13, 11, 59, 47), (47, 11, 67, 47), (19, 13, 67, 43), (59, 13, 83, 41), (11, 11, 89, 31), (13, 13, 53, 53), (83, 13, 61, 61), (59, 11, 89, 37), (37, 11, 71, 43), (53, 13, 71, 47), (53, 11, 61, 53), (11, 11, 59, 47), (43, 11, 59, 53), (53, 11, 79, 41), (19, 11, 61, 47), (67, 11, 79, 43), (23, 17, 71, 43), (37, 11, 83, 37), (13, 11, 53, 53), (31, 13, 83, 37), (13, 11, 97, 29), (19, 11, 67, 43), (29, 11, 73, 41), (41, 11, 59, 53), (73, 11, 59, 59), (17, 11, 61, 47), (79, 11, 67, 53), (83, 13, 71, 53), (83, 11, 61, 59), (11, 11, 53, 53), (17, 13, 71, 41), (11, 11, 97, 29), (17, 11, 67, 43), (97, 11, 71, 53), (41, 11, 67, 47), (71, 11, 59, 59)]

private theorem chk0 : checkChunk 1201 w0 0 6 = true := by decide +kernel
private theorem chk1 : checkChunk 1251 w1 0 6 = true := by decide +kernel
private theorem chk2 : checkChunk 1301 w2 0 6 = true := by decide +kernel

end A083396Proof

theorem OMA.solution :
    OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi
  by_cases h0 : k < 1251
  · exact A083396Proof.solveChunk 1201 A083396Proof.w0 A083396Proof.chk0 k (by omega) h0
  by_cases h1 : k < 1301
  · exact A083396Proof.solveChunk 1251 A083396Proof.w1 A083396Proof.chk1 k (by omega) h1
  exact A083396Proof.solveChunk 1301 A083396Proof.w2 A083396Proof.chk2 k (by omega) (by omega)
