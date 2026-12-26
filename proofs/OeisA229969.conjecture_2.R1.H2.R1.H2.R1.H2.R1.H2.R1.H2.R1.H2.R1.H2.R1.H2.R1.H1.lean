import OMAReductions.R_OeisA229969_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `OeisA229969.conjecture_2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
by verified `(x, y)` witnesses for all `n ∈ (3900, 4050]`.
-/

namespace A229969C2Proof

private def noDivRange (n lo : ℕ) : ℕ → Bool
  | 0 => decide (n = 2 * lo + 3 ∨ n % (2 * lo + 3) ≠ 0)
  | d + 1 => noDivRange n lo d && noDivRange n (lo + 2 ^ d) d

private theorem noDivRange_sound (n : ℕ) :
    ∀ d lo, noDivRange n lo d = true → ∀ j, lo ≤ j → j < lo + 2 ^ d →
      n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0
  | 0, lo, h, j, hlo, hhi => by
      have : j = lo := by omega
      subst this
      exact of_decide_eq_true h
  | d + 1, lo, h, j, hlo, hhi => by
      simp only [noDivRange, Bool.and_eq_true] at h
      by_cases hmid : j < lo + 2 ^ d
      · exact noDivRange_sound n d lo h.1 j hlo hmid
      · exact noDivRange_sound n d (lo + 2 ^ d) h.2 j (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem prime_of_noDivRange (n d : ℕ)
    (hgt : 2 < n) (hodd : n % 2 ≠ 0)
    (hlt : n < (2 * 2 ^ d + 3) ^ 2)
    (hnd : noDivRange n 0 d = true) : n.Prime := by
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt_n : n.minFac < n := by nlinarith
  have hmf_lt : n.minFac < 2 * 2 ^ d + 3 := by
    by_contra hge
    have hge' : 2 * 2 ^ d + 3 ≤ n.minFac := by omega
    have hsq : (2 * 2 ^ d + 3) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge' 2
    omega
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 0 + 2 ^ d := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivRange_sound n d 0 hnd j (Nat.zero_le j) hj_lt
  rw [hj_eq] at hndj
  rcases hndj with hne | hmod
  · omega
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hmf_dvd)

private def isOddPrimeFast (n : ℕ) : Bool :=
  if n ≤ 2 || n % 2 == 0 then false
  else if n < 16641 then noDivRange n 0 6
  else if n < 66049 then noDivRange n 0 7
  else if n < 263169 then noDivRange n 0 8
  else if n < 1050625 then noDivRange n 0 9
  else if n < 4198401 then noDivRange n 0 10
  else if n < 16785409 then noDivRange n 0 11
  else false

private theorem isOddPrimeFast_prime (n : ℕ) (h : isOddPrimeFast n = true) : n.Prime := by
  unfold isOddPrimeFast at h
  split at h
  · simp at h
  next hbase =>
    have hgt : 2 < n := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbase
      omega
    have hodd : n % 2 ≠ 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hbase
      exact hbase.2
    split at h
    · exact prime_of_noDivRange n 6 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 7 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 8 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 9 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 10 hgt hodd (by omega) h
    split at h
    · exact prime_of_noDivRange n 11 hgt hodd (by omega) h
    · simp at h

private def validX (x : ℕ) : Bool :=
  x == 3 || x == 4 || x == 6 || x == 10 || x == 15

private theorem validX_mem (x : ℕ) (h : validX x = true) :
    x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) := by
  simp only [validX, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) <;> decide

private def checkOne (base : ℕ) (w : Array (ℕ × ℕ)) (i : ℕ) : Bool :=
  if 50 ≤ i then true
  else
    let n := base + i
    let p := w.getD i (0, 0)
    let x := p.1
    let y := p.2
    let z := n - x - y
    decide (0 < y ∧ 0 < z ∧ x + y + z = n) &&
    validX x &&
    isOddPrimeFast (2 * y - 1) &&
    isOddPrimeFast (2 * z - 1) &&
    isOddPrimeFast (2 * x * y - 1) &&
    isOddPrimeFast (2 * x * z - 1) &&
    isOddPrimeFast (2 * y * z - 1)

private def checkChunk (base : ℕ) (w : Array (ℕ × ℕ)) (lo : ℕ) : ℕ → Bool
  | 0 => checkOne base w lo
  | d + 1 => checkChunk base w lo d && checkChunk base w (lo + 2 ^ d) d

private theorem checkChunk_sound (base : ℕ) (w : Array (ℕ × ℕ)) :
    ∀ d lo, checkChunk base w lo d = true → ∀ i, lo ≤ i → i < lo + 2 ^ d → checkOne base w i = true
  | 0, lo, h, i, hlo, hhi => by
      have : i = lo := by omega
      subst this; exact h
  | d + 1, lo, h, i, hlo, hhi => by
      simp only [checkChunk, Bool.and_eq_true] at h
      by_cases hmid : i < lo + 2 ^ d
      · exact checkChunk_sound base w d lo h.1 i hlo hmid
      · exact checkChunk_sound base w d (lo + 2 ^ d) h.2 i (by omega) (by rw [Nat.pow_succ] at hhi; omega)

private theorem solveChunk (base : ℕ) (w : Array (ℕ × ℕ))
    (hchk : checkChunk base w 0 6 = true)
    (n : ℕ) (hlo : base ≤ n) (hhi : n < base + 50) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime := by
  set i := n - base
  have hi : i < 50 := by omega
  have hnotge : ¬ 50 ≤ i := by omega
  have hn : base + i = n := by omega
  have hc := checkChunk_sound base w 6 0 hchk i (Nat.zero_le i) (by omega)
  simp only [checkOne, hnotge, ↓reduceIte, hn, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨hy, hz, hsum⟩, hx⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩
  exact ⟨(w.getD i (0, 0)).1, (w.getD i (0, 0)).2, n - (w.getD i (0, 0)).1 - (w.getD i (0, 0)).2,
    hy, hz, hsum, validX_mem _ hx,
    isOddPrimeFast_prime _ hp1, isOddPrimeFast_prime _ hp2,
    isOddPrimeFast_prime _ hp3, isOddPrimeFast_prime _ hp4, isOddPrimeFast_prime _ hp5⟩

private def w0 : Array (ℕ × ℕ) := #[(3, 3), (3, 4), (3, 120), (4, 465), (3, 715), (3, 129), (3, 262), (3, 10), (4, 10), (3, 12), (3, 1654), (3, 114), (3, 15), (4, 565), (3, 432), (3, 1174), (3, 64), (3, 120), (4, 786), (3, 850), (3, 1209), (3, 157), (4, 4), (4, 331), (3, 742), (3, 184), (3, 129), (3, 45), (4, 45), (3, 135), (4, 261), (3, 562), (3, 3), (4, 1956), (3, 82), (3, 474), (3, 835), (3, 1540), (4, 55), (3, 3), (3, 199), (3, 975), (3, 45), (4, 45), (3, 3), (3, 4), (3, 100), (4, 640), (4, 180), (3, 262)]
private def w1 : Array (ℕ × ℕ) := #[(3, 9), (3, 10), (3, 100), (4, 91), (3, 1347), (3, 19), (3, 15), (3, 1750), (4, 4), (3, 477), (3, 114), (3, 304), (4, 775), (4, 21), (3, 82), (3, 399), (3, 84), (4, 289), (6, 399), (3, 40), (3, 199), (3, 30), (3, 3), (4, 55), (3, 3), (3, 4), (3, 40), (4, 115), (4, 399), (3, 175), (4, 136), (3, 10), (4, 4), (4, 1615), (3, 220), (3, 49), (3, 15), (3, 330), (4, 324), (6, 9), (3, 1209), (3, 220), (3, 945), (4, 945), (3, 205), (3, 399), (3, 99), (3, 520), (4, 154), (3, 30)]
private def w2 : Array (ℕ × ℕ) := #[(3, 64), (3, 597), (3, 3), (4, 91), (3, 75), (3, 1464), (3, 520), (3, 210), (4, 30), (3, 10), (3, 3), (3, 42), (3, 355), (4, 871), (3, 210), (3, 1309), (3, 9), (3, 120), (4, 76), (3, 1695), (3, 49), (3, 52), (4, 880), (4, 1911), (4, 630), (3, 1449), (3, 19), (3, 1750), (4, 166), (3, 742), (3, 289), (6, 6), (3, 135), (4, 91), (3, 747), (3, 3), (3, 184), (3, 1830), (4, 231), (3, 847), (3, 444), (3, 42), (3, 10), (4, 244), (3, 147), (3, 304), (3, 252), (3, 15), (4, 4), (3, 42)]

private theorem chk0 : checkChunk 3901 w0 0 6 = true := by decide +kernel
private theorem chk1 : checkChunk 3951 w1 0 6 = true := by decide +kernel
private theorem chk2 : checkChunk 4001 w2 0 6 = true := by decide +kernel

end A229969C2Proof

theorem OMA.solution :
    OMA.R_OeisA229969_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  by_cases h0 : n < 3951
  · exact A229969C2Proof.solveChunk 3901 A229969C2Proof.w0 A229969C2Proof.chk0 n (by omega) h0
  by_cases h1 : n < 4001
  · exact A229969C2Proof.solveChunk 3951 A229969C2Proof.w1 A229969C2Proof.chk1 n (by omega) h1
  exact A229969C2Proof.solveChunk 4001 A229969C2Proof.w2 A229969C2Proof.chk2 n (by omega) (by omega)
