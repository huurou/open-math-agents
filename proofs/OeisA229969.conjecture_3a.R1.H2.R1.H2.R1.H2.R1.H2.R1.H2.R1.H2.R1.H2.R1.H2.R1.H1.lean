import OMAReductions.R_OeisA229969_conjecture_3a_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `OeisA229969.conjecture_3a.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`
by verified `(x, y)` witnesses for all `n ∈ (3900, 4050]`.
-/

namespace A229969C3aProof

private def noDivRange (n lo : ℕ) : ℕ → Bool
  | 0 => decide (n ≤ 2 * lo + 3 ∨ n % (2 * lo + 3) ≠ 0)
  | d + 1 => noDivRange n lo d && noDivRange n (lo + 2 ^ d) d

private theorem noDivRange_sound (n : ℕ) :
    ∀ d lo, noDivRange n lo d = true → ∀ j, lo ≤ j → j < lo + 2 ^ d →
      n ≤ 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0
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
  have hmf_lt : n.minFac < 2 * 2 ^ d + 3 := by
    by_contra hge
    have hge' : 2 * 2 ^ d + 3 ≤ n.minFac := Nat.le_of_not_lt hge
    have hsq : (2 * 2 ^ d + 3) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge' 2
    omega
  have hmf_odd : n.minFac % 2 = 1 := by
    by_contra hev
    have h2 : 2 ∣ n.minFac := by omega
    have h2n : 2 ∣ n := dvd_trans h2 hmf_dvd
    omega
  have hmf_ge3 : 3 ≤ n.minFac := by omega
  have hmf_lt_n : n.minFac < n := by
    have hmul : 3 * n.minFac ≤ n.minFac * n.minFac := Nat.mul_le_mul_right _ hmf_ge3
    rw [sq] at hmf_sq
    omega
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 0 + 2 ^ d := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hndj := noDivRange_sound n d 0 hnd j (Nat.zero_le j) hj_lt
  rw [hj_eq] at hndj
  rcases hndj with hle | hmod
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
  x == 2 || x == 3 || x == 4

private theorem validX_props (x : ℕ) (h : validX x = true) :
    0 < x ∧ x ∈ ({2, 3, 4} : Finset ℕ) ∧ (2 * x - 1).Prime := by
  simp only [validX, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl)
  · exact ⟨by norm_num, by decide, by norm_num⟩
  · exact ⟨by norm_num, by decide, by norm_num⟩
  · exact ⟨by norm_num, by decide, by norm_num⟩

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
    isOddPrimeFast (2 * x * y * z - 1)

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
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧
      (2 * z - 1).Prime ∧ (2 * x * y * z - 1).Prime := by
  set i := n - base
  have hi : i < 50 := by omega
  have hnotge : ¬ 50 ≤ i := by omega
  have hn : base + i = n := by omega
  have hc := checkChunk_sound base w 6 0 hchk i (Nat.zero_le i) (by omega)
  simp only [checkOne, hnotge, ↓reduceIte, hn, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨hy, hz, hsum⟩, hx⟩, hp1⟩, hp2⟩, hp3⟩
  rcases validX_props _ hx with ⟨hxpos, hxmem, hxp⟩
  exact ⟨(w.getD i (0, 0)).1, (w.getD i (0, 0)).2, n - (w.getD i (0, 0)).1 - (w.getD i (0, 0)).2,
    hxpos, hy, hz, hsum, hxmem, hxp,
    isOddPrimeFast_prime _ hp1, isOddPrimeFast_prime _ hp2, isOddPrimeFast_prime _ hp3⟩

private def w0 : Array (ℕ × ℕ) := #[(3, 27), (2, 75), (2, 4), (3, 21), (2, 66), (2, 45), (3, 7), (2, 42), (2, 12), (3, 57), (2, 84), (2, 115), (2, 2), (2, 372), (2, 36), (3, 16), (2, 135), (2, 4), (2, 2), (2, 6), (2, 4), (3, 10), (2, 9), (2, 7), (3, 7), (2, 3), (2, 30), (3, 54), (2, 156), (2, 19), (3, 76), (2, 3), (2, 51), (3, 19), (2, 141), (2, 70), (3, 19), (2, 9), (2, 3), (3, 75), (2, 75), (2, 330), (2, 2), (2, 30), (2, 3), (3, 3), (2, 3), (2, 6), (3, 7), (2, 9)]
private def w1 : Array (ℕ × ℕ) := #[(2, 10), (3, 10), (2, 54), (2, 10), (2, 2), (2, 15), (2, 15), (3, 4), (2, 6), (2, 19), (3, 7), (2, 210), (2, 7), (3, 21), (2, 21), (2, 24), (3, 30), (2, 45), (2, 7), (3, 7), (2, 9), (2, 30), (2, 2), (2, 21), (2, 129), (3, 6), (2, 195), (2, 9), (2, 2), (2, 3), (2, 3), (3, 19), (2, 30), (2, 15), (3, 7), (2, 30), (2, 220), (3, 10), (2, 141), (2, 19), (3, 91), (2, 15), (2, 31), (3, 15), (2, 54), (2, 30), (3, 12), (2, 42), (2, 15), (3, 37)]
private def w2 : Array (ℕ × ℕ) := #[(2, 30), (2, 3), (3, 79), (2, 42), (2, 21), (3, 21), (2, 90), (2, 24), (3, 30), (2, 246), (2, 34), (3, 12), (2, 36), (2, 7), (3, 3), (2, 54), (2, 190), (3, 6), (2, 12), (2, 9), (3, 21), (2, 45), (2, 12), (2, 2), (2, 3), (2, 4), (3, 4), (2, 6), (2, 7), (3, 22), (2, 9), (2, 90), (3, 55), (2, 27), (2, 91), (3, 27), (2, 75), (2, 121), (3, 9), (2, 69), (2, 99), (3, 9), (2, 129), (2, 7), (2, 2), (2, 3), (2, 505), (3, 136), (2, 2), (2, 3)]

private theorem chk0 : checkChunk 3901 w0 0 6 = true := by decide +kernel
private theorem chk1 : checkChunk 3951 w1 0 6 = true := by decide +kernel
private theorem chk2 : checkChunk 4001 w2 0 6 = true := by decide +kernel

end A229969C3aProof

theorem OMA.solution :
    OMA.R_OeisA229969_conjecture_3a_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  by_cases h0 : n < 3951
  · exact A229969C3aProof.solveChunk 3901 A229969C3aProof.w0 A229969C3aProof.chk0 n (by omega) h0
  by_cases h1 : n < 4001
  · exact A229969C3aProof.solveChunk 3951 A229969C3aProof.w1 A229969C3aProof.chk1 n (by omega) h1
  exact A229969C3aProof.solveChunk 4001 A229969C3aProof.w2 A229969C3aProof.chk2 n (by omega) (by omega)
