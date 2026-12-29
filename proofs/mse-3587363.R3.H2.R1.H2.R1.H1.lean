import OMAReductions.R_mse_3587363_R3_H2_R1_H2_R1

-- Step mse-3587363.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-3587363.R3.H2.R1.H2.R1
-- Credit: @huurou
-- Credit: Based on the proof of mse-3587363.R3.H2.R1.H1 by @longvvy (PR #378761)
-- Source: proofs/mse-3587363.R3.H2.R1.H1.lean

/-!
Suppose that 300 < n ≤ 600, 3 < k < n, 2 ≤ b, n! + k = a^b, and every prime
p with p^2 ≤ k and p ∣ k satisfies p^2 ∣ k.

- If k = p is prime:
  - If 2 ∣ b, then n! + p ≡ p (mod q) for any prime q ≤ 300, and one of
    q ∈ {3, 5, 7, 11, 13} certifies that p is a quadratic nonresidue mod q.
  - Otherwise b ≥ 3, so p^3 ∣ n! + p. If 2p ≤ n then p^2 ∣ n!, giving the
    contradiction p^2 ∣ p. If n < 2p (so 150 < p < 600), modular factorial
    checks verify p^3 ∤ n! + p for all n ∈ (max 300 p, min 600 (2p - 1)].

- If k is composite:
  The hypothesis rules out any k divisible by a prime p ≤ 23 with p^2 ≤ k and
  p^2 ∤ k. For every remaining composite k < 600, let p = k.minFac and e = v_p(k)
  (2 ≤ e ≤ 9). Since p^(e+1) ∣ 301! ∣ n!, we have v_p(n! + k) = e, so b ∣ e.
  Hence any prime factor d of b divides e (so d ∈ {2, 3, 5, 7}). For non-d-th
  powers k, a small prime q ≤ 300 eliminates all n > 300 uniformly; for the
  remaining 33 d-th powers k < 600, small lists of primes q > 600 certify that
  n! + k is a d-th nonresidue mod q for every n ∈ (max 300 k, 600].
-/

namespace FactorialOffset600

private def facMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => (n + 1) * facMod m n % m

-- Two radix-6 steps keep all intermediate powers small (e / 36 ≤ 13).
private def powMod (m x e : ℕ) : ℕ → ℕ
  | 0 => x ^ e % m
  | i + 1 => (powMod m x (e / 6) i ^ 6 % m * (x ^ (e % 6) % m)) % m

private def below (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i + 1 => f i && below f i

private def nonRes (q e x : ℕ) : Bool :=
  let r := x % q
  r != 0 && powMod q r e 2 != 1

private def smallPairs : ℕ → List (ℕ × ℕ)
  | 2 => [(3, 1), (5, 2), (7, 3), (11, 5), (13, 6)]
  | 3 => [(7, 2), (13, 4), (19, 6)]
  | 5 => [(11, 2)]
  | _ => []

private def largePairs : ℕ → List (ℕ × ℕ)
  | 2 => [(647, 323), (661, 330), (673, 336), (719, 359), (859, 429),
          (911, 455), (919, 459), (941, 470), (991, 495)]
  | 3 => [(601, 200), (733, 244), (1069, 356), (1237, 412), (1249, 416)]
  | 5 => [(691, 138), (811, 162), (941, 188)]
  | _ => [(1051, 150), (1583, 226)]

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def hasBadPrime (k : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps =>
    (decide (p ^ 2 ≤ k) && k % p == 0 && k % (p ^ 2) != 0) || hasBadPrime k ps

private def isValidComp (k : ℕ) : Bool :=
  decide (3 < k) && decide (¬ k.Prime) && !hasBadPrime k smallPrimes

private def valMinFac (k : ℕ) : ℕ :=
  let p := k.minFac
  ([2, 3, 4, 5, 6, 7, 8, 9].find? fun e => k % (p ^ (e + 1)) != 0).getD 0

private def checkCompBound (k : ℕ) : Bool :=
  if isValidComp k then
    let p := k.minFac
    let e := valMinFac k
    decide (2 ≤ e) && decide (e ≤ 9) &&
      k % (p ^ e) == 0 &&
      k % (p ^ (e + 1)) != 0 &&
      facMod (p ^ (e + 1)) 301 == 0
  else true

private def compBounds : Bool :=
  below checkCompBound 600

private def checkSmall (d k : ℕ) : Bool :=
  (smallPairs d).any fun qe => nonRes qe.1 qe.2 k

private def primeSquares : Bool :=
  below (fun k => decide (k ≤ 3) || decide (¬ k.Prime) || checkSmall 2 k) 600

private def bigPrimes1 : List ℕ :=
  [151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
   223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277]

private def bigPrimes2 : List ℕ :=
  [281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431]

private def bigPrimes3 : List ℕ :=
  [433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
   503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]

private def bigPrimesAll : List ℕ :=
  bigPrimes1 ++ bigPrimes2 ++ bigPrimes3

private def checkPrimeCube (p : ℕ) : Bool :=
  let m := p ^ 3
  below (fun n => decide (n ≤ 300) || decide (n ≤ p) || (facMod m n + p) % m != 0)
    (if 601 ≤ 2 * p then 601 else 2 * p)

private def squares1 : List ℕ := [4, 9, 16, 25, 36, 49, 64, 81]
private def squares2 : List ℕ := [100, 121, 144, 169, 196, 225, 256, 289]
private def squares3 : List ℕ := [324, 361, 400, 441, 484, 529, 576]
private def cubes : List ℕ := [8, 27, 64, 125, 216, 343, 512]
private def fifths : List ℕ := [32, 243]
private def sevenths : List ℕ := [128]

private def largeKs : ℕ → List ℕ
  | 2 => squares1 ++ squares2 ++ squares3
  | 3 => cubes
  | 5 => fifths
  | _ => sevenths

private def compSmallCheck (d : ℕ) : Bool :=
  below (fun k =>
    if isValidComp k && valMinFac k % d == 0 then
      checkSmall d k || (largeKs d).any (· == k)
    else true) 600

private def checkLarge (d : ℕ) (ks : List ℕ) : Bool :=
  ks.all fun k =>
    below (fun n => decide (n ≤ 300) || decide (n ≤ k) ||
      (largePairs d).any fun qe => nonRes qe.1 qe.2 (facMod qe.1 n + k)) 601

private theorem facMod_eq (m n : ℕ) : facMod m n = n.factorial % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [facMod, ih, Nat.factorial_succ]
    exact (Nat.mod_modEq n.factorial m).mul_left (n + 1)

private theorem powMod_eq (m x e i : ℕ) : powMod m x e i = x ^ e % m := by
  induction i generalizing e with
  | zero => rfl
  | succ i ih =>
    rw [powMod, ih, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
    rw [Nat.mul_comm (e / 6) 6, Nat.div_add_mod]

private theorem below_spec {f : ℕ → Bool} {r j : ℕ} (h : below f r = true)
    (hj : j < r) : f j = true := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [below, Bool.and_eq_true] at h
    by_cases he : j = r
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

private theorem nonRes_spec {d q e x y : ℕ} (hd : 0 < d) (hq : q.Prime)
    (hqe : q - 1 = d * e) (h : nonRes q e x = true) (he : x ≡ y ^ d [MOD q]) : False := by
  simp only [nonRes, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨hr, hpow⟩ := h
  have hc : y.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro hdvd
    have hxy : q ∣ x := (he.dvd_iff (dvd_refl q)).mpr (hdvd.pow hd.ne')
    exact hr (Nat.mod_eq_zero_of_dvd hxy)
  have hm := ((Nat.mod_modEq x q).trans he).pow e
  rw [← pow_mul, ← hqe] at hm
  apply hpow
  rw [powMod_eq]
  exact Eq.trans (hm.trans (Nat.ModEq.pow_card_sub_one_eq_one hq hc))
    (Nat.mod_eq_of_lt hq.one_lt)

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by decide

private theorem smallPairs_ok :
    (∀ qe ∈ smallPairs 2, 0 < qe.1 ∧ qe.1 ≤ 300 ∧ qe.1.Prime ∧ qe.1 - 1 = 2 * qe.2) ∧
    (∀ qe ∈ smallPairs 3, 0 < qe.1 ∧ qe.1 ≤ 300 ∧ qe.1.Prime ∧ qe.1 - 1 = 3 * qe.2) ∧
    (∀ qe ∈ smallPairs 5, 0 < qe.1 ∧ qe.1 ≤ 300 ∧ qe.1.Prime ∧ qe.1 - 1 = 5 * qe.2) ∧
    (∀ qe ∈ smallPairs 7, 0 < qe.1 ∧ qe.1 ≤ 300 ∧ qe.1.Prime ∧ qe.1 - 1 = 7 * qe.2) := by
  decide

private theorem smallPairs_spec {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7) :
    ∀ qe ∈ smallPairs d, 0 < qe.1 ∧ qe.1 ≤ 300 ∧ qe.1.Prime ∧ qe.1 - 1 = d * qe.2 := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact smallPairs_ok.1
  · exact smallPairs_ok.2.1
  · exact smallPairs_ok.2.2.1
  · exact smallPairs_ok.2.2.2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem largePairs_ok :
    (∀ qe ∈ largePairs 2, qe.1.Prime ∧ qe.1 - 1 = 2 * qe.2) ∧
    (∀ qe ∈ largePairs 3, qe.1.Prime ∧ qe.1 - 1 = 3 * qe.2) ∧
    (∀ qe ∈ largePairs 5, qe.1.Prime ∧ qe.1 - 1 = 5 * qe.2) ∧
    (∀ qe ∈ largePairs 7, qe.1.Prime ∧ qe.1 - 1 = 7 * qe.2) := by
  decide +kernel

private theorem largePairs_spec {d : ℕ} (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7) :
    ∀ qe ∈ largePairs d, qe.1.Prime ∧ qe.1 - 1 = d * qe.2 := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact largePairs_ok.1
  · exact largePairs_ok.2.1
  · exact largePairs_ok.2.2.1
  · exact largePairs_ok.2.2.2

private theorem hasBadPrime_false {k : ℕ} {ps : List ℕ}
    (hps : ∀ p ∈ ps, p.Prime)
    (hsq : ¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k) :
    hasBadPrime k ps = false := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [hasBadPrime, Bool.or_eq_false_iff]
    refine ⟨?_, ih (fun q hq => hps q (List.mem_cons_of_mem p hq))⟩
    rw [Bool.eq_false_iff]
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨hle, hmod1⟩, hmod2⟩ := h
    exact hsq ⟨p, hps p (by simp), hle,
      Nat.dvd_of_mod_eq_zero hmod1,
      fun hdvd => hmod2 (Nat.mod_eq_zero_of_dvd hdvd)⟩

private theorem checkSmall_spec {n k d y : ℕ}
    (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7) (hn : 300 < n)
    (h : checkSmall d k = true) (he : n.factorial + k = y ^ d) : False := by
  simp only [checkSmall, List.any_eq_true] at h
  obtain ⟨⟨q, e⟩, hmem, hnr⟩ := h
  have ⟨hq0, hq300, hqp, hqe⟩ := smallPairs_spec hd (q, e) hmem
  have hdpos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hdiv : q ∣ n.factorial := Nat.dvd_factorial hq0 (by omega)
  apply nonRes_spec (y := y) hdpos hqp hqe hnr
  rw [← he]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hdiv).symm.add_right k

private theorem checkLarge_spec {d : ℕ} {ks : List ℕ} {n k y : ℕ}
    (hd : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7)
    (hlo : 300 < n) (hhi : n ≤ 600) (hkn : k < n) (hk : k ∈ ks)
    (h : checkLarge d ks = true) (he : n.factorial + k = y ^ d) : False := by
  simp only [checkLarge, List.all_eq_true] at h
  have hi := below_spec (h k hk) (show n < 601 by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hi
  obtain ⟨⟨q, e⟩, hmem, hnr⟩ := hi.resolve_left (fun h => h.elim (by omega) (by omega))
  have ⟨hqp, hqe⟩ := largePairs_spec hd (q, e) hmem
  have hdpos : 0 < d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
  apply nonRes_spec (y := y) hdpos hqp hqe hnr
  rw [← he, facMod_eq]
  exact (Nat.mod_modEq n.factorial q).add_right k

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem primeSquares_checked : primeSquares = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem bigPrimes_complete :
    below (fun p => decide (p ≤ 150) || decide (¬ p.Prime) || bigPrimesAll.any (· == p)) 600 = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem primeCubes1_checked : bigPrimes1.all checkPrimeCube = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem primeCubes2_checked : bigPrimes2.all checkPrimeCube = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem primeCubes3_checked : bigPrimes3.all checkPrimeCube = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem compBounds_checked : compBounds = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem compSmall2_checked : compSmallCheck 2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem compSmall3_checked : compSmallCheck 3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem compSmall5_checked : compSmallCheck 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem compSmall7_checked : compSmallCheck 7 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem large2_1_checked : checkLarge 2 squares1 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem large2_2_checked : checkLarge 2 squares2 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem large2_3_checked : checkLarge 2 squares3 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem large3_checked : checkLarge 3 cubes = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem large5_checked : checkLarge 5 fifths = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem large7_checked : checkLarge 7 sevenths = true := by decide +kernel

private theorem no_power_prime {n p a b : ℕ} (hlo : 300 < n) (hhi : n ≤ 600)
    (hp3 : 3 < p) (hpn : p < n) (hp : p.Prime) (hb : 2 ≤ b)
    (he : n.factorial + p = a ^ b) : False := by
  have hp600 : p < 600 := by omega
  by_cases h2 : 2 ∣ b
  · obtain ⟨u, rfl⟩ := h2
    have hsm := below_spec primeSquares_checked hp600
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hsm
    have hcs : checkSmall 2 p = true :=
      hsm.resolve_left (fun h => h.elim (by omega) (fun h2 => h2 hp))
    apply checkSmall_spec (y := a ^ u) (Or.inl rfl) hlo hcs
    rw [he, mul_comm, pow_mul]
  · have hb3 : 3 ≤ b := by omega
    have ha : p ∣ a := by
      apply hp.dvd_of_dvd_pow (n := b)
      rw [← he]
      exact dvd_add (Nat.dvd_factorial hp.pos hpn.le) (dvd_refl p)
    have hp3dvd : p ^ 3 ∣ n.factorial + p := by
      rw [he]
      exact pow_dvd_pow_of_dvd_of_le ha hb3
    by_cases h2p : 2 * p ≤ n
    · have hp2fac : p ^ 2 ∣ n.factorial := by
        have h1 : p ∣ (2 * p - 1).factorial := Nat.dvd_factorial hp.pos (by omega)
        have h2 : p ∣ 2 * p := dvd_mul_left p 2
        have h3 : p * p ∣ (2 * p) * (2 * p - 1).factorial := mul_dvd_mul h2 h1
        have h4 : (2 * p) * (2 * p - 1).factorial = (2 * p).factorial := by
          obtain ⟨m, hm⟩ : ∃ m, 2 * p = m + 1 := ⟨2 * p - 1, by omega⟩
          rw [hm, Nat.add_sub_cancel, Nat.factorial_succ]
        rw [← sq, h4] at h3
        exact h3.trans (Nat.factorial_dvd_factorial h2p)
      have hp2add : p ^ 2 ∣ n.factorial + p :=
        (pow_dvd_pow p (show 2 ≤ 3 by omega)).trans hp3dvd
      have hp2p : p ^ 2 ∣ p := (Nat.dvd_add_iff_right hp2fac).mpr hp2add
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2p
      nlinarith [hp.two_le]
    · have hp150 : 150 < p := by omega
      have hmem := below_spec bigPrimes_complete hp600
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hmem
      obtain ⟨p', hp'mem, hp'eq⟩ :=
        hmem.resolve_left (fun h => h.elim (by omega) (fun h2 => h2 hp))
      rw [hp'eq] at hp'mem
      have hpc : checkPrimeCube p = true := by
        simp only [bigPrimesAll, List.mem_append] at hp'mem
        rcases hp'mem with (h1 | h2) | h3
        · exact List.all_eq_true.mp primeCubes1_checked p h1
        · exact List.all_eq_true.mp primeCubes2_checked p h2
        · exact List.all_eq_true.mp primeCubes3_checked p h3
      dsimp only [checkPrimeCube] at hpc
      have hne := below_spec hpc (show n < (if 601 ≤ 2 * p then 601 else 2 * p) by split <;> omega)
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, facMod_eq, Nat.mod_add_mod] at hne
      have hmod : (n.factorial + p) % p ^ 3 ≠ 0 :=
        hne.resolve_left (fun h => h.elim (by omega) (by omega))
      exact hmod (Nat.mod_eq_zero_of_dvd hp3dvd)

private theorem no_power_comp {n k a b : ℕ} (hlo : 300 < n) (hhi : n ≤ 600)
    (hk : 3 < k) (hkn : k < n) (hnp : ¬ k.Prime) (hb : 2 ≤ b)
    (he : n.factorial + k = a ^ b)
    (hsq : ¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ≤ k ∧ p ∣ k ∧ ¬ p ^ 2 ∣ k) : False := by
  have hk600 : k < 600 := by omega
  have hvc : isValidComp k = true := by
    simp only [isValidComp, Bool.and_eq_true, decide_eq_true_eq,
      hasBadPrime_false smallPrimes_prime hsq, Bool.not_false, and_true]
    exact ⟨hk, hnp⟩
  have hcb := below_spec compBounds_checked hk600
  simp only [checkCompBound, hvc, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hcb
  obtain ⟨⟨⟨⟨he2, he9⟩, hke⟩, hke1⟩, hfac⟩ := hcb
  set p := k.minFac
  set e := valMinFac k
  have hp : p.Prime := Nat.minFac_prime (by omega)
  rw [facMod_eq] at hfac
  have hfac_dvd : p ^ (e + 1) ∣ n.factorial :=
    (Nat.dvd_of_mod_eq_zero hfac).trans (Nat.factorial_dvd_factorial (by omega))
  have hpe_dvd : p ^ e ∣ n.factorial + k :=
    dvd_add ((pow_dvd_pow p (by omega)).trans hfac_dvd) (Nat.dvd_of_mod_eq_zero hke)
  have hpe1_ndvd : ¬ p ^ (e + 1) ∣ n.factorial + k := by
    rw [← Nat.dvd_add_iff_right hfac_dvd, Nat.dvd_iff_mod_eq_zero]
    exact hke1
  have hne : n.factorial + k ≠ 0 := by omega
  have hle_f : e ≤ (n.factorial + k).factorization p :=
    (hp.pow_dvd_iff_le_factorization hne).mp hpe_dvd
  have hlt_f : ¬ (e + 1 ≤ (n.factorial + k).factorization p) :=
    mt (hp.pow_dvd_iff_le_factorization hne).mpr hpe1_ndvd
  have hfe : (n.factorial + k).factorization p = e := by omega
  have hbe : b ∣ e := by
    rw [he, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfe
    exact ⟨a.factorization p, hfe.symm⟩
  let d := b.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hde : d ∣ e := (Nat.minFac_dvd b).trans hbe
  have hd9 : d < 10 := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hde) (by omega)
  have hdcases : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
    have hcases : ∀ t : Fin 10, t.val.Prime →
        t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 := by decide
    exact hcases ⟨d, hd9⟩ hd
  obtain ⟨u, hu⟩ := Nat.minFac_dvd b
  have hey : n.factorial + k = (a ^ u) ^ d := by
    rw [he, hu, mul_comm, pow_mul]
  have hcs_all : compSmallCheck d = true := by
    rcases hdcases with h | h | h | h
    · exact (congrArg compSmallCheck h).trans compSmall2_checked
    · exact (congrArg compSmallCheck h).trans compSmall3_checked
    · exact (congrArg compSmallCheck h).trans compSmall5_checked
    · exact (congrArg compSmallCheck h).trans compSmall7_checked
  have hcs := below_spec hcs_all hk600
  have hcond : (isValidComp k && valMinFac k % d == 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨hvc, Nat.mod_eq_zero_of_dvd hde⟩
  simp only [hcond, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcs
  rcases hcs with hsm | ⟨k', hk'mem, hk'eq⟩
  · exact checkSmall_spec hdcases hlo hsm hey
  · rw [hk'eq] at hk'mem
    rcases hdcases with h | h | h | h
    · rw [h] at hk'mem hey
      simp only [largeKs, List.mem_append] at hk'mem
      rcases hk'mem with (h1 | h2) | h3
      · exact checkLarge_spec (Or.inl rfl) hlo hhi hkn h1 large2_1_checked hey
      · exact checkLarge_spec (Or.inl rfl) hlo hhi hkn h2 large2_2_checked hey
      · exact checkLarge_spec (Or.inl rfl) hlo hhi hkn h3 large2_3_checked hey
    · rw [h] at hk'mem hey
      exact checkLarge_spec (Or.inr (Or.inl rfl)) hlo hhi hkn hk'mem large3_checked hey
    · rw [h] at hk'mem hey
      exact checkLarge_spec (Or.inr (Or.inr (Or.inl rfl))) hlo hhi hkn hk'mem large5_checked hey
    · rw [h] at hk'mem hey
      exact checkLarge_spec (Or.inr (Or.inr (Or.inr rfl))) hlo hhi hkn hk'mem large7_checked hey

end FactorialOffset600

theorem OMA.solution : OMA.R_mse_3587363_R3_H2_R1_H2_R1.H1 := by
  intro n k a b hlo hhi hk hb he hsq
  by_contra! hkn
  by_cases hp : k.Prime
  · exact FactorialOffset600.no_power_prime hlo hhi hk hkn hp hb he
  · exact FactorialOffset600.no_power_comp hlo hhi hk hkn hp hb he hsq
