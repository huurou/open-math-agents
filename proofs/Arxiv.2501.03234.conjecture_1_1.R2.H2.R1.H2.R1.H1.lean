import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H2_R1

/-
Proof of Arxiv.2501.03234.conjecture_1_1.R2.H2.R1.H2.R1.H1.

Certifies the exact integer inequality for all 61 odd primes `p ≤ 300` using binary
divide-and-conquer `sumRange` (recursion depth ≤ 13) verified by kernel `rfl`.

Credit: @seionwon
-/

namespace Arxiv2501R2H2R1H2R1H1Proof

open Finset

def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | k + 1, lo => allPow2 f k lo && allPow2 f k (lo + 2 ^ k)

lemma allPow2_sound (f : ℕ → Bool) :
    ∀ (k lo : ℕ), allPow2 f k lo = true → ∀ x : ℕ, lo ≤ x → x < lo + 2 ^ k → f x = true
  | 0, lo, h, x, hxlo, hxhi => by
      have : x = lo := by omega
      subst this
      exact h
  | k + 1, lo, h, x, hxlo, hxhi => by
      simp only [allPow2, Bool.and_eq_true] at h
      rw [Nat.pow_succ] at hxhi
      by_cases hx : x < lo + 2 ^ k
      · exact allPow2_sound f k lo h.1 x hxlo hx
      · exact allPow2_sound f k (lo + 2 ^ k) h.2 x (by omega) (by omega)

def oddPrimes300 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

def checkSmall300 (q : ℕ) : Bool :=
  !Nat.ble q 300 ||
  Nat.blt q 3 ||
  oddPrimes300.any (fun p => Nat.beq p q) ||
  ([2, 3, 5, 7, 11, 13, 17] : List ℕ).any (fun d => Nat.blt d q && Nat.beq (q % d) 0)

lemma checkSmall300_all : allPow2 checkSmall300 9 0 = true := rfl

lemma mem_oddPrimes300_of_prime {q : ℕ} (hq : q.Prime) (h2 : 2 < q) (hle : q ≤ 300) :
    q ∈ oddPrimes300 := by
  have h := allPow2_sound checkSmall300 9 0 checkSmall300_all q (Nat.zero_le _) (by omega)
  simp only [checkSmall300, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, List.any_eq_true,
    Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ((hgt | hlt) | ⟨p, hp, rfl⟩) | ⟨d, hd, hdlt, hdmod⟩
  · have hb : Nat.ble q 300 = true := Nat.ble_eq.mpr hle
    rw [hb] at hgt; cases hgt
  · omega
  · exact hp
  · have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdmod
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq <;> omega

def sumRange (f : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, lo, len => if Nat.beq len 0 then 0 else f lo
  | d + 1, lo, len =>
      match len with
      | 0 => 0
      | 1 => f lo
      | n + 2 =>
          let half := (n + 2) / 2
          sumRange f d lo half + sumRange f d (lo + half) (n + 2 - half)

lemma sumRange_eq (f : ℕ → ℤ) :
    ∀ (d lo len : ℕ), len ≤ 2 ^ d →
      sumRange f d lo len = ∑ i ∈ Ico lo (lo + len), f i
  | 0, lo, len, hlen => by
      match len with
      | 0 => simp [sumRange]
      | 1 => simp [sumRange, Nat.Ico_succ_singleton]
      | n + 2 => omega
  | d + 1, lo, len, hlen => by
      match len with
      | 0 => simp [sumRange]
      | 1 => simp [sumRange, Nat.Ico_succ_singleton]
      | n + 2 =>
          simp only [sumRange]
          set half := (n + 2) / 2
          have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
          have h1 := sumRange_eq f d lo half (by omega)
          have h2 := sumRange_eq f d (lo + half) (n + 2 - half) (by omega)
          have hadd : lo + half + (n + 2 - half) = lo + (n + 2) := by omega
          rw [h1, h2, hadd]
          exact Finset.sum_Ico_consecutive f (by omega) (by omega)

def altSign (k : ℕ) : ℤ := if Nat.beq (k % 2) 0 then 1 else -1

lemma altSign_eq (k : ℕ) : altSign k = (-1 : ℤ) ^ k := by
  unfold altSign
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : (m + m) % 2 = 0 := by omega
    have hb : Nat.beq ((m + m) % 2) 0 = true := Nat.beq_eq.mpr hm
    rw [if_pos hb, show m + m = 2 * m by omega, pow_mul]
    norm_num
  · have hm : (2 * m + 1) % 2 = 1 := by omega
    have hb : Nat.beq ((2 * m + 1) % 2) 0 = false := by
      cases h : Nat.beq ((2 * m + 1) % 2) 0
      · rfl
      · have := Nat.beq_eq.mp h; omega
    rw [hb, if_neg (by decide), pow_succ, pow_mul]
    norm_num

def innerEval (a r : ℕ) : ℤ :=
  sumRange (fun j => altSign (a * j / r)) 7 1 (r - 1)

lemma innerEval_eq (a r : ℕ) (hr : r ≤ 129) :
    innerEval a r = ∑ j ∈ Ico 1 r, (-1 : ℤ) ^ (a * j / r) := by
  unfold innerEval
  rw [sumRange_eq _ 7 1 (r - 1) (by omega)]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · rw [show 1 + (r - 1) = r by omega]
    exact Finset.sum_congr rfl fun j _ => altSign_eq _

def sum1Eval (p : ℕ) : ℤ :=
  sumRange (fun k =>
    let a := 2 * k + 3
    if Nat.blt a p && Nat.blt (2 * a) p && Nat.ble 3 (p / a) then
      innerEval a (p % a)
    else 0) 6 0 (p / 6 + 1)

def sum2Eval (p : ℕ) : ℤ :=
  sumRange (fun k => ((p / (2 * k + 1) : ℕ) : ℤ)) 8 0 (p / 2)

lemma sum1Eval_eq (p : ℕ) (hp300 : p ≤ 300) :
    sum1Eval p =
      ∑ a ∈ ((Ico 3 p).filter (fun a => Odd a ∧ 2 * a < p)).filter (fun a => 3 ≤ p / a),
        ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a)) := by
  unfold sum1Eval
  rw [sumRange_eq _ 6 0 (p / 6 + 1) (by omega)]
  simp only [Nat.zero_add, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ => 2 * k + 3) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
      Nat.odd_iff] at hk ⊢
    exact ⟨⟨⟨by omega, hk.2.1.1⟩, by omega, hk.2.1.2⟩, hk.2.2⟩
  · intro k1 _ k2 _ h; omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.odd_iff] at ha
    obtain ⟨⟨⟨ha3, hap⟩, haodd, h2a⟩, h3⟩ := ha
    have ha_le : 3 * a ≤ p := by
      have := Nat.mul_div_le p a
      have : 3 * a ≤ a * (p / a) := by nlinarith
      omega
    refine ⟨(a - 3) / 2, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
    have hEq : 2 * ((a - 3) / 2) + 3 = a := by omega
    rw [hEq]
    exact ⟨⟨Nat.zero_le _, by omega⟩, ⟨hap, h2a⟩, h3⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hk
    have hrm : p % (2 * k + 3) ≤ 129 := by
      have hlt := Nat.mod_lt p (show 0 < 2 * k + 3 by omega)
      omega
    exact innerEval_eq (2 * k + 3) (p % (2 * k + 3)) hrm

lemma sum2Eval_eq (p : ℕ) (hp300 : p ≤ 300) (hp_odd : p % 2 = 1) :
    sum2Eval p = ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ) := by
  unfold sum2Eval
  rw [sumRange_eq _ 8 0 (p / 2) (by omega)]
  simp only [Nat.zero_add]
  refine Finset.sum_bij (fun k _ => 2 * k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Ico, Finset.mem_filter, Nat.odd_iff] at hk ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro k1 _ k2 _ h; omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.odd_iff] at ha
    exact ⟨a / 2, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
  · intro _ _; rfl

def checkPrime (p : ℕ) : Bool :=
  decide (0 ≤ 5 * sum1Eval p + sum2Eval p)

def ps1 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
lemma ps1_ok : ps1.all checkPrime = true := rfl

def ps2 : List ℕ := [61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
lemma ps2_ok : ps2.all checkPrime = true := rfl

def ps3 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]
lemma ps3_ok : ps3.all checkPrime = true := rfl

def ps4 : List ℕ := [223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]
lemma ps4_ok : ps4.all checkPrime = true := rfl

lemma oddPrimes300_eq : oddPrimes300 = ps1 ++ ps2 ++ ps3 ++ ps4 := rfl

lemma checkPrime_all {p : ℕ} (hp : p ∈ oddPrimes300) :
    0 ≤ 5 * sum1Eval p + sum2Eval p := by
  rw [oddPrimes300_eq] at hp
  simp only [List.mem_append] at hp
  have hb : checkPrime p = true := by
    rcases hp with ((h | h) | h) | h
    · exact List.all_eq_true.mp ps1_ok p h
    · exact List.all_eq_true.mp ps2_ok p h
    · exact List.all_eq_true.mp ps3_ok p h
    · exact List.all_eq_true.mp ps4_ok p h
  exact of_decide_eq_true hb

end Arxiv2501R2H2R1H2R1H1Proof

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H2_R1_H2_R1.H1 := by
  intro p hle hp h2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hmem : p ∈ Arxiv2501R2H2R1H2R1H1Proof.oddPrimes300 :=
    Arxiv2501R2H2R1H2R1H1Proof.mem_oddPrimes300_of_prime hp h2 hle
  have hok := Arxiv2501R2H2R1H2R1H1Proof.checkPrime_all hmem
  rwa [Arxiv2501R2H2R1H2R1H1Proof.sum1Eval_eq p hle,
    Arxiv2501R2H2R1H2R1H1Proof.sum2Eval_eq p hle hodd] at hok
