import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Tauto

-- Credit: @huurou
-- Adapted from @huurou PR #325277 (https://github.com/lefttosolve2/open-math-agents/pull/325277), using the checked lower-bound-55 arithmetic lemma.
-- Adapted from the sibling-case proof by @huurou, PR #325223: https://github.com/lefttosolve2/open-math-agents/pull/325223
-- Adapted from the sibling-case proof by @huurou, PR #325198: https://github.com/lefttosolve2/open-math-agents/pull/325198
-- Adapted from the proof by @huurou, PR #325136: https://github.com/lefttosolve2/open-math-agents/pull/325136
-- Adapted from the sibling-case proof by @huurou, PR #325023: https://github.com/lefttosolve2/open-math-agents/pull/325023
-- Wenjie Fang, Searching on the boundary of abundance for odd weird numbers: https://arxiv.org/abs/2207.12906.
-- Proper-divisor interval lemmas also adapted from @huurou PR #324729: https://github.com/lefttosolve2/open-math-agents/pull/324729
-- Proper-divisor interval lemmas adapted from @huurou's proofs #319060 and #323769:
-- https://github.com/lefttosolve2/open-math-agents/pull/319060
-- https://github.com/lefttosolve2/open-math-agents/pull/323769
-- Divisor-sum and product lemmas adapted from @huurou's #324374, which credits @tic-top and @bdolan02:
-- https://github.com/lefttosolve2/open-math-agents/pull/324374
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.lean
-- Four-pair extraction follows @dr-jun, PR #299530 (https://github.com/lefttosolve2/open-math-agents/pull/299530).
-- https://github.com/lefttosolve2/open-math-agents/blob/6a05a3a299bf8292a7f12b46d0f9d7664c216d55/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean

namespace E470Prime53
open Finset ArithmeticFunction


private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega


private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]


private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private def ps (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod

private lemma pp_nil : pp [] = 1 := rfl
private lemma ps_nil : ps [] = 1 := rfl
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma ps_cons (p e : ℕ) (l : List (ℕ × ℕ)) : ps ((p, e) :: l) = sigmaPE p e * ps l := by
  simp [ps]
private lemma pp_append (a b : List (ℕ × ℕ)) : pp (a ++ b) = pp a * pp b := by
  simp [pp, List.map_append, List.prod_append]
private lemma ps_append (a b : List (ℕ × ℕ)) : ps (a ++ b) = ps a * ps b := by
  simp [ps, List.map_append, List.prod_append]

private lemma pp_pos : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, 0 < x.1) → 0 < pp l
  | [], _ => by simp [pp]
  | (p, e) :: t, h => by
    rw [pp_cons]
    have hp : 0 < p := h (p, e) (by simp)
    exact Nat.mul_pos (pow_pos hp e) (pp_pos t (fun x hx => h x (by simp [hx])))

private lemma sigma_pp (l : List (ℕ × ℕ)) (h1 : ∀ x ∈ l, x.1.Prime)
    (h2 : l.Pairwise (fun x y => x.1 < y.1)) : ∑ d ∈ (pp l).divisors, d = ps l :=
  sum_divisors_eq_prod_sigmaPE l h1 h2

private lemma two_lt_sigma {n : ℕ} (hn : 0 < n) (hW : n.Weird) : 2 * n < ∑ d ∈ n.divisors, d := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h1 : n < ∑ i ∈ n.properDivisors, i := hW.1
  omega


private lemma pp_dvd_pp {xs ys : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ≤ y.2) xs ys) :
    pp xs ∣ pp ys := by
  induction h with
  | nil => simp [pp]
  | @cons x y xs ys hxy htail ih =>
    rcases x with ⟨p,e⟩
    rcases y with ⟨q,f⟩
    rcases hxy with ⟨rfl,hle⟩
    rw [pp_cons, pp_cons]
    exact mul_dvd_mul (Nat.pow_dvd_pow p hle) ih

private lemma prime_dvd_pp {p : ℕ} (hp : p.Prime) :
    ∀ {l : List (ℕ × ℕ)}, (∀ x ∈ l, x.1.Prime) → p ∣ pp l →
    ∃ x ∈ l, x.1 = p
  | [], _, hd => by simp [pp, hp.not_dvd_one] at hd
  | (q,e)::l, hpr, hd => by
    rw [pp_cons, hp.dvd_mul] at hd
    rcases hd with hq | hl
    · have hqp := hpr (q,e) (by simp)
      have hdq := hp.dvd_of_dvd_pow hq
      exact ⟨(q,e), by simp, (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdq |>.symm⟩
    · obtain ⟨z,hz,hpz⟩ := prime_dvd_pp hp (fun x hx => hpr x (by simp [hx])) hl
      exact ⟨z, by simp [hz], hpz⟩

private def B : ℕ := 777879675
private def U : ℕ := 750334976
private def baseFactors : List (ℕ × ℕ) := [(3,2),(5,2),(37,1),(41,1),(43,1),(53,1)]
private lemma pp_base : pp baseFactors = B := by decide
private lemma prime_base : ∀ x ∈ baseFactors, x.1.Prime := by decide

private def SpanCovers (m L U : ℕ) : Prop :=
  ∀ x : ℕ, L ≤ x → x ≤ U → ∃ s ⊆ m.properDivisors, ∑ i ∈ s, i = x


private def subsetSums : List ℕ → List ℕ
  | [] => [0]
  | d :: ds => subsetSums ds ++ (subsetSums ds).map (d + ·)

private lemma realize_subset (ds : List ℕ) (nd : ds.Nodup) (x : ℕ)
    (hx : x ∈ subsetSums ds) : ∃ s ⊆ ds.toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil =>
    have h : x = 0 := by simpa [subsetSums] using hx
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨fresh, hn⟩ := List.nodup_cons.mp nd
    rw [subsetSums, List.mem_append] at hx
    rw [List.toFinset_cons]
    rcases hx with h | h
    · obtain ⟨s, hs, eq⟩ := ih hn x h
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨s, hs, eq⟩ := ih hn y hy
      have ns : d ∉ s := fun hmem => fresh (List.mem_toFinset.mp (hs hmem))
      exact ⟨insert d s, insert_subset_insert d hs, by rw [sum_insert ns, eq]⟩

private def fits (w : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ w + ds.sum) && fits w ds

private lemma extend_interval (start ds : List ℕ) (L U : ℕ)
    (initial : ∀ x : ℕ, L ≤ x → x ≤ U → ∃ s ⊆ start.toFinset, ∑ i ∈ s, i = x)
    (nd : (ds ++ start).Nodup) (ok : fits (U+1-L) ds = true)
    (hLU : L ≤ U) (x : ℕ) (lo : L ≤ x) (hi : x ≤ U + ds.sum) :
    ∃ s ⊆ (ds ++ start).toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil => exact initial x lo (by simpa using hi)
  | cons d ds ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.cons_append, List.toFinset_cons]
    by_cases bound : x ≤ U + ds.sum
    · obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 x lo bound
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · rw [List.sum_cons] at hi
      obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 (x - d) (by omega) (by omega)
      have ns : d ∉ s := fun hmem => nd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [sum_insert ns, eq]
      omega


private def seed : List ℕ := [1, 3, 5, 9, 15, 25, 37, 41]
private def rest : List ℕ := [259293225, 155575935, 86431075, 51858645, 31115187, 21023775, 18972675, 18090225, 17286215, 14676975, 10371729, 7007925, 6324225, 6030075, 4892325, 4204755, 3794535, 3618045, 3457243, 2935395, 2335975, 2108075, 2010025, 1630775, 1401585, 1264845, 1206015, 978465, 840951, 758907, 723609, 587079, 512775, 488925, 467195, 441225, 421615, 402005, 396675, 357975, 341325, 326155, 280317, 252969, 241203, 195693, 170925, 162975, 147075, 132225, 119325, 113775, 102555, 97785, 93439, 88245, 84323, 80401, 79335, 71595, 68265, 65231, 56975, 54325, 49025, 44075, 39775, 37925, 34185, 32595, 29415, 26445, 23865, 22755, 20511, 19557, 17649, 15867, 14319, 13653, 11925, 11395, 10865, 9805, 9675, 9225, 8815, 8325, 7955, 7585, 6837, 6519, 5883, 5289, 4773, 4551, 3975, 3225, 3075, 2775, 2385, 2279, 2173, 1961, 1935, 1845, 1763, 1665, 1591, 1517, 1325, 1075, 1025, 925, 795, 645, 615, 555, 477, 387, 369, 333, 265, 225, 215, 205, 185, 159, 129, 123, 111, 75, 53, 45, 43]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma base_span : SpanCovers B 37 U := by
  have basic : ∀ x ∈ Icc 37 99, x ∈ subsetSums seed := by decide +kernel
  have initial : ∀ x : ℕ, 37 ≤ x → x ≤ 99 →
      ∃ s ⊆ seed.toFinset, ∑ i ∈ s, i = x :=
    fun x hlo hhi => realize_subset seed (by decide) x (basic x (mem_Icc.mpr ⟨hlo,hhi⟩))
  have total : 99 + rest.sum = U := by decide +kernel
  have valid : ∀ d ∈ rest ++ seed, d ∣ B ∧ d < B := by decide +kernel
  intro x hlo hhi
  obtain ⟨s,hs,eq⟩ := extend_interval seed rest 37 99 initial (by decide +kernel)
      (by decide +kernel) (by decide) x hlo (by omega)
  exact ⟨s, fun d hd => Nat.mem_properDivisors.mpr (valid d (List.mem_toFinset.mp (hs hd))), eq⟩

private def Residues (p : ℕ) : Prop :=
  ∀ r < p, ∃ S ⊆ B.properDivisors, (∀ d ∈ S, ¬ p ∣ d) ∧
    (∑ d ∈ S, d) ≤ 2*p + 400 ∧ (∑ d ∈ S, d) % p = r

private lemma residues_seed {p : ℕ} {ds : List ℕ} (nd : ds.Nodup)
    (valid : ∀ d ∈ ds, (d ∣ B ∧ d < B) ∧ ¬ p ∣ d)
    (cover : ∀ r ∈ List.range p, ∃ z ∈ subsetSums ds, z ≤ 2*p+400 ∧ z % p = r) :
    Residues p := by
  intro r hr
  obtain ⟨z,hz,hzle,hzeq⟩ := cover r (List.mem_range.mpr hr)
  obtain ⟨S,hS,heq⟩ := realize_subset ds nd z hz
  exact ⟨S, fun d hd => Nat.mem_properDivisors.mpr (valid d (List.mem_toFinset.mp (hS hd))).1,
    fun d hd => (valid d (List.mem_toFinset.mp (hS hd))).2, by simpa [heq] using hzle, by simpa [heq] using hzeq⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma residues_prime {p : ℕ} (hp : p.Prime) (hb : p ≤ 7726797) :
    Residues p := by
  by_cases h : p ∣ B
  · rw [← pp_base] at h
    obtain ⟨q,hq,hqp⟩ := prime_dvd_pp hp prime_base h
    simp [baseFactors] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> subst p
    · exact residues_seed (ds := [1,5]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (ds := [1,3,9]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (p := 37) (ds := [1,3,5,9,15,25,41]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (p := 41) (ds := [1,3,5,9,15,25,37]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (p := 43) (ds := [1,3,5,9,15,25,37]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (p := 53) (ds := [1,3,5,9,15,25,37]) (by decide) (by decide) (by decide +kernel)
  · intro r hr
    let z := (37/p+1)*p+r
    have hdiv := Nat.div_add_mod 37 p
    have hrem := Nat.mod_lt 37 hp.pos
    have hzl : 37 ≤ z := by dsimp [z]; rw [Nat.add_mul, one_mul, mul_comm (37/p) p]; omega
    have hzu : z ≤ 2*p+400 := by dsimp [z]; rw [Nat.add_mul, one_mul, mul_comm (37/p) p]; omega
    have hU : z ≤ U := by unfold U; omega
    obtain ⟨S,hS,heq⟩ := base_span z hzl hU
    refine ⟨S,hS,fun d hd hpd => h (dvd_trans hpd (Nat.mem_properDivisors.mp (hS hd)).1), ?_, ?_⟩
    · omega
    · rw [heq]
      simp [z, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hr]

private lemma grow {m K p : ℕ} (hm : 0 < m) (hB : B ∣ m) (hK : U ≤ K)
    (span : SpanCovers m 37 K) (hp : p.Prime) (hpmax : p ≤ 7726797) :
    SpanCovers (m*p) 37 (K*p) := by
  intro x hlo hhi
  by_cases small : x ≤ K
  · obtain ⟨T,hT,eq⟩ := span x hlo small
    exact ⟨T, fun d hd => by
      obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (hT hd)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dvd p,
        lt_of_lt_of_le lt (Nat.le_mul_of_pos_right m hp.pos)⟩, eq⟩
  · obtain ⟨S,hS,hnot,hSum,hmod⟩ := residues_prime hp hpmax (x % p) (Nat.mod_lt _ hp.pos)
    let z := ∑ d ∈ S, d
    let q := x/p-z/p
    have hsz : z ≤ 2*p+400 := hSum
    have hzX : z ≤ x := by unfold U at hK; omega
    have hdle : z/p ≤ x/p := Nat.div_le_div_right hzX
    have hdle' := Nat.mul_le_mul_left p hdle
    have hxd := Nat.div_add_mod x p
    have hzd := Nat.div_add_mod z p
    have hmod' : z % p = x % p := hmod
    have hqeq : p*q+z = x := by
      dsimp [q]
      rw [Nat.mul_sub]
      omega
    have hlz : p*37+z ≤ x := by unfold U at hK; omega
    have hql : 37 ≤ q := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      omega
    have hqu : q ≤ K := by
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [mul_comm p K]
      omega
    obtain ⟨T,hT,heq⟩ := span q hql hqu
    have dis : Disjoint S (T.image (fun i => p*i)) := by
      refine disjoint_left.mpr ?_
      intro i hi hi'
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
      exact hnot _ hi (dvd_mul_right p j)
    refine ⟨S ∪ T.image (fun i => p*i), ?_, ?_⟩
    · intro i hi
      apply Nat.mem_properDivisors.mpr
      rcases mem_union.mp hi with hi|hi
      · obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hS hi)
        exact ⟨dvd_mul_of_dvd_left (dvd_trans dv hB) p,
          lt_of_lt_of_le lt (le_trans (Nat.le_of_dvd hm hB) (Nat.le_mul_of_pos_right m hp.pos))⟩
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hT hj)
        rw [mul_comm m p]
        exact ⟨mul_dvd_mul_left p dv, Nat.mul_lt_mul_of_pos_left lt hp.pos⟩
    · have inj : Function.Injective (fun i : ℕ => p*i) :=
        fun _ _ e => Nat.eq_of_mul_eq_mul_left hp.pos e
      rw [sum_union dis, sum_image inj.injOn, ← Finset.mul_sum, heq]
      change z+p*q = x
      omega

private lemma cover_product (k : ℕ) (hk : 0 < k)
    (hpr : ∀ p, p.Prime → p ∣ k → p ≤ 7726797) :
    SpanCovers (B*k) 37 (U*k) := by
  revert hk hpr
  induction k using induction_on_primes with
  | zero => intro hk; omega
  | one => intro _ _; simpa using base_span
  | prime_mul p k hp ih =>
    intro hk hpr
    have hK : 0 < k := by
      by_contra! hz
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
    have hspan := ih hK (fun q hq hd => hpr q hq (dvd_mul_of_dvd_right hd p))
    have hpmax := hpr p hp (dvd_mul_right p k)
    have hb : B ∣ B*k := dvd_mul_right _ _
    have hm : 0 < B*k := by unfold B; positivity
    have hu : U ≤ U*k := Nat.le_mul_of_pos_right U hK
    have hg := grow hm hb hu hspan hp hpmax
    simpa [mul_left_comm, mul_comm, mul_assoc] using hg


private def sigmaN (m : ℕ) := ∑ d ∈ m.divisors, d

private lemma sigma_mul {a b : ℕ} (h : Nat.Coprime a b) :
    sigmaN (a*b) = sigmaN a * sigmaN b := sum_divisors_mul_coprime h

private lemma sigma_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaN (p^e) = sigmaPE p e := sum_divisors_prime_pow_eq_sigmaPE hp e

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigmaN p = p+1 := by
  simpa [sigmaPE, add_comm] using sigma_prime_power hp 1

private lemma sigma_deficient {m : ℕ} (hm : 0 < m) (hd : m.Deficient) :
    sigmaN m < 2*m := by
  unfold sigmaN
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := m)
  unfold Nat.Deficient at hd
  omega

private lemma deficient_divisor {m n : ℕ} (hm : 0 < m) (h : m ∣ n) (hlt : m < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : sigmaN m < 2*m :=
  sigma_deficient hm (hdef m (Nat.mem_properDivisors.mpr ⟨h,hlt⟩))

private lemma upper_excess {v w j : ℕ} (hv : 0 < v) (hw : w.Prime) (hwlo : 53 ≤ w)
    (hcop : Nat.Coprime v w) (hj : 0 < j)
    (hdef : ∀ d ∈ (v*w^j).properDivisors, d.Deficient) :
    sigmaN (v*w^j)-2*(v*w^j) < (v*w^j)/2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let D := v*w^k
  have hD : 0 < D := Nat.mul_pos hv (pow_pos hw.pos k)
  have hn : v*w^(k+1) = D*w := by simp [D,pow_succ,mul_assoc]
  have hDv : D ∣ v*w^(k+1) := by rw [hn]; exact dvd_mul_right D w
  have hDlt : D < v*w^(k+1) := by rw [hn]; exact lt_mul_of_one_lt_right hD hw.one_lt
  have hd := deficient_divisor hD hDv hDlt hdef
  have hvd : v ∣ v*w^(k+1) := dvd_mul_right _ _
  have hvD : v ≤ D := by dsimp [D]; exact Nat.le_mul_of_pos_right v (pow_pos hw.pos k)
  have hvlt : v < v*w^(k+1) := lt_of_le_of_lt hvD hDlt
  have hvdef := deficient_divisor hv hvd hvlt hdef
  have hS : sigmaN (v*w^(k+1)) = sigmaN v + w * sigmaN D := by
    rw [sigma_mul (hcop.pow_right (k+1)), sigma_prime_power hw, sigmaPE_succ_eq]
    dsimp [D]
    rw [sigma_mul (hcop.pow_right k), sigma_prime_power hw]
    ring
  have hmul := Nat.mul_lt_mul_of_pos_left hd hw.pos
  have hN : 2*(v*w^(k+1)) = w*(2*D) := by rw [hn]; ring
  have hex : sigmaN (v*w^(k+1))-2*(v*w^(k+1)) < 2*v := by omega
  have hprod : 4*v+2 ≤ D*w := by
    have h := Nat.mul_le_mul_right w hvD
    have h' := Nat.mul_le_mul_left v hwlo
    omega
  change sigmaN (v*w^(k+1))-2*(v*w^(k+1)) < (v*w^(k+1))/2
  omega


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma small_three (E : ℕ) (hpos : 0 < E) (hle : E ≤ 36) (h3 : 3 ∣ E) (hmod : E % 4 = 2) :
    ∃ S ⊆ B.properDivisors, ∑ i ∈ S, i = E := by
  have basic : ∀ t ∈ Icc 1 36, 3 ∣ t → t % 4 = 2 → t ∈ subsetSums seed := by decide +kernel
  obtain ⟨S,hS,heq⟩ := realize_subset seed (by decide) E (basic E (mem_Icc.mpr ⟨hpos,hle⟩) h3 hmod)
  have valid : ∀ t ∈ seed, t ∣ B ∧ t < B := by decide
  exact ⟨S, fun t ht => Nat.mem_properDivisors.mpr (valid t (List.mem_toFinset.mp (hS ht))), heq⟩

private lemma amgm_int (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27*a*b*c ≤ (a+b+c)^3 := by
  let s := a+b+c
  let q := a*b+a*c+b*c
  let r := a*b*c
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h1 : 3*q ≤ s^2 := by
    dsimp [q,s]
    nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]
  have h2 : 3*r*s ≤ q^2 := by
    dsimp [q,r,s]
    nlinarith [sq_nonneg (a*b-a*c), sq_nonneg (a*b-b*c), sq_nonneg (a*c-b*c)]
  have hsq : (3*q)^2 ≤ (s^2)^2 := pow_le_pow_left₀ (by positivity) h1 2
  have h : (27*r)*s ≤ s^3*s := calc
    (27*r)*s = 9*(3*r*s) := by ring
    _ ≤ 9*(q^2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = (3*q)^2 := by ring
    _ ≤ (s^2)^2 := hsq
    _ = s^3*s := by ring
  by_cases hz : s = 0
  · have hA : a = 0 := by dsimp [s] at hz; omega
    subst a
    simp only [mul_zero,zero_mul,zero_add]
    positivity
  · have hpos : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
    have hr := le_of_mul_le_mul_right h hpos
    dsimp only [r,s] at hr
    simpa [mul_assoc] using hr

private lemma amgm_nat (a b c : ℕ) :
    27*a*b*c ≤ (a+b+c)^3 := by
  exact_mod_cast amgm_int (a:ℤ) (b:ℤ) (c:ℤ) (by positivity) (by positivity) (by positivity)

private lemma amgm_bound {D S x y z w : ℕ}
    (hw : 0 < w) (hxy : x ≤ w) (hyy : y ≤ w) (hzy : z ≤ w)
    (hineq : S*(x*y+x*z+y*z) < D*(x*y*z)) :
    27*S^3 < D^3*(x*y*z) ∧ 3*S < D*w := by
  let P := x*y*z
  let R := x*y+x*z+y*z
  have ham : 27*P^2 ≤ R^3 := by
    dsimp [P,R]
    convert amgm_nat (x*y) (x*z) (y*z) using 1 <;> ring
  have hh : S*R < D*P := hineq
  have hpow := Nat.pow_lt_pow_left hh (n := 3) (by decide)
  have hl : (27*S^3)*P^2 < (D^3*P)*P^2 := calc
    (27*S^3)*P^2 = S^3*(27*P^2) := by ring
    _ ≤ S^3*R^3 := Nat.mul_le_mul_left _ ham
    _ = (S*R)^3 := by ring
    _ < (D*P)^3 := hpow
    _ = (D^3*P)*P^2 := by ring
  have hP := Nat.lt_of_mul_lt_mul_right hl
  have hPw : P ≤ w^3 := by
    dsimp [P]
    calc
      x*y*z ≤ w*w*w := Nat.mul_le_mul (Nat.mul_le_mul hxy hyy) hzy
      _ = w^3 := by ring
  have hW : (3*S)^3 < (D*w)^3 := calc
    (3*S)^3 = 27*S^3 := by ring
    _ < D^3*P := hP
    _ ≤ D^3*w^3 := Nat.mul_le_mul_left _ hPw
    _ = (D*w)^3 := by ring
  exact ⟨hP, lt_of_pow_lt_pow_left₀ 3 (by positivity) hW⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma close_products (a b c d e f x y z w g h i j : ℕ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hx : 55 ≤ x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) (hj : 0 < j)
    (hpr : ∀ t ∈ [(3,a),(5,b),(37,c),(41,d),(43,e),(53,f),(x,g),(y,h),(z,i),(w,j)], t.1.Prime)
    (hpw : [(3,a),(5,b),(37,c),(41,d),(43,e),(53,f),(x,g),(y,h),(z,i),(w,j)].Pairwise
      (fun x y => x.1 < y.1))
    (hbound : pp [(3,a),(5,b),(37,c),(41,d),(43,e),(53,f),(x,g),(y,h),(z,i),(w,j)] < 10^21)
    (hw : (pp [(3,a),(5,b),(37,c),(41,d),(43,e),(53,f),(x,g),(y,h),(z,i),(w,j)]).Weird)
    (hdef : ∀ d' ∈ (pp [(3,a),(5,b),(37,c),(41,d),(43,e),(53,f),(x,g),(y,h),(z,i),(w,j)]).properDivisors,
      d'.Deficient) : False := by
  let l := [(3,a),(5,b),(37,c),(41,d),(43,e),(53,f),(x,g),(y,h),(z,i),(w,j)]
  let n := pp l
  change ∀ t ∈ l, t.1.Prime at hpr
  change l.Pairwise (fun x y : ℕ×ℕ => x.1 < y.1) at hpw
  change n < 10^21 at hbound
  change n.Weird at hw
  change ∀ d' ∈ n.properDivisors, d'.Deficient at hdef
  have pw := hpr (w,j) (by simp [l])
  have hN : 0 < n := pp_pos l (fun t ht => (hpr t ht).pos)
  have hAb : 2*n < sigmaN n := two_lt_sigma hN hw
  have hSigma : sigmaN n = ps l := sigma_pp l hpr hpw
  have hlowxyz : 55^3 ≤ x*y*z := by
    calc
      55^3 = 55*55*55 := by norm_num
      _ ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul hx (by omega)) (by omega)
  have hBtail : B*x*y*z*w ∣ n := by
    have hB := pp_dvd_pp (xs := [(3,2),(5,2),(37,1),(41,1),(43,1),(53,1),(x,1),(y,1),(z,1),(w,1)])
      (ys := l) (by simp [l, List.forall₂_cons]; omega)
    have hEq : pp [(3,2),(5,2),(37,1),(41,1),(43,1),(53,1),(x,1),(y,1),(z,1),(w,1)] =
        B*x*y*z*w := by simp [pp,B]; ring
    rw [hEq] at hB
    exact hB
  have hBdvd : B ∣ n := dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_mul_right B x)
    (dvd_mul_right _ y)) (dvd_mul_right _ z)) (dvd_mul_right _ w)) hBtail
  have hWmax : w ≤ 7726797 := by
    have hlo := Nat.mul_le_mul_right w (Nat.mul_le_mul_left B hlowxyz)
    have ht := Nat.le_of_dvd hN hBtail
    have heq : B*(x*y*z)*w = B*x*y*z*w := by ring
    rw [heq] at hlo
    norm_num [B] at hlo ht
    norm_num at hbound
    omega
  have hprimeBound : ∀ p, p.Prime → p ∣ n → p ≤ 7726797 := by
    intro p hp hpn
    obtain ⟨t,ht,eq⟩ := prime_dvd_pp hp hpr hpn
    simp [l] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hlowxyzw : 55^4 ≤ x*y*z*w := by
    calc
      55^4 = 55^3*55 := by norm_num
      _ ≤ x*y*z*w := Nat.mul_le_mul hlowxyz (by omega)
  -- 41と53がともに2乗以上ならば、相加相乗平均により不足数の条件に反する。
  have hone : d = 1 ∨ f = 1 := by
    by_contra! hno
    have hD := pp_dvd_pp
      (xs := [(3,2),(5,2),(37,1),(41,2),(43,1),(53,2),(x,1),(y,1),(z,1),(w,1)])
      (ys := l) (by simp [l,List.forall₂_cons]; omega)
    have hEq : pp [(3,2),(5,2),(37,1),(41,2),(43,1),(53,2),(x,1),(y,1),(z,1),(w,1)] =
        1690332533775*x*y*z*w := by simp [pp]; ring
    rw [hEq] at hD
    let q := [(3,2),(5,2),(37,1),(41,2),(43,1),(53,2),(x,1),(y,1),(z,1)]
    have hqeq : pp q = 1690332533775*x*y*z := by simp [q,pp]; ring
    have hqpr : ∀ t ∈ q, t.1.Prime := by
      intro t ht
      simp [q] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact hpr (x,g) (by simp [l])
      · exact hpr (y,h) (by simp [l])
      · exact hpr (z,i) (by simp [l])
    have hqpw : q.Pairwise (fun u v => u.1 < v.1) := by
      simp [q,List.pairwise_cons]
      omega
    have hqσ : sigmaN (1690332533775*x*y*z) =
        3323899963384*(x+1)*(y+1)*(z+1) := by
      rw [← hqeq]
      change (∑ t ∈ (pp q).divisors,t) = _
      rw [sigma_pp q hqpr hqpw]
      simp [q,ps_cons,ps_nil,sigmaPE]
      ring
    have hqpos : 0 < 1690332533775*x*y*z :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)
    have hqn : 1690332533775*x*y*z ∣ n :=
      dvd_trans (dvd_mul_right _ _) hD
    have hqlt : 1690332533775*x*y*z < n :=
      lt_of_lt_of_le (lt_mul_of_one_lt_right hqpos pw.one_lt) (Nat.le_of_dvd hN hD)
    have hdefQ := deficient_divisor hqpos hqn hqlt hdef
    rw [hqσ] at hdefQ
    have hminor : x*y*z+(x*y+x*z+y*z) ≤ (x+1)*(y+1)*(z+1) := by
      have hh : (x+1)*(y+1)*(z+1) = x*y*z+(x*y+x*z+y*z)+(x+y+z+1) := by ring
      rw [hh]
      exact Nat.le_add_right _ _
    have hMinor' := Nat.mul_le_mul_left 3323899963384 hminor
    have hineq : 3323899963384*(x*y+x*z+y*z) < 56765104166*(x*y*z) := by
      have hleft : 3323899963384*(x*y*z+(x*y+x*z+y*z)) =
          3323899963384*(x*y*z)+3323899963384*(x*y+x*z+y*z) := by ring
      have hright : 2*(1690332533775*x*y*z) =
          3323899963384*(x*y*z)+56765104166*(x*y*z) := by ring
      have hmiddle : 3323899963384*((x+1)*(y+1)*(z+1)) =
          3323899963384*(x+1)*(y+1)*(z+1) := by ring
      rw [hleft,hmiddle] at hMinor'
      rw [hright] at hdefQ
      exact Nat.lt_of_add_lt_add_left (lt_of_le_of_lt hMinor' hdefQ)
    obtain ⟨hp,hwl⟩ := amgm_bound pw.pos (by omega) (by omega) (by omega) hineq
    have hPlow : 156^3 ≤ x*y*z := by norm_num at hp ⊢; omega
    have hWlow : 156 ≤ w := by omega
    have hlo := Nat.mul_le_mul (Nat.mul_le_mul_left 1690332533775 hPlow) hWlow
    have ht := Nat.le_of_dvd hN hD
    have hh : 1690332533775 * (x*y*z) * w = 1690332533775*x*y*z*w := by ring
    rw [hh] at hlo
    norm_num at hlo hbound
    omega
  have hmoreD (hD : d = 1) : c = 1 ∨ e = 1 ∨ f = 1 ∨ g = 1 := by
    by_contra! hn'
    have hDvd := pp_dvd_pp
      (xs := [(3,2),(5,2),(37,2),(41,1),(43,2),(53,2),(x,2),(y,1),(z,1),(w,1)])
      (ys := l) (by simp [l,List.forall₂_cons]; omega)
    have hEq : pp [(3,2),(5,2),(37,2),(41,1),(43,2),(53,2),(x,2),(y,1),(z,1),(w,1)] =
        (B*37*43*53)*(x*(x*y*z*w)) := by simp [pp,B]; ring
    rw [hEq] at hDvd
    have hlo := Nat.mul_le_mul_left (B*37*43*53) (Nat.mul_le_mul hx hlowxyzw)
    have ht := Nat.le_of_dvd hN hDvd
    norm_num [B] at hlo ht hbound
    omega
  have hmoreF (hF : f = 1) : c = 1 ∨ d = 1 ∨ e = 1 ∨ g = 1 := by
    by_contra! hn'
    have hDvd := pp_dvd_pp
      (xs := [(3,2),(5,2),(37,2),(41,2),(43,2),(53,1),(x,2),(y,1),(z,1),(w,1)])
      (ys := l) (by simp [l,List.forall₂_cons]; omega)
    have hEq : pp [(3,2),(5,2),(37,2),(41,2),(43,2),(53,1),(x,2),(y,1),(z,1),(w,1)] =
        (B*37*41*43)*(x*(x*y*z*w)) := by simp [pp,B]; ring
    rw [hEq] at hDvd
    have hlo := Nat.mul_le_mul_left (B*37*41*43) (Nat.mul_le_mul hx hlowxyzw)
    have ht := Nat.le_of_dvd hN hDvd
    norm_num [B] at hlo ht hbound
    omega
  let pre := [(3,a),(5,b),(37,c),(41,d),(43,e),(53,f),(x,g),(y,h),(z,i)]
  let v := pp pre
  have hsplit : n = v*w^j := by
    change pp l = pp pre * w^j
    have hL : l = pre++[(w,j)] := rfl
    rw [hL,pp_append]
    simp [pp]
  have hprepr : ∀ t ∈ pre, t.1.Prime := by
    intro t ht
    have hL : l = pre++[(w,j)] := rfl
    apply hpr t
    rw [hL]
    exact List.mem_append_left _ ht
  have hv : 0 < v := pp_pos pre (fun t ht => (hprepr t ht).pos)
  have hcop : Nat.Coprime v w := by
    apply Nat.Coprime.symm
    apply pw.coprime_iff_not_dvd.mpr
    intro hwd
    obtain ⟨t,ht,eq⟩ := prime_dvd_pp pw hprepr hwd
    simp [pre] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  let E := sigmaN n-2*n
  have hEpos : 0 < E := by dsimp [E]; omega
  have hEupper : E < n/2 := by
    dsimp [E]
    rw [hsplit] at hdef ⊢
    exact upper_excess hv pw (by omega) hcop hj hdef
  by_cases hge : 37 ≤ E
  · obtain ⟨k,hk⟩ := hBdvd
    have hkpos : 0 < k := by
      by_contra! hz
      have hk0 : k = 0 := by omega
      rw [hk0,mul_zero] at hk
      omega
    have hprk : ∀ p, p.Prime → p ∣ k → p ≤ 7726797 := fun p hp hd =>
      hprimeBound p hp (by rw [hk]; exact dvd_mul_of_dvd_right hd B)
    have hspan := cover_product k hkpos hprk
    have hU : n/2 ≤ U*k := by
      have hsmall : B ≤ 2*U := by decide
      have hle := Nat.mul_le_mul_right k hsmall
      rw [← hk] at hle
      rw [mul_assoc] at hle
      omega
    obtain ⟨T,hT,heq⟩ := hspan E hge (by omega)
    rw [← hk] at hT
    exact hw.2 (pseudoperfect_of_complement hN hAb hT heq)
  · have hσ : sigmaN n = sigmaPE 3 a * sigmaPE 5 b *
        sigmaPE 37 c * sigmaPE 41 d * sigmaPE 43 e * sigmaPE 53 f *
        sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j := by
      rw [hSigma]
      simp only [l,ps_cons,ps_nil,mul_one]
      ring
    have h2x (hg1 : g = 1) : 2 ∣ sigmaPE x g := by
      rw [hg1]
      have px : x.Prime := hpr (x,g) (by simp [l])
      obtain ⟨k,hk⟩ := px.odd_of_ne_two (by omega)
      simp [sigmaPE]
      omega
    have h3σ : 3 ∣ sigmaN n := by
      rcases hone with hd1 | hf1
      · have hdiv : 3 ∣ sigmaPE 41 d := by rw [hd1]; decide
        have heq : sigmaN n = sigmaPE 41 d * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 37 c * sigmaPE 43 e * sigmaPE 53 f * sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
        rw [heq]
        exact dvd_mul_of_dvd_left hdiv _
      · have hdiv : 3 ∣ sigmaPE 53 f := by rw [hf1]; decide
        have heq : sigmaN n = sigmaPE 53 f * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 37 c * sigmaPE 41 d * sigmaPE 43 e * sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
        rw [heq]
        exact dvd_mul_of_dvd_left hdiv _
    have h4 : 4 ∣ sigmaN n := by
      rcases hone with hd1 | hf1
      · have htwo : 2 ∣ sigmaPE 41 d := by rw [hd1]; decide
        rcases hmoreD hd1 with hc1 | he1 | hf1 | hg1
        · have htwo' : 2 ∣ sigmaPE 37 c := by rw [hc1]; decide
          have hmul : 4 ∣ sigmaPE 41 d * sigmaPE 37 c := mul_dvd_mul htwo htwo'
          have heq : sigmaN n = (sigmaPE 41 d * sigmaPE 37 c) * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 43 e * sigmaPE 53 f * sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
          rw [heq]
          exact dvd_mul_of_dvd_left hmul _
        · have htwo' : 2 ∣ sigmaPE 43 e := by rw [he1]; decide
          have hmul : 4 ∣ sigmaPE 41 d * sigmaPE 43 e := mul_dvd_mul htwo htwo'
          have heq : sigmaN n = (sigmaPE 41 d * sigmaPE 43 e) * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 37 c * sigmaPE 53 f * sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
          rw [heq]
          exact dvd_mul_of_dvd_left hmul _
        · have htwo' : 2 ∣ sigmaPE 53 f := by rw [hf1]; decide
          have hmul : 4 ∣ sigmaPE 41 d * sigmaPE 53 f := mul_dvd_mul htwo htwo'
          have heq : sigmaN n = (sigmaPE 41 d * sigmaPE 53 f) * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 37 c * sigmaPE 43 e * sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
          rw [heq]
          exact dvd_mul_of_dvd_left hmul _
        · have htwo' : 2 ∣ sigmaPE x g := h2x hg1
          have hmul : 4 ∣ sigmaPE 41 d * sigmaPE x g := mul_dvd_mul htwo htwo'
          have heq : sigmaN n = (sigmaPE 41 d * sigmaPE x g) * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 37 c * sigmaPE 43 e * sigmaPE 53 f * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
          rw [heq]
          exact dvd_mul_of_dvd_left hmul _
      · have htwo : 2 ∣ sigmaPE 53 f := by rw [hf1]; decide
        rcases hmoreF hf1 with hc1 | hd1 | he1 | hg1
        · have htwo' : 2 ∣ sigmaPE 37 c := by rw [hc1]; decide
          have hmul : 4 ∣ sigmaPE 53 f * sigmaPE 37 c := mul_dvd_mul htwo htwo'
          have heq : sigmaN n = (sigmaPE 53 f * sigmaPE 37 c) * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 41 d * sigmaPE 43 e * sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
          rw [heq]
          exact dvd_mul_of_dvd_left hmul _
        · have htwo' : 2 ∣ sigmaPE 41 d := by rw [hd1]; decide
          have hmul : 4 ∣ sigmaPE 53 f * sigmaPE 41 d := mul_dvd_mul htwo htwo'
          have heq : sigmaN n = (sigmaPE 53 f * sigmaPE 41 d) * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 37 c * sigmaPE 43 e * sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
          rw [heq]
          exact dvd_mul_of_dvd_left hmul _
        · have htwo' : 2 ∣ sigmaPE 43 e := by rw [he1]; decide
          have hmul : 4 ∣ sigmaPE 53 f * sigmaPE 43 e := mul_dvd_mul htwo htwo'
          have heq : sigmaN n = (sigmaPE 53 f * sigmaPE 43 e) * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 37 c * sigmaPE 41 d * sigmaPE x g * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
          rw [heq]
          exact dvd_mul_of_dvd_left hmul _
        · have htwo' : 2 ∣ sigmaPE x g := h2x hg1
          have hmul : 4 ∣ sigmaPE 53 f * sigmaPE x g := mul_dvd_mul htwo htwo'
          have heq : sigmaN n = (sigmaPE 53 f * sigmaPE x g) * (sigmaPE 3 a * sigmaPE 5 b * sigmaPE 37 c * sigmaPE 41 d * sigmaPE 43 e * sigmaPE y h * sigmaPE z i * sigmaPE w j) := by rw [hσ]; ring
          rw [heq]
          exact dvd_mul_of_dvd_left hmul _
    have hnodd : n % 2 = 1 := by
      have hn2 : ¬ 2 ∣ n := by
        intro hdvd
        obtain ⟨t,ht,eq⟩ := prime_dvd_pp Nat.prime_two hpr hdvd
        simp [l] at ht
        rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      omega
    have h3 : 3 ∣ E := Nat.dvd_sub h3σ
      (dvd_mul_of_dvd_right (dvd_trans (by decide : 3 ∣ B) hBdvd) 2)
    have hmod : E % 4 = 2 := by dsimp [E]; omega
    obtain ⟨S,hS,hs⟩ := small_three E hEpos (by omega) h3 hmod
    have hSn : S ⊆ n.properDivisors := by
      intro t ht
      obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp (hS ht)
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hdvd hBdvd,
        lt_of_lt_of_le hlt (Nat.le_of_dvd hN hBdvd)⟩
    exact hw.2 (pseudoperfect_of_complement hN hAb hSn hs)

private def locked (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma six_pairs {ys : List (ℕ × ℕ)} (len : ys.length = 6) :
    ∃ a b c d e f, ys=[a,b,c,d,e,f] := by
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f,l⟩⟩⟩⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp only [List.length_cons] at len
    have hl : l.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨a,b,c,d,e,f,rfl⟩

private lemma four_pairs {ys : List (ℕ × ℕ)} (len : ys.length = 4) :
    ∃ a b c d, ys=[a,b,c,d] := by
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp only [List.length_cons] at len
    have hl : l.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨a,b,c,d,rfl⟩


end E470Prime53

open E470Prime53
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1
  dsimp only
  intro _ xs ys hslots horder
  rcases hslots with ⟨hxs,hys,hlen⟩
  change List.Forall₂ locked [(3,2,true),(5,2,false),(37,1,false),(41,1,false),(43,1,false),(53,1,false)] xs at hxs
  obtain ⟨u1,u2,u3,u4,u5,u6,rfl⟩ := six_pairs (by simpa using hxs.length_eq.symm)
  obtain ⟨s1,s2,s3,s4,rfl⟩ := four_pairs hlen
  rcases u1 with ⟨p1,a⟩
  rcases u2 with ⟨p2,b⟩
  rcases u3 with ⟨p3,c⟩
  rcases u4 with ⟨p4,d⟩
  rcases u5 with ⟨p5,e⟩
  rcases u6 with ⟨p6,f⟩
  rcases s1 with ⟨x,g⟩
  rcases s2 with ⟨y,h⟩
  rcases s3 with ⟨z,i⟩
  rcases s4 with ⟨w,j⟩
  simp only [List.forall₂_cons] at hxs
  rcases hxs with ⟨H1,H2,H3,H4,H5,H6,_⟩
  rcases H1 with ⟨_,rfl,ha,_⟩
  rcases H2 with ⟨_,rfl,hb,_⟩
  rcases H3 with ⟨_,rfl,hc,_⟩
  rcases H4 with ⟨_,rfl,hd,_⟩
  rcases H5 with ⟨_,rfl,he,_⟩
  rcases H6 with ⟨_,rfl,hf,_⟩
  dsimp only [List.foldr] at hys
  rcases hys with ⟨hx,_,_,_,hg,hxy,_,_,_,hh,hyz,_,_,_,hi,hzw,_,_,_,hj,_⟩
  obtain ⟨hpr,hpw⟩ := horder
  intro hbound hw hdef
  exact close_products a b c d e f x y z w g h i j ha hb hc hd he hf (by omega)
    (by omega) (by omega) (by omega) hg hh hi hj hpr hpw hbound hw hdef