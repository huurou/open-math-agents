import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Tauto

-- Credit: @huurou
-- Wenjie Fang, Searching on the boundary of abundance for odd weird numbers: https://arxiv.org/abs/2207.12906.
-- Proper-divisor interval lemmas adapted from @huurou's proofs #319060 and #323769:
-- https://github.com/lefttosolve2/open-math-agents/pull/319060
-- https://github.com/lefttosolve2/open-math-agents/pull/323769
-- Divisor-sum and product lemmas adapted from @huurou's #324374, which credits @tic-top and @bdolan02:
-- https://github.com/lefttosolve2/open-math-agents/pull/324374
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.lean
-- Four-pair extraction follows @dr-jun, PR #299530 (https://github.com/lefttosolve2/open-math-agents/pull/299530).
-- https://github.com/lefttosolve2/open-math-agents/blob/6a05a3a299bf8292a7f12b46d0f9d7664c216d55/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean

namespace E470Prime47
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

private def B : ℕ := 1062113661
private def U : ℕ := 1039134320
private def baseFactors : List (ℕ × ℕ) := [(3,3),(7,2),(19,1),(29,1),(31,1),(47,1)]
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


private def seed : List ℕ := [1,3,7,9,19,21,27,29]
private def rest : List ℕ := [354037887,151730523,118012629,55900719,50576841,39337543,36624609,34261731,22598163,21675789,18633573,16858947,12208203,11420577,7985817,7532721,7225263,6211191,5619649,5232087,4894533,4069401,3806859,3228309,2661939,2510907,2408421,2070397,1927611,1803249,1744029,1631511,1356467,1268953,1189377,1181439,1140831,1076103,887313,836969,802807,779247,747441,728973,699219,642537,601083,581343,543837,461187,396459,393813,380277,358701,295771,275373,259749,257607,249147,242991,233073,214179,200361,193781,181279,169911,168777,153729,132153,131271,126759,119567,111321,104139,91791,86583,85869,83049,80997,77691,71393,66787,62181,56637,56259,51243,44051,43757,42253,41013,39339,38367,37107,36801,34713,30597,28861,28623,27683,26999,25897,25137,24273,24111,20727,18879,18753,17081,15903,14877,13671,13113,12789,12369,12267,11571,10199,9541,8883,8379,8091,8037,6909,6293,6251,5859,5481,5301,4959,4557,4371,4263,4123,4089,3857,3591,2961,2793,2697,2679,2303,1953,1827,1767,1653,1519,1457,1421,1363,1323,1269,1197,987,931,899,893,837,783,651,609,589,551,513,441,423,399,329,279,261,217,203,189,171,147,141,133,93,87,63,57,49,47,31]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma base_span : SpanCovers B 19 U := by
  have basic : ∀ x ∈ Icc 19 97, x ∈ subsetSums seed := by decide +kernel
  have initial : ∀ x : ℕ, 19 ≤ x → x ≤ 97 →
      ∃ s ⊆ seed.toFinset, ∑ i ∈ s, i = x :=
    fun x hlo hhi => realize_subset seed (by decide) x (basic x (mem_Icc.mpr ⟨hlo,hhi⟩))
  have total : 97 + rest.sum = U := by decide +kernel
  have valid : ∀ d ∈ rest ++ seed, d ∣ B ∧ d < B := by decide +kernel
  intro x hlo hhi
  obtain ⟨s,hs,eq⟩ := extend_interval seed rest 19 97 initial (by decide +kernel)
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
private lemma residues_prime {p : ℕ} (hp : p.Prime) (hb : p ≤ 6324138) :
    Residues p := by
  by_cases h : p ∣ B
  · rw [← pp_base] at h
    obtain ⟨q,hq,hqp⟩ := prime_dvd_pp hp prime_base h
    simp [baseFactors] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> subst p
    · exact residues_seed (ds := [1,7]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (ds := [1,3,9,27]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (p := 19) (ds := [1,3,7,9,21,27,63,189]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (p := 29) (ds := [1,3,7,9,21,27,63,189]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (p := 31) (ds := [1,3,7,9,21,27,63,189]) (by decide) (by decide) (by decide +kernel)
    · exact residues_seed (p := 47) (ds := [1,3,7,9,21,27,63,189]) (by decide) (by decide) (by decide +kernel)
  · intro r hr
    let z := (19/p+1)*p+r
    have hdiv := Nat.div_add_mod 19 p
    have hrem := Nat.mod_lt 19 hp.pos
    have hzl : 19 ≤ z := by dsimp [z]; rw [Nat.add_mul, one_mul, mul_comm (19/p) p]; omega
    have hzu : z ≤ 2*p+400 := by dsimp [z]; rw [Nat.add_mul, one_mul, mul_comm (19/p) p]; omega
    have hU : z ≤ U := by unfold U; omega
    obtain ⟨S,hS,heq⟩ := base_span z hzl hU
    refine ⟨S,hS,fun d hd hpd => h (dvd_trans hpd (Nat.mem_properDivisors.mp (hS hd)).1), ?_, ?_⟩
    · omega
    · rw [heq]
      simp [z, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hr]

private lemma grow {m K p : ℕ} (hm : 0 < m) (hB : B ∣ m) (hK : U ≤ K)
    (span : SpanCovers m 19 K) (hp : p.Prime) (hpmax : p ≤ 6324138) :
    SpanCovers (m*p) 19 (K*p) := by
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
    have hlz : p*19+z ≤ x := by unfold U at hK; omega
    have hql : 19 ≤ q := by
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
    (hpr : ∀ p, p.Prime → p ∣ k → p ≤ 6324138) :
    SpanCovers (B*k) 19 (U*k) := by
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

private def fixedFactors (a b : ℕ) : List (ℕ × ℕ) :=
  [(3,a),(7,b),(19,1),(29,1),(31,1),(47,1)]

private lemma fixed_primes (a b : ℕ) : ∀ x ∈ fixedFactors a b, x.1.Prime := by
  intro x hx
  simp [fixedFactors] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

private lemma fixed_pw (a b : ℕ) : (fixedFactors a b).Pairwise (fun x y => x.1 < y.1) := by
  simp [fixedFactors, List.pairwise_cons]

private lemma fixed_coprime (a b p : ℕ) (hp : p.Prime) (hlo : 53 ≤ p) :
    Nat.Coprime p (pp (fixedFactors a b)) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨x,hx,heq⟩ := prime_dvd_pp hp (fixed_primes a b) hd
  simp [fixedFactors] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private lemma coprime_base (m : ℕ) (hm : m = 7434795627 ∨ m = 22304386881 ∨ m = 52043569389)
    (p : ℕ) (hp : p.Prime) (hlo : 53 ≤ p) : Nat.Coprime p m := by
  rcases hm with rfl|rfl|rfl
  · simpa [show pp (fixedFactors 3 3) = 7434795627 by decide] using fixed_coprime 3 3 p hp hlo
  · simpa [show pp (fixedFactors 4 3) = 22304386881 by decide] using fixed_coprime 4 3 p hp hlo
  · simpa [show pp (fixedFactors 3 4) = 52043569389 by decide] using fixed_coprime 3 4 p hp hlo

private lemma sigma_fixed (a b : ℕ) : sigmaN (pp (fixedFactors a b)) = ps (fixedFactors a b) :=
  sigma_pp _ (fixed_primes a b) (fixed_pw a b)

private lemma sigma_A : sigmaN 7434795627 = 14745600000 := by
  simpa [show pp (fixedFactors 3 3) = 7434795627 by decide,
    show ps (fixedFactors 3 3) = 14745600000 by decide] using sigma_fixed 3 3

private lemma sigma_3A : sigmaN 22304386881 = 44605440000 := by
  simpa [show pp (fixedFactors 4 3) = 22304386881 by decide,
    show ps (fixedFactors 4 3) = 44605440000 by decide] using sigma_fixed 4 3

private lemma sigma_7A : sigmaN 52043569389 = 103256064000 := by
  simpa [show pp (fixedFactors 3 4) = 52043569389 by decide,
    show ps (fixedFactors 3 4) = 103256064000 by decide] using sigma_fixed 3 4

private lemma sigma_newprime {m p : ℕ} (hp : p.Prime) (hcop : p.Coprime m) :
    sigmaN (m*p) = sigmaN m*(p+1) := by
  rw [sigma_mul hcop.symm, sigma_prime hp]

private lemma three_sigma {M x y z : ℕ} (hM : M = 7434795627 ∨ M = 22304386881 ∨ M = 52043569389)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (hx : 53 ≤ x) (hxy : x < y) (hyz : y < z) :
    sigmaN (M*x*y*z) = sigmaN M*(x+1)*(y+1)*(z+1) := by
  have hcx := coprime_base M hM x px hx
  have hcy := (coprime_base M hM y py (by omega)).mul_right
    ((Nat.coprime_primes py px).mpr (by omega))
  have hcz := ((coprime_base M hM z pz (by omega)).mul_right
    ((Nat.coprime_primes pz px).mpr (by omega))).mul_right
    ((Nat.coprime_primes pz py).mpr (by omega))
  rw [sigma_newprime pz hcz, sigma_newprime py hcy, sigma_newprime px hcx]

private lemma four_sigma {M x y z w : ℕ} (hM : M = 7434795627 ∨ M = 22304386881 ∨ M = 52043569389)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 53 ≤ x) (hxy : x < y) (hyz : y < z) (hzw : z < w) :
    sigmaN (M*x*y*z*w) = sigmaN M*(x+1)*(y+1)*(z+1)*(w+1) := by
  have hcw := (((coprime_base M hM w pw (by omega)).mul_right
    ((Nat.coprime_primes pw px).mpr (by omega))).mul_right
    ((Nat.coprime_primes pw py).mpr (by omega))).mul_right
    ((Nat.coprime_primes pw pz).mpr (by omega))
  rw [sigma_newprime pw hcw, three_sigma hM px py pz hx hxy hyz]

private lemma deficiency_bound {M S D n x y z w : ℕ}
    (hM : M = 7434795627 ∨ M = 22304386881 ∨ M = 52043569389)
    (hs : sigmaN M = S) (hDS : D+S = 2*M)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 53 ≤ x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hdvd : M*x*y*z*w ∣ n) (hN : 0 < n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    27*S^3 < D^3*(x*y*z) ∧ 3*S < D*w := by
  have hMp : 0 < M := by rcases hM with rfl|rfl|rfl <;> decide
  have hm : 0 < M*x*y*z := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMp px.pos) py.pos) pz.pos
  have hd : M*x*y*z ∣ n := dvd_trans (dvd_mul_right _ _) hdvd
  have hlt : M*x*y*z < n :=
    lt_of_lt_of_le (lt_mul_of_one_lt_right hm pw.one_lt) (Nat.le_of_dvd hN hdvd)
  have h := deficient_divisor hm hd hlt hdef
  rw [three_sigma hM px py pz hx hxy hyz,hs] at h
  have hminor : x*y*z+(x*y+x*z+y*z) ≤ (x+1)*(y+1)*(z+1) := by
    have he : (x+1)*(y+1)*(z+1) = x*y*z+(x*y+x*z+y*z)+(x+y+z+1) := by ring
    rw [he]
    exact Nat.le_add_right _ _
  have hminor' := Nat.mul_le_mul_left S hminor
  have h' : S*(x*y*z+(x*y+x*z+y*z)) < (D+S)*(x*y*z) := by
    calc
      _ ≤ S*((x+1)*(y+1)*(z+1)) := hminor'
      _ = S*(x+1)*(y+1)*(z+1) := by ring
      _ < 2*(M*x*y*z) := h
      _ = (D+S)*(x*y*z) := by rw [hDS]; ring
  rw [Nat.mul_add S, Nat.add_mul D] at h'
  exact amgm_bound pw.pos (by omega) (by omega) (by omega) (by omega)

private lemma fixed_mod3 {p : ℕ} (hp : p.Prime) (hlo : 53 ≤ p) :
    (p+1) % 3 = 0 ∨ (p+1) % 3 = 2 := by
  have hnot : ¬ 3 ∣ p := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h
    omega
  have hr : p % 3 ≠ 0 := fun h => hnot (Nat.dvd_of_mod_eq_zero h)
  omega

private lemma gap_from_mod {A C : ℕ} (hab : A < C)
    (hA18 : A % 18 = 0) (hC18 : C % 18 = 0)
    (hA27 : A % 27 = 0) (hC27 : C % 27 = 0 ∨ C % 27 = 9) :
    19 ≤ C-A := by
  by_contra! hsmall
  have hdiv : 18 ∣ C-A :=
    Nat.dvd_sub (Nat.dvd_of_mod_eq_zero hC18) (Nat.dvd_of_mod_eq_zero hA18)
  obtain ⟨k,hk⟩ := hdiv
  have hdiff : C-A = 18 := by omega
  have hCeq : C = A+18 := by omega
  have hCmod : C%27=18 := by rw [hCeq,Nat.add_mod,hA27]
  omega

private lemma four_mod3 {x y z w : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 53 ≤ x) (hxy : x < y) (hyz : y < z) (hzw : z < w) :
    ((x+1)*(y+1)*(z+1)*(w+1)) % 3 = 0 ∨
    ((x+1)*(y+1)*(z+1)*(w+1)) % 3 = 1 := by
  have hmod : ((x+1)*(y+1)*(z+1)*(w+1)) % 3 =
      (((((x+1)%3)*((y+1)%3))%3)*((z+1)%3)%3)*((w+1)%3)%3 := by
    rw [Nat.mul_mod ((x+1)*(y+1)*(z+1)) (w+1) 3,
      Nat.mul_mod ((x+1)*(y+1)) (z+1) 3,
      Nat.mul_mod (x+1) (y+1) 3]
  rw [hmod]
  rcases fixed_mod3 px hx with ha|ha <;>
  rcases fixed_mod3 py (by omega) with hb|hb <;>
  rcases fixed_mod3 pz (by omega) with hc|hc <;>
  rcases fixed_mod3 pw (by omega) with hd|hd <;>
  norm_num [ha,hb,hc,hd]

private lemma coeff_mod27 (Q : ℕ) :
    (14745600000*Q)%27 = 9*(Q%3) := by
  calc
    (14745600000*Q)%27 = (9*(1638400000*Q))%(9*3) := by
      have he : 14745600000*Q = 9*(1638400000*Q) := by ring
      rw [← he]
    _ = 9*((1638400000*Q)%3) := Nat.mul_mod_mul_left 9 _ 3
    _ = 9*(Q%3) := by rw [Nat.mul_mod 1638400000 Q 3]; norm_num

private lemma exact_excess {x y z w N S : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 53 ≤ x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hN : 2*N = 14869591254*(x*y*z*w))
    (hS : S = 14745600000*((x+1)*(y+1)*(z+1)*(w+1)))
    (hab : 2*N < S) : 19 ≤ S-2*N := by
  have hA18 : (2*N)%18=0 := by
    rw [hN]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 18 ∣ 14869591254) _)
  have hC18 : S%18=0 := by
    rw [hS]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 18 ∣ 14745600000) _)
  have hA27 : (2*N)%27=0 := by
    rw [hN]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 27 ∣ 14869591254) _)
  have hC27 : S%27=0 ∨ S%27=9 := by
    rw [hS,coeff_mod27]
    rcases four_mod3 px py pz pw hx hxy hyz hzw with h0|h1
    · simp [h0]
    · simp [h1]
  exact gap_from_mod hab hA18 hC18 hA27 hC27

set_option maxHeartbeats 1000000 in
private lemma close_products (a b c d e f x y z w g h i j : ℕ)
    (ha : 3 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (hx : 53 ≤ x) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hg : 0 < g) (hh : 0 < h) (hi : 0 < i) (hj : 0 < j)
    (hpr : ∀ t ∈ [(3,a),(7,b),(19,c),(29,d),(31,e),(47,f),(x,g),(y,h),(z,i),(w,j)], t.1.Prime)
    (hpw : [(3,a),(7,b),(19,c),(29,d),(31,e),(47,f),(x,g),(y,h),(z,i),(w,j)].Pairwise
      (fun x y => x.1 < y.1))
    (hbound : pp [(3,a),(7,b),(19,c),(29,d),(31,e),(47,f),(x,g),(y,h),(z,i),(w,j)] < 10^21)
    (hw : (pp [(3,a),(7,b),(19,c),(29,d),(31,e),(47,f),(x,g),(y,h),(z,i),(w,j)]).Weird)
    (hdef : ∀ d' ∈ (pp [(3,a),(7,b),(19,c),(29,d),(31,e),(47,f),(x,g),(y,h),(z,i),(w,j)]).properDivisors,
      d'.Deficient) : False := by
  let l := [(3,a),(7,b),(19,c),(29,d),(31,e),(47,f),(x,g),(y,h),(z,i),(w,j)]
  let n := pp l
  change ∀ t ∈ l, t.1.Prime at hpr
  change l.Pairwise (fun x y : ℕ×ℕ => x.1 < y.1) at hpw
  change n < 10^21 at hbound
  change n.Weird at hw
  change ∀ d' ∈ n.properDivisors, d'.Deficient at hdef
  have px := hpr (x,g) (by simp [l])
  have py := hpr (y,h) (by simp [l])
  have pz := hpr (z,i) (by simp [l])
  have pw := hpr (w,j) (by simp [l])
  have hN : 0 < n := pp_pos l (fun t ht => (hpr t ht).pos)
  have hAb : 2*n < sigmaN n := two_lt_sigma hN hw
  have hSigma : sigmaN n = ps l := sigma_pp l hpr hpw
  let P := x*y*z
  have hlowxyz : 53^3 ≤ P := by
    dsimp [P]
    calc
      53^3 = 53*53*53 := by norm_num
      _ ≤ x*y*z := Nat.mul_le_mul (Nat.mul_le_mul hx (by omega)) (by omega)
  have hBtail : B*x*y*z*w ∣ n := by
    have hB := pp_dvd_pp (xs := [(3,3),(7,2),(19,1),(29,1),(31,1),(47,1),(x,1),(y,1),(z,1),(w,1)])
      (ys := l) (by simp [l, List.forall₂_cons]; omega)
    have hEq : pp [(3,3),(7,2),(19,1),(29,1),(31,1),(47,1),(x,1),(y,1),(z,1),(w,1)] =
        B*x*y*z*w := by simp [pp,B]; ring
    rw [hEq] at hB
    exact hB
  have hBdvd : B ∣ n := dvd_trans (dvd_trans (dvd_trans (dvd_trans (dvd_mul_right B x)
    (dvd_mul_right _ y)) (dvd_mul_right _ z)) (dvd_mul_right _ w)) hBtail
  have hWmax : w ≤ 6324138 := by
    have hlo := Nat.mul_le_mul_right w (Nat.mul_le_mul_left B hlowxyz)
    have ht := Nat.le_of_dvd hN hBtail
    have hEq : B*P*w = B*x*y*z*w := by dsimp [P]; ring
    rw [hEq] at hlo
    norm_num [B] at hlo ht
    norm_num at hbound
    omega
  have hprimeBound : ∀ p, p.Prime → p ∣ n → p ≤ 6324138 := by
    intro p hp hpn
    obtain ⟨t,ht,eq⟩ := prime_dvd_pp hp hpr hpn
    simp [l] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hE : 19 ≤ sigmaN n-2*n := by
    by_cases hb2 : b = 2
    · have hσ : 19 ∣ sigmaN n := by
        rw [hSigma]
        have hσ7 : 19 ∣ sigmaPE 7 b := by rw [hb2]; decide
        simp only [l, ps_cons, ps_nil, mul_one]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hσ7 _) _
      have hn19 : 19 ∣ n := dvd_trans (by decide : 19 ∣ B) hBdvd
      exact Nat.le_of_dvd (by omega) (Nat.dvd_sub hσ (dvd_mul_of_dvd_right hn19 2))
    · have haDiv : 7434795627*x*y*z*w ∣ n := by
        have hA := pp_dvd_pp (xs := [(3,3),(7,3),(19,1),(29,1),(31,1),(47,1),(x,1),(y,1),(z,1),(w,1)])
          (ys := l) (by simp [l, List.forall₂_cons]; omega)
        have heq : pp [(3,3),(7,3),(19,1),(29,1),(31,1),(47,1),(x,1),(y,1),(z,1),(w,1)] =
            7434795627*x*y*z*w := by simp [pp]; ring
        rwa [heq] at hA
      have hl := deficiency_bound (D := 123991254) (Or.inl rfl) sigma_A (by decide)
        px py pz pw hx hxy hyz hzw haDiv hN hdef
      change 27*14745600000^3 < 123991254^3*P ∧ 3*14745600000 < 123991254*w at hl
      norm_num at hl
      have hP : 45412766 ≤ P := by omega
      have hwlo : 357 ≤ w := by omega
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 7434795627 hP) hwlo
      have hEq : 7434795627*P*w = 7434795627*x*y*z*w := by dsimp [P]; ring
      rw [hEq] at hprod
      norm_num at hprod
      obtain ⟨k,hk⟩ := haDiv
      have hkpos : 0 < k := by
        by_contra! hz
        have hk0 : k = 0 := by omega
        rw [hk0,mul_zero] at hk
        omega
      have hloK := Nat.mul_le_mul_right k hprod
      rw [← hk] at hloK
      norm_num at hbound
      have hkmax : k ≤ 8 := by omega
      have hkdiv : k ∣ n := by rw [hk]; exact dvd_mul_left k _
      have hno (p : ℕ) (hp : p.Prime) (hsmall : p = 2 ∨ p = 5) : ¬ p ∣ k := by
        intro hpk
        obtain ⟨t,ht,eq⟩ := prime_dvd_pp hp hpr (dvd_trans hpk hkdiv)
        simp [l] at ht
        rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      have h2 := hno 2 (by decide) (Or.inl rfl)
      have h5 := hno 5 (by decide) (Or.inr rfl)
      have hkcase : k = 1 ∨ 3 ∣ k ∨ 7 ∣ k := by
        interval_cases k <;> norm_num at h2 <;> norm_num at h5 <;> norm_num
      rcases hkcase with h1|h3|h7
      · rw [h1,mul_one] at hk
        have hn_exact : 2*n = 14869591254*(x*y*z*w) := by rw [hk]; ring
        have hs_exact : sigmaN n = 14745600000*((x+1)*(y+1)*(z+1)*(w+1)) := calc
          sigmaN n = sigmaN (7434795627*x*y*z*w) := congrArg sigmaN hk
          _ = sigmaN 7434795627*(x+1)*(y+1)*(z+1)*(w+1) :=
            four_sigma (M := 7434795627) (Or.inl rfl) px py pz pw hx hxy hyz hzw
          _ = _ := by rw [sigma_A]; ring
        exact exact_excess px py pz pw hx hxy hyz hzw hn_exact hs_exact hAb
      · exfalso
        have hdiv : 22304386881*x*y*z*w ∣ n := by
          have heq : 22304386881*x*y*z*w = (7434795627*x*y*z*w)*3 := by ring
          rw [heq,hk]
          exact mul_dvd_mul_left _ h3
        have hl := deficiency_bound (D := 3333762) (Or.inr (Or.inl rfl)) sigma_3A (by decide)
          px py pz pw hx hxy hyz hzw hdiv hN hdef
        change 27*44605440000^3 < 3333762^3*P ∧ 3*44605440000 < 3333762*w at hl
        norm_num at hl
        have hP : 64673069145273 ≤ P := by omega
        have hwlo : 40140 ≤ w := by omega
        have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 22304386881 hP) hwlo
        have hEq : 22304386881*P*w = 22304386881*x*y*z*w := by dsimp [P]; ring
        rw [hEq] at hprod
        have hnd := Nat.le_of_dvd hN hdiv
        norm_num at hprod
        omega
      · exfalso
        have hdiv : 52043569389*x*y*z*w ∣ n := by
          have heq : 52043569389*x*y*z*w = (7434795627*x*y*z*w)*7 := by ring
          rw [heq,hk]
          exact mul_dvd_mul_left _ h7
        have hl := deficiency_bound (D := 831074778) (Or.inr (Or.inr rfl)) sigma_7A (by decide)
          px py pz pw hx hxy hyz hzw hdiv hN hdef
        change 27*103256064000^3 < 831074778^3*P ∧ 3*103256064000 < 831074778*w at hl
        norm_num at hl
        have hP : 51783352 ≤ P := by omega
        have hwlo : 373 ≤ w := by omega
        have hprod := Nat.mul_le_mul (Nat.mul_le_mul_left 52043569389 hP) hwlo
        have hEq : 52043569389*P*w = 52043569389*x*y*z*w := by dsimp [P]; ring
        rw [hEq] at hprod
        have hnd := Nat.le_of_dvd hN hdiv
        norm_num at hprod
        omega
  let pre := [(3,a),(7,b),(19,c),(29,d),(31,e),(47,f),(x,g),(y,h),(z,i)]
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
  have hEupper : sigmaN n-2*n < n/2 := by
    rw [hsplit] at hdef ⊢
    exact upper_excess hv pw (by omega) hcop hj hdef
  obtain ⟨k,hk⟩ := hBdvd
  have hkpos : 0 < k := by
        by_contra! hz
        have hk0 : k = 0 := by omega
        rw [hk0,mul_zero] at hk
        omega
  have hprk : ∀ p, p.Prime → p ∣ k → p ≤ 6324138 := fun p hp hd =>
    hprimeBound p hp (by rw [hk]; exact dvd_mul_of_dvd_right hd B)
  have hspan := cover_product k hkpos hprk
  have hU : n/2 ≤ U*k := by
    have hsmall : B ≤ 2*U := by decide
    have hle := Nat.mul_le_mul_right k hsmall
    rw [← hk] at hle
    rw [mul_assoc] at hle
    omega
  obtain ⟨T,hT,heq⟩ := hspan (sigmaN n-2*n) hE (by omega)
  rw [← hk] at hT
  exact hw.2 (pseudoperfect_of_complement hN hAb hT heq)

private def locked (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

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

end E470Prime47

open E470Prime47
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2
  dsimp only
  intro xs ys hslots horder
  rcases hslots with ⟨hxs,hys,hlen⟩
  change List.Forall₂ locked [(3,3,false),(7,2,false),(19,1,false),(29,1,false),(31,1,false),(47,1,false)] xs at hxs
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
  exact close_products a b c d e f x y z w g h i j ha hb hc hd he hf hx
    (by omega) (by omega) (by omega) hg hh hi hj hpr hpw hbound hw hdef
