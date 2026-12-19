import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Tauto

-- Credit: @huurou
-- Interval and divisor-sum methods adapted from https://github.com/lefttosolve2/open-math-agents/pull/319060
-- Wenjie Fang, Searching on the boundary of abundance for odd weird numbers: https://arxiv.org/abs/2207.12906

namespace E470Prefix
def locked (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a05a3a299bf8292a7f12b46d0f9d7664c216d55/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean
lemma four_pairs {ys : List (ℕ × ℕ)} (len : ys.length = 4) :
    ∃ a b c d, ys = [a, b, c, d] := by
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp only [List.length_cons] at len
    have hl : l.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨a, b, c, d, rfl⟩


lemma five_pairs {ys : List (ℕ × ℕ)} (len : ys.length = 5) :
    ∃ a b c d e, ys = [a, b, c, d, e] := by
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp at len
  · simp only [List.length_cons] at len
    have hl : l.length = 0 := by omega
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact ⟨a,b,c,d,e,rfl⟩

lemma lowerPow {p e : ℕ} (hlo : 1813 ≤ p) (he : 0 < e) : 1813 ≤ p ^ e := by
  exact hlo.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right (by omega) he))

lemma lowerSquared {p e : ℕ} (hlo : 1813 ≤ p) (he : 2 ≤ e) : 1813 ^ 2 ≤ p ^ e := by
  exact (Nat.pow_le_pow_left hlo 2).trans (Nat.pow_le_pow_right (by omega) he)


lemma exponents_one (t : ℕ) (a b c d : ℕ × ℕ)
    (ht : 1 ≤ t)
    (ha : 1813 ≤ a.1) (hb : 1813 ≤ b.1) (hc : 1813 ≤ c.1) (hd : 1813 ≤ d.1)
    (ea : 0 < a.2) (eb : 0 < b.2) (ec : 0 < c.2) (ed : 0 < d.2)
    (hbound : 1155 * 1811 ^ t * a.1 ^ a.2 * b.1 ^ b.2 * c.1 ^ c.2 * d.1 ^ d.2 < 10 ^ 21) :
    t = 1 ∧ a.2 = 1 ∧ b.2 = 1 ∧ c.2 = 1 ∧ d.2 = 1 := by
  have lpre : 2091705 ≤ 1155 * 1811 ^ t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 1811) ht
    exact Nat.mul_le_mul_left 1155 h
  have la := lowerPow ha ea
  have lb := lowerPow hb eb
  have lc := lowerPow hc ec
  have ld := lowerPow hd ed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 1811) (by omega : 2 ≤ t)
    have hp' := Nat.mul_le_mul_left 1155 hp
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hp' la) lb) lc) ld
    norm_num at hmul hbound
    omega
  · by_contra h
    have la2 := lowerSquared ha (by omega : 2 ≤ a.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul lpre la2) lb) lc) ld
    norm_num at hmul hbound
    omega
  · by_contra h
    have lb2 := lowerSquared hb (by omega : 2 ≤ b.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul lpre la) lb2) lc) ld
    norm_num at hmul hbound
    omega
  · by_contra h
    have lc2 := lowerSquared hc (by omega : 2 ≤ c.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul lpre la) lb) lc2) ld
    norm_num at hmul hbound
    omega
  · by_contra h
    have ld2 := lowerSquared hd (by omega : 2 ≤ d.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul lpre la) lb) lc) ld2
    norm_num at hmul hbound
    omega


theorem extract (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ locked [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1811,1,false)] xs)
    (hy : (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 1813))
    (len : ys.length = 4)
    (hbound : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (xs ++ ys)).prod < 10 ^ 21) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      1813 ≤ a ∧ a + 2 ≤ b ∧ b + 2 ≤ c ∧ c + 2 ≤ d ∧
      (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (xs ++ ys)).prod =
        2091705 * a * b * c * d := by
  obtain ⟨a, b, c, d, rfl⟩ := four_pairs len
  obtain ⟨s1,s2,s3,s4,s5,rfl⟩ := five_pairs (by simpa using hx.length_eq.symm)
  dsimp only [List.foldr] at hy
  rcases hy with ⟨ha, _, pa, _, ea, hab, _, pb, _, eb,
    hbc, _, pc, _, ec, hcd, _, pd, _, ed, _⟩
  simp only [List.forall₂_cons] at hx
  rcases hx with ⟨h1,h2,h3,h4,h5,_⟩
  have s1eq : s1 = (3,1) := Prod.ext h1.2.1.symm (h1.2.2.2 rfl).symm
  have s2eq : s2 = (5,1) := Prod.ext h2.2.1.symm (h2.2.2.2 rfl).symm
  have s3eq : s3 = (7,1) := Prod.ext h3.2.1.symm (h3.2.2.2 rfl).symm
  have s4eq : s4 = (11,1) := Prod.ext h4.2.1.symm (h4.2.2.2 rfl).symm
  have s5eq : s5.1 = 1811 := h5.2.1.symm
  have h5exp : 1 ≤ s5.2 := h5.2.2.1
  subst s1 s2 s3 s4
  have hn_eq : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      ([(3,1),(5,1),(7,1),(11,1),s5] ++ [a,b,c,d])).prod =
      1155 * 1811 ^ s5.2 * a.1 ^ a.2 * b.1 ^ b.2 * c.1 ^ c.2 * d.1 ^ d.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, s5eq, pow_one]
    ring
  rw [hn_eq] at hbound
  obtain ⟨et,ea1,eb1,ec1,ed1⟩ := exponents_one s5.2 a b c d h5exp
    ha (by omega) (by omega) (by omega) ea eb ec ed hbound
  refine ⟨a.1,b.1,c.1,d.1,pa,pb,pc,pd,ha,hab,hbc,hcd,?_⟩
  rw [hn_eq, et, ea1, eb1, ec1, ed1]
  norm_num
end E470Prefix

namespace E470Prefix
open ArithmeticFunction
lemma coprime_fixed {p : ℕ} (hp : p.Prime) (hlo : 1813 ≤ p) :
    p.Coprime 2091705 := by
  have part (k : ℕ) (hk : 0 < k) (hle : k ≤ 1811) : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have := Nat.le_of_dvd hk dv
    omega
  rw [show (2091705 : ℕ) = 3 * (5 * (7 * (11 * 1811))) by norm_num]
  repeat' first | apply Nat.Coprime.mul_right | exact part _ (by decide) (by decide)

theorem coprime_chain {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ha0 : 1813 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    a.Coprime 2091705 ∧ b.Coprime (2091705 * a) ∧
      c.Coprime (2091705 * a * b) ∧ d.Coprime (2091705 * a * b * c) := by
  have ca := coprime_fixed ha ha0
  have cb := coprime_fixed hb (by omega)
  have cc := coprime_fixed hc (by omega)
  have cd := coprime_fixed hd (by omega)
  have hba := (Nat.coprime_primes hb ha).mpr (by omega)
  have hca := (Nat.coprime_primes hc ha).mpr (by omega)
  have hcb := (Nat.coprime_primes hc hb).mpr (by omega)
  have hda := (Nat.coprime_primes hd ha).mpr (by omega)
  have hdb := (Nat.coprime_primes hd hb).mpr (by omega)
  have hdc := (Nat.coprime_primes hd hc).mpr (by omega)
  exact ⟨ca, cb.mul_right hba, (cc.mul_right hca).mul_right hcb,
    ((cd.mul_right hda).mul_right hdb).mul_right hdc⟩


lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  norm_num [Finset.sum_range_succ] at this
  simpa [add_comm] using this

lemma sigma_fixed : sigma 1 2091705 = 4174848 := by
  rw [show (2091705 : ℕ) = 3 * 5 * 7 * 11 * 1811 by norm_num]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : (3*5*7*11 : ℕ).Coprime 1811),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3*5*7 : ℕ).Coprime 11),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3*5 : ℕ).Coprime 7),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3 : ℕ).Coprime 5),
    sigma_prime (by decide : Nat.Prime 3), sigma_prime (by decide : Nat.Prime 5),
    sigma_prime (by decide : Nat.Prime 7), sigma_prime (by decide : Nat.Prime 11),
    sigma_prime (by norm_num : Nat.Prime 1811)]
  norm_num
theorem sigma_chain {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ca : a.Coprime 2091705) (cb : b.Coprime (2091705 * a))
    (cc : c.Coprime (2091705 * a * b)) (cd : d.Coprime (2091705 * a * b * c)) :
    sigma 1 (2091705 * a * b * c * d) =
      4174848 * (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime cd.symm,
      isMultiplicative_sigma.map_mul_of_coprime cc.symm,
      isMultiplicative_sigma.map_mul_of_coprime cb.symm,
      isMultiplicative_sigma.map_mul_of_coprime ca.symm, sigma_fixed,
      sigma_prime ha, sigma_prime hb, sigma_prime hc, sigma_prime hd]

lemma abundant_sigma {n : ℕ} (weird : n.Weird) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp weird.1

theorem weird_excess_not_sum {n : ℕ} (weird : n.Weird)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors)
    (hTe : ∑ i ∈ T, i = sigma 1 n - 2 * n) : False := by
  have hab := abundant_sigma weird
  have hsum_prop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← sigma_one_apply] at hsum_prop
  apply weird.2
  refine ⟨weird.1.pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun i : ℕ => i) hT
  omega

end E470Prefix



namespace E470Cover
open Finset ArithmeticFunction

def SpanCovers (m L U : ℕ) : Prop :=
  ∀ x : ℕ, L ≤ x → x ≤ U → ∃ s ⊆ m.properDivisors, ∑ i ∈ s, i = x

private def first : List ℕ := [1,3,5,7]
private def smallRest : List ℕ := [385,231,165,105,77,55,35,33,21,15,11]
private def core : List ℕ := smallRest ++ first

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

private lemma span_core : ∀ x : ℕ, 3 ≤ x → x ≤ 1146 →
    ∃ s ⊆ core.toFinset, ∑ i ∈ s, i = x := by
  have basic : ∀ x ∈ Icc 3 13, x ∈ subsetSums first := by decide +kernel
  have seed : ∀ x : ℕ, 3 ≤ x → x ≤ 13 →
      ∃ s ⊆ first.toFinset, ∑ i ∈ s, i = x :=
    fun x hlo hhi => realize_subset first (by decide) x (basic x (mem_Icc.mpr ⟨hlo,hhi⟩))
  have total : 13 + smallRest.sum = 1146 := by decide +kernel
  intro x hlo hhi
  exact extend_interval first smallRest 3 13 seed (by decide) (by decide) (by decide) x hlo (by omega)

private def fixedSeed : List ℕ := [1811,1155] ++ core
private def seedList (a : ℕ) : List ℕ := a :: fixedSeed

set_option maxRecDepth 2048 in
private lemma central_seed (a : ℕ) (ha : 1823 ≤ a) (hmax : a ≤ 2000) :
    ∀ x : ℕ, 1158 ≤ x → x ≤ a+2957 →
      ∃ s ⊆ (seedList a).toFinset, ∑ i ∈ s, i = x := by
  intro x hlo hhi
  have shifted (T : Finset ℕ) (ht : T ⊆ ({a,1811,1155} : Finset ℕ))
      (lo : 3 ≤ x - ∑ i ∈ T, i) (hi : x - ∑ i ∈ T, i ≤ 1146)
      (hle : ∑ i ∈ T, i ≤ x) :
      ∃ s ⊆ (seedList a).toFinset, ∑ i ∈ s, i = x := by
    obtain ⟨S,hS,eqS⟩ := span_core (x-∑ i ∈ T, i) lo hi
    have dis : Disjoint S T := by
      refine disjoint_left.mpr fun j hj hj' => ?_
      have hsmall : j ≤ 385 := (show ∀ k ∈ core.toFinset, k ≤ 385 by decide +kernel) j (hS hj)
      have htj := ht hj'
      simp only [mem_insert, mem_singleton] at htj
      omega
    refine ⟨S∪T, ?_, ?_⟩
    · intro j hj
      rcases mem_union.mp hj with hj|hj
      · have := List.mem_toFinset.mp (hS hj)
        simpa [seedList,fixedSeed,List.mem_append, this]
      · have := ht hj
        simp only [mem_insert, mem_singleton] at this
        simp only [seedList,fixedSeed,List.mem_toFinset,List.mem_cons,List.cons_append]
        tauto
    · rw [sum_union dis,eqS]
      omega
  by_cases h1 : x ≤ 2301
  · exact shifted {1155} (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
  by_cases h2 : x ≤ 2957
  · exact shifted {1811} (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
  by_cases h3 : x ≤ a+1146
  · exact shifted {a} (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
  by_cases h4 : x ≤ 4112
  · exact shifted {1811,1155} (by simp) (by norm_num; omega) (by norm_num; omega) (by norm_num; omega)
  by_cases h5 : x ≤ a+2301
  · have hne : a ≠ 1155 := by omega
    have hsum : ∑ i ∈ ({a,1155} : Finset ℕ), i = a+1155 := Finset.sum_pair hne
    exact shifted {a,1155} (by simp) (by rw [hsum]; omega) (by rw [hsum]; omega) (by rw [hsum]; omega)
  · have hne : a ≠ 1811 := by omega
    have hsum : ∑ i ∈ ({a,1811} : Finset ℕ), i = a+1811 := Finset.sum_pair hne
    exact shifted {a,1811} (by simp) (by rw [hsum]; omega) (by rw [hsum]; omega) (by rw [hsum]; omega)

private def fixedRest : List ℕ :=
  [697235,418341,298815,190155,139447,99605,63385,59763,38031,27165,19921,12677,9055,5433]

private def scaledConsts : List ℕ := fixedRest ++ [1811,1155] ++
  [385,231,165,105,77,55,35,33,21,15,11,7,5,3]

private def remainder (a b : ℕ) : List ℕ :=
  scaledConsts.map (a*·) ++ [385*b] ++ fixedRest ++ [b]

private lemma fixed_valid : ∀ x ∈ fixedRest ++ fixedSeed, x ∣ 2091705 ∧ x < 2091705 := by
  decide +kernel

private lemma scaled_valid : ∀ x ∈ scaledConsts, x ∣ 2091705 ∧ 3 ≤ x ∧ x < 2091705 := by
  decide +kernel

private lemma remainder_nd (a b : ℕ) (pa : a.Prime) (pb : b.Prime)
    (ca : a.Coprime 2091705) (cb : b.Coprime 2091705) (hab : a < b) :
    (remainder a b ++ seedList a).Nodup := by
  have hfixed : (fixedRest ++ fixedSeed).Nodup := by decide +kernel
  have no_a : a ∉ fixedRest ++ fixedSeed := fun ha =>
    pa.coprime_iff_not_dvd.mp ca (fixed_valid a ha).1
  have no_b : b ∉ fixedRest ++ fixedSeed := fun hb =>
    pb.coprime_iff_not_dvd.mp cb (fixed_valid b hb).1
  have hmemb (x : ℕ) : x ∈ fixedRest ++ b :: a :: fixedSeed →
      x ∈ fixedRest ++ fixedSeed ∨ x = b ∨ x = a := by
    simp only [List.mem_append,List.mem_cons]
    tauto
  have htail0 : (fixedRest ++ b :: a :: fixedSeed).Nodup := by
    have hperm : (fixedRest ++ b :: a :: fixedSeed).Perm
        ([b,a] ++ (fixedRest ++ fixedSeed)) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        (List.perm_append_comm (l₁ := fixedRest) (l₂ := [b,a])).append_right fixedSeed
    exact hperm.nodup_iff.mpr (List.Nodup.cons (by simp [no_b,show b ≠ a by omega])
      (List.Nodup.cons no_a hfixed))
  have htail : (385*b :: (fixedRest ++ b :: a :: fixedSeed)).Nodup := by
    refine List.Nodup.cons (fun hm => ?_) htail0
    rcases hmemb _ hm with hf | he | he
    · exact pb.coprime_iff_not_dvd.mp cb (dvd_trans (dvd_mul_left _ _) (fixed_valid _ hf).1)
    · have := pb.pos
      omega
    · have := pb.pos
      omega
  have hinj : Function.Injective (fun i : ℕ => a*i) :=
    fun _ _ hh => Nat.eq_of_mul_eq_mul_left pa.pos hh
  simp only [remainder,seedList,List.append_assoc,List.singleton_append]
  refine List.nodup_append.mpr ⟨List.Nodup.map hinj (by decide +kernel), htail, ?_⟩
  intro x hx y hy hxy
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have div : a ∣ y := hxy ▸ dvd_mul_right a z
  rcases List.mem_cons.mp hy with rfl | hy
  · rcases pa.dvd_mul.mp div with h | h
    · have hle := Nat.le_of_dvd (by decide : 0 < 385) h
      have hgt : 385 < a := by
        by_contra hh
        have hpart : a ∣ 2091705 := dvd_trans h (by decide : 385 ∣ 2091705)
        exact pa.coprime_iff_not_dvd.mp ca hpart
      omega
    · exact (Nat.dvd_prime pb).mp h |>.elim (fun h => pa.ne_one h) (fun h => by omega)
  rcases hmemb y hy with hf | hbEq | haEq
  · exact pa.coprime_iff_not_dvd.mp ca (dvd_trans div (fixed_valid y hf).1)
  · rw [hbEq] at div
    exact (Nat.dvd_prime pb).mp div |>.elim (fun h => pa.ne_one h) (fun h => by omega)
  · have hz3 := (scaled_valid z hz).2.1
    have heq : a*z = a*1 := by simpa using hxy.trans haEq
    have := hinj heq
    omega

private lemma remainder_valid (a b : ℕ) (pa : a.Prime) (pb : b.Prime)
    (x : ℕ) (hx : x ∈ remainder a b ++ seedList a) :
    x ∣ 2091705*a*b ∧ x < 2091705*a*b := by
  simp only [remainder,seedList,List.append_assoc,List.singleton_append,List.mem_append,List.mem_cons] at hx
  have ha := pa.pos
  have hb := pb.pos
  rcases hx with hx | (rfl|hx) | rfl | rfl | hx
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have ⟨hzD,_,hzL⟩ := scaled_valid z hz
    constructor
    · exact dvd_mul_of_dvd_left (by simpa [mul_comm] using Nat.mul_dvd_mul_left a hzD) _
    · have h := Nat.mul_lt_mul_of_pos_left hzL ha
      exact h.trans_le (by simpa [mul_comm] using Nat.le_mul_of_pos_right (2091705*a) hb)
  · exact ⟨Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left (by decide : 385 ∣ 2091705) a) b, by nlinarith⟩
  · have hv := fixed_valid x (List.mem_append_left _ hx)
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv.1 a) b,
      hv.2.trans_le ((Nat.le_mul_of_pos_right _ ha).trans (Nat.le_mul_of_pos_right _ hb))⟩
  · exact ⟨dvd_mul_left _ _, by nlinarith⟩
  · exact ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) b, by nlinarith⟩
  · have hv := fixed_valid x (List.mem_append_right _ hx)
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv.1 a) b,
      hv.2.trans_le ((Nat.le_mul_of_pos_right _ ha).trans (Nat.le_mul_of_pos_right _ hb))⟩

set_option maxHeartbeats 1000000 in
private lemma base_span (a b : ℕ) (pa : a.Prime) (pb : b.Prime)
    (ca : a.Coprime 2091705) (cb : b.Coprime 2091705) (hab : a < b)
    (ha : 1823 ≤ a) (haU : a ≤ 2000) (hbU : b ≤ 2500) :
    SpanCovers (2091705*a*b) 1158 (2000000*a) := by
  have ok : fits (a+2957+1-1158) (remainder a b) = true := by
    simp [remainder,scaledConsts,fixedRest,fits,List.sum_cons]
    omega
  have hsize : 2000000*a ≤ a+2957+(remainder a b).sum := by
    simp [remainder,scaledConsts,fixedRest,List.sum_cons]
    omega
  intro x hlo hhi
  obtain ⟨s,hs,hsum⟩ := extend_interval (seedList a) (remainder a b) 1158 (a+2957)
    (central_seed a ha haU) (remainder_nd a b pa pb ca cb hab) ok (by omega) x hlo (hhi.trans hsize)
  exact ⟨s, fun i hi => Nat.mem_properDivisors.mpr
    (remainder_valid a b pa pb i (List.mem_toFinset.mp (hs hi))), hsum⟩


private lemma extend_span {m L U p : ℕ} (h : SpanCovers m L U) (_hm : 0 < m)
    (cp : p.Coprime m) (hp : p.Prime) (hpU : L + p ≤ U) :
    SpanCovers (m * p) ((p + 1) * L) ((p + 1) * U) := by
  intro x hx hx'
  have hLU : L ≤ U := by omega
  let z := min U ((x - L) / p)
  have hpxL : (p + 1) * L = p * L + L := by ring
  have hLpx : L * p + L ≤ x := (show L * p + L = (p + 1) * L by ring) ▸ hx
  have hz_lo : L ≤ z := le_min hLU ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
  have hz_hi : z ≤ U := min_le_left _ _
  have hpz_le : p * z ≤ x - L := by
    have hz_div : z ≤ (x - L) / p := min_le_right _ _
    have hzp := (Nat.le_div_iff_mul_le hp.pos).mp hz_div
    simpa [mul_comm z p] using hzp
  let y := x - p * z
  have hy_lo : L ≤ y := by unfold y; omega
  have hy_hi : y ≤ U := by
    unfold y z
    rcases le_total U ((x - L) / p) with hz | hz
    · rw [min_eq_left hz]
      have hpu : (p + 1) * U = p * U + U := by ring
      omega
    · rw [min_eq_right hz]
      have hd := Nat.div_add_mod (x - L) p
      have hmod := Nat.mod_lt (x - L) hp.pos
      have hLx : L ≤ x := le_trans (Nat.le_add_left L (p * L)) (hpxL ▸ hx)
      omega
  obtain ⟨A, hA, sumA⟩ := h y hy_lo hy_hi
  obtain ⟨B, hB, sumB⟩ := h z hz_lo hz_hi
  have dm : ∀ i ∈ A, i ∣ m := fun i hi => (Nat.mem_properDivisors.mp (hA hi)).1
  have dis : Disjoint A (B.image (fun i => p * i)) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi'
    exact hp.coprime_iff_not_dvd.mp cp (dvd_trans (dvd_mul_right p j) (dm _ hi))
  refine ⟨A ∪ B.image (fun i => p * i), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨d, lt⟩ := Nat.mem_properDivisors.mp (hA hi)
      exact ⟨dvd_mul_of_dvd_left d p, lt_of_lt_of_le lt (Nat.le_mul_of_pos_right m hp.pos)⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨d, lt⟩ := Nat.mem_properDivisors.mp (hB hj)
      rw [mul_comm m p]
      exact ⟨mul_dvd_mul_left p d, Nat.mul_lt_mul_of_pos_left lt hp.pos⟩
  · have inj : Function.Injective (fun i : ℕ => p * i) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    rw [sum_union dis, sumA, sum_image inj.injOn, ← Finset.mul_sum, sumB]
    unfold y
    omega

private lemma span_mono_dvd {m n L U : ℕ} (h : SpanCovers m L U) (hdvd : m ∣ n) (hlt : m < n) :
    SpanCovers n L U := by
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := h x lo hi
  refine ⟨s, fun d hd => ?_, eq⟩
  obtain ⟨dm, lm⟩ := Nat.mem_properDivisors.mp (hs hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans dm hdvd, lt_trans lm hlt⟩

private lemma extend_from1158 {m U p : ℕ} (h : SpanCovers m 1158 U) (hm : 0 < m)
    (cp : p.Coprime m) (hp : p.Prime) (hU : 1158 * (p + 1) ≤ U) :
    SpanCovers (m * p) 1158 (U * (p + 1)) := by
  intro x hlo hhi
  by_cases hx : x ≤ U
  · exact span_mono_dvd h ⟨p, rfl⟩ (lt_mul_of_one_lt_right hm hp.one_lt) x hlo hx
  · have hext := extend_span h hm cp hp (by omega : 1158 + p ≤ U)
    exact hext x (by omega) (by simpa [mul_comm] using hhi)


end E470Cover

namespace E470Bounds

lemma scaled_prod (a b c d A B C D : ℕ)
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hd : D ≤ d) :
    A*B*C*D*((a+1)*(b+1)*(c+1)*(d+1)) ≤
      (A+1)*(B+1)*(C+1)*(D+1)*(a*b*c*d) := by
  have factor (x k : ℕ) (hx : k ≤ x) : k*(x+1) ≤ (k+1)*x := by
    nlinarith
  calc
    _ = (A*(a+1))*(B*(b+1))*(C*(c+1))*(D*(d+1)) := by ring
    _ ≤ ((A+1)*a)*((B+1)*b)*((C+1)*c)*((D+1)*d) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (factor a A ha)
        (factor b B hb)) (factor c C hc)) (factor d D hd)
    _ = _ := by ring

lemma scaled_abundance (P Q X Y : ℕ) (hX : 0 < X)
    (hc : 4174848*Y ≤ 4183410*X)
    (hprod : X*P ≤ Y*Q)
    (habund : 4183410*Q < 4174848*P) : False := by
  have hle : X*(4174848*P) ≤ X*(4183410*Q) := by
    calc
      _ = 4174848*(X*P) := by ring
      _ ≤ 4174848*(Y*Q) := Nat.mul_le_mul_left _ hprod
      _ = (4174848*Y)*Q := by ring
      _ ≤ (4183410*X)*Q := Nat.mul_le_mul_right _ hc
      _ = _ := by ring
  exact not_lt_of_ge hle (Nat.mul_lt_mul_of_pos_left habund hX)

lemma first_bound (a b c d : ℕ) (ha : 1813 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (habund : 4183410*(a*b*c*d) < 4174848*((a+1)*(b+1)*(c+1)*(d+1))) : a ≤ 2000 := by
  by_contra h
  have hp := scaled_prod a b c d 2000 2000 2000 2000
    (by omega) (by omega) (by omega) (by omega)
  exact scaled_abundance _ _ _ _ (by decide) (by decide) hp habund

lemma second_bound (a b c d : ℕ) (ha : 1813 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (habund : 4183410*(a*b*c*d) < 4174848*((a+1)*(b+1)*(c+1)*(d+1))) : b ≤ 2500 := by
  by_contra h
  have hp := scaled_prod a b c d 1813 2500 2500 2500
    ha (by omega) (by omega) (by omega)
  exact scaled_abundance _ _ _ _ (by decide) (by decide) hp habund

lemma upper_excess (a b c d : ℕ) (ha : 1813 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    4174848*(a+1)*(b+1)*(c+1)*(d+1) - 2*(2091705*a*b*c*d)
      ≤ 700*(a+1)*(b+1)*(c+1)*(d+1) := by
  let P := (a+1)*(b+1)*(c+1)*(d+1)
  let Q := a*b*c*d
  have hp := scaled_prod a b c d 1813 1813 1813 1813 ha (by omega) (by omega) (by omega)
  change 1813*1813*1813*1813*P ≤ (1813+1)*(1813+1)*(1813+1)*(1813+1)*Q at hp
  have hs : 1814^4*(4174148*P) ≤ 1814^4*(4183410*Q) := by
    calc
      _ = (1814^4*4174148)*P := by ring
      _ ≤ (4183410*1813^4)*P := Nat.mul_le_mul_right _ (by decide)
      _ = 4183410*(1813*1813*1813*1813*P) := by ring
      _ ≤ 4183410*((1813+1)*(1813+1)*(1813+1)*(1813+1)*Q) := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  norm_num at hs
  have h : 4174148*P ≤ 4183410*Q := by omega
  rw [show 4174848*(a+1)*(b+1)*(c+1)*(d+1) = 4174848*P by dsimp [P]; ring,
      show 2*(2091705*a*b*c*d) = 4183410*Q by dsimp [Q]; ring,
      show 700*(a+1)*(b+1)*(c+1)*(d+1) = 700*P by dsimp [P]; ring]
  omega

lemma coef (a b : ℕ) (ha : 1823 ≤ a) (hb : b ≤ 2500) :
    700*(a+1)*(b+1) ≤ 2000000*a := by
  calc
    _ ≤ 700*(a+1)*2501 := Nat.mul_le_mul_left _ (by omega)
    _ = 1750700*(a+1) := by ring
    _ ≤ _ := by omega

private lemma odd_twice_not_dvd (n : ℕ) (h : Odd n) : ¬ 4 ∣ 2*n := by
  obtain ⟨k,hk⟩ := h
  rintro ⟨j,hj⟩
  omega

private lemma gap_arithmetic (S T : ℕ) (habund : T < S)
    (hs6 : 6 ∣ S) (ht6 : 6 ∣ T) (hs4 : 4 ∣ S) (ht4 : ¬4 ∣ T) :
    3 ≤ S-T ∧ (S-T ≤ 1146 ∨ 1158 ≤ S-T) := by
  let E := S-T
  change 3 ≤ E ∧ (E ≤ 1146 ∨ 1158 ≤ E)
  have hE : E+T=S := Nat.sub_add_cancel habund.le
  have h6 : 6 ∣ E := Nat.dvd_sub hs6 ht6
  have hE4 : ¬ 4 ∣ E := by
    intro h
    apply ht4
    have heq : T = S-E := by omega
    rw [heq]
    exact Nat.dvd_sub hs4 h
  obtain ⟨k,hk⟩ := h6
  refine ⟨by omega, ?_⟩
  by_contra h
  have he : E=1152 := by omega
  rw [he] at hE4
  exact hE4 ⟨288, rfl⟩

lemma excess_small_gap (a b c d : ℕ) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 1813 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (habund : 2*(2091705*a*b*c*d) < 4174848*(a+1)*(b+1)*(c+1)*(d+1)) :
    let E := 4174848*(a+1)*(b+1)*(c+1)*(d+1) - 2*(2091705*a*b*c*d)
    3 ≤ E ∧ (E ≤ 1146 ∨ 1158 ≤ E) := by
  let S := 4174848*(a+1)*(b+1)*(c+1)*(d+1)
  let T := 2*(2091705*a*b*c*d)
  change 3 ≤ S-T ∧ (S-T ≤ 1146 ∨ 1158 ≤ S-T)
  change T < S at habund
  have hs6 : 6 ∣ S := ⟨695808*(a+1)*(b+1)*(c+1)*(d+1), by dsimp [S]; ring⟩
  have ht6 : 6 ∣ T := ⟨697235*a*b*c*d, by dsimp [T]; ring⟩
  have hodd : Odd (2091705*a*b*c*d) :=
    ((((show Odd (2091705 : ℕ) from ⟨1045852,by norm_num⟩).mul (pa.odd_of_ne_two (by omega))).mul
      (pb.odd_of_ne_two (by omega))).mul (pc.odd_of_ne_two (by omega))).mul (pd.odd_of_ne_two (by omega))
  have hT4 : ¬4 ∣ T := odd_twice_not_dvd _ hodd
  have hs4 : 4 ∣ S := ⟨1043712*(a+1)*(b+1)*(c+1)*(d+1), by dsimp [S]; ring⟩
  exact gap_arithmetic S T habund hs6 ht6 hs4 hT4

end E470Bounds


open ArithmeticFunction Finset

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1]
  intro xs ys data _ hbound weird _
  obtain ⟨hx, hy, len⟩ := data
  obtain ⟨a,b,c,d,pa,pb,pc,pd,ha,hab,hbc,hcd,hn⟩ :=
    E470Prefix.extract xs ys hx hy len hbound
  rw [hn] at hbound weird
  have hab' : a < b := by omega
  have hbc' : b < c := by omega
  have hcd' : c < d := by omega
  obtain ⟨ca,cb,cc,cd⟩ := E470Prefix.coprime_chain pa pb pc pd ha hab' hbc' hcd'
  have cb0 : b.Coprime 2091705 := E470Prefix.coprime_fixed pb (by omega)
  have hsig := E470Prefix.sigma_chain pa pb pc pd ca cb cc cd
  have habund := E470Prefix.abundant_sigma weird
  rw [hsig] at habund
  have harith : 4183410*(a*b*c*d) < 4174848*((a+1)*(b+1)*(c+1)*(d+1)) := by
    convert habund using 1 <;> ring
  have haU := E470Bounds.first_bound a b c d ha hab' hbc' hcd' harith
  have hbU := E470Bounds.second_bound a b c d ha hab' hbc' hcd' harith
  have ha' : 1823 ≤ a := by
    by_contra h
    have hp : ∀ i : Fin 10, ¬ (1813+i.val).Prime := by decide +kernel
    have heq : 1813+(a-1813) = a := by omega
    exact hp ⟨a-1813,by omega⟩ (heq.symm ▸ pa)
  have hdU : d ≤ 100000 := by
    have hl := Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2091705 ha) (by omega : 1813 ≤ b)) (by omega : 1813 ≤ c))
    norm_num at hl hbound
    omega
  let E := 4174848*(a+1)*(b+1)*(c+1)*(d+1) - 2*(2091705*a*b*c*d)
  have he := E470Bounds.excess_small_gap a b c d pa pb pc pd ha hab' hbc' hcd' habund
  change 3 ≤ E ∧ (E ≤ 1146 ∨ 1158 ≤ E) at he
  suffices hsum : ∃ s ⊆ (2091705*a*b*c*d).properDivisors, ∑ i ∈ s, i = E by
    obtain ⟨s,hs,eq⟩ := hsum
    apply E470Prefix.weird_excess_not_sum weird s hs
    rw [hsig]
    exact eq
  rcases he.2 with hsmall | hlarge
  · obtain ⟨s,hs,eq⟩ := E470Cover.span_core E he.1 hsmall
    refine ⟨s, ?_, eq⟩
    intro i hi
    have hcore := List.mem_toFinset.mp (hs hi)
    have hfix := E470Cover.fixed_valid i (by
      simp only [E470Cover.fixedSeed,List.mem_append,List.mem_cons]
      tauto)
    have hnpos : 2091705 ≤ 2091705*a*b*c*d :=
      (((Nat.le_mul_of_pos_right _ pa.pos).trans (Nat.le_mul_of_pos_right _ pb.pos)).trans
        (Nat.le_mul_of_pos_right _ pc.pos)).trans (Nat.le_mul_of_pos_right _ pd.pos)
    exact Nat.mem_properDivisors.mpr
      ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hfix.1 a) b) c) d,
        hfix.2.trans_le hnpos⟩
  · have sb := E470Cover.base_span a b pa pb ca cb0 hab' ha' haU hbU
    have hmb : 0 < 2091705*a*b := Nat.mul_pos (Nat.mul_pos (by decide) pa.pos) pb.pos
    have hmc : 0 < 2091705*a*b*c := Nat.mul_pos hmb pc.pos
    have hcU : 1158*(c+1) ≤ 2000000*a := by omega
    have hdU' : 1158*(d+1) ≤ 2000000*a*(c+1) := by
      exact (show 1158*(d+1) ≤ 2000000*a by omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos c))
    have sc := E470Cover.extend_from1158 sb hmb cc pc hcU
    have sd := E470Cover.extend_from1158 sc hmc cd pd hdU'
    have heU := E470Bounds.upper_excess a b c d ha hab' hbc' hcd'
    change E ≤ 700*(a+1)*(b+1)*(c+1)*(d+1) at heU
    have hcoef := E470Bounds.coef a b ha' hbU
    exact sd E hlarge (heU.trans (Nat.mul_le_mul_right (d+1) (Nat.mul_le_mul_right (c+1) hcoef)))

