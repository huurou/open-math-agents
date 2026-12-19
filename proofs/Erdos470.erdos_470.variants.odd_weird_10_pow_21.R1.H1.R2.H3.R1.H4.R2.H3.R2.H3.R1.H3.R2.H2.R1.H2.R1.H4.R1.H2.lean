import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @huurou
-- Wenjie Fang, Searching on the boundary of abundance for odd weird numbers: https://arxiv.org/abs/2207.12906
-- The interval covering method is adapted from the cited accepted proof.


namespace E470Prefix

def locked (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a05a3a299bf8292a7f12b46d0f9d7664c216d55/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean
lemma fixed_prefix {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (data : List.Forall₂ locked slots xs) (fixed : ∀ s ∈ slots, s.2.2 = true) :
    xs = slots.map (fun s => (s.1, s.2.1)) := by
  induction data with
  | nil => rfl
  | @cons s x slots xs h _ ih =>
    rw [List.map_cons, ih (fun t ht => fixed t (by simp [ht]))]
    exact congrArg (fun z => z :: slots.map (fun t => (t.1, t.2.1)))
      (show x = (s.1, s.2.1) from Prod.ext h.2.1.symm (h.2.2.2 (fixed s (by simp))).symm)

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

lemma lowerPow {p e : ℕ} (hlo : 855 ≤ p) (he : 0 < e) : 855 ≤ p ^ e := by
  exact hlo.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right (by omega) he))

lemma lowerSquared {p e : ℕ} (hlo : 855 ≤ p) (he : 2 ≤ e) : 855 ^ 2 ≤ p ^ e := by
  exact (Nat.pow_le_pow_left hlo 2).trans (Nat.pow_le_pow_right (by omega) he)

lemma exponents_one (a b c d : ℕ × ℕ)
    (ha : 855 ≤ a.1) (hb : 855 ≤ b.1) (hc : 855 ≤ c.1) (hd : 855 ≤ d.1)
    (ea : 0 < a.2) (eb : 0 < b.2) (ec : 0 < c.2) (ed : 0 < d.2)
    (hbound : 26939325 * a.1 ^ a.2 * b.1 ^ b.2 * c.1 ^ c.2 * d.1 ^ d.2 < 10 ^ 21) :
    a.2 = 1 ∧ b.2 = 1 ∧ c.2 = 1 ∧ d.2 = 1 := by
  have la := lowerPow ha ea
  have lb := lowerPow hb eb
  have lc := lowerPow hc ec
  have ld := lowerPow hd ed
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    have la2 := lowerSquared ha (by omega : 2 ≤ a.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26939325 la2) lb) lc) ld
    norm_num at hmul
    omega
  · by_contra h
    have lb2 := lowerSquared hb (by omega : 2 ≤ b.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26939325 la) lb2) lc) ld
    norm_num at hmul
    omega
  · by_contra h
    have lc2 := lowerSquared hc (by omega : 2 ≤ c.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26939325 la) lb) lc2) ld
    norm_num at hmul
    omega
  · by_contra h
    have ld2 := lowerSquared hd (by omega : 2 ≤ d.2)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 26939325 la) lb) lc) ld2
    norm_num at hmul
    omega

theorem extract (xs ys : List (ℕ × ℕ))
    (hx : List.Forall₂ locked [(3,1,true),(5,2,true),(7,1,true),(23,2,true),(97,1,true)] xs)
    (hy : (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 855))
    (len : ys.length = 4)
    (hbound : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (xs ++ ys)).prod < 10 ^ 21) :
    ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      855 ≤ a ∧ a + 2 ≤ b ∧ b + 2 ≤ c ∧ c + 2 ≤ d ∧
      (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) (xs ++ ys)).prod =
        26939325 * a * b * c * d := by
  obtain ⟨a, b, c, d, rfl⟩ := four_pairs len
  dsimp only [List.foldr] at hy
  rcases hy with ⟨ha, _, pa, _, ea, hab, _, pb, _, eb,
    hbc, _, pc, _, ec, hcd, _, pd, _, ed, _⟩
  have hxs : xs = [(3,1),(5,2),(7,1),(23,2),(97,1)] :=
    fixed_prefix hx (by simp)
  subst xs
  have hn_eq : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      ([(3,1),(5,2),(7,1),(23,2),(97,1)] ++ [a,b,c,d])).prod =
      26939325 * a.1 ^ a.2 * b.1 ^ b.2 * c.1 ^ c.2 * d.1 ^ d.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [hn_eq] at hbound
  obtain ⟨ea1, eb1, ec1, ed1⟩ := exponents_one a b c d ha (by omega) (by omega) (by omega)
    ea eb ec ed hbound
  refine ⟨a.1,b.1,c.1,d.1,pa,pb,pc,pd,ha,hab,hbc,hcd,?_⟩
  rw [hn_eq, ea1, eb1, ec1, ed1, pow_one, pow_one, pow_one, pow_one]

end E470Prefix


namespace E470Prefix
open ArithmeticFunction

lemma last_upper {a b c d : ℕ}
    (ha : 855 ≤ a) (hb : 855 ≤ b) (hc : 855 ≤ c)
    (hbound : 26939325 * a * b * c * d < 10 ^ 21) :
    d ≤ 60000 := by
  have hmul := Nat.mul_le_mul_right d (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 26939325 ha) hb) hc)
  norm_num at hmul
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a05a3a299bf8292a7f12b46d0f9d7664c216d55/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean
lemma coprime_fixed {p : ℕ} (hp : p.Prime) (hlo : 855 ≤ p) :
    p.Coprime 26939325 := by
  have part (k : ℕ) (hk : 0 < k) (hle : k ≤ 97) : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have := Nat.le_of_dvd hk dv
    omega
  rw [show (26939325 : ℕ) = 3 * (5 * (5 * (7 * (23 * (23 * 97))))) by norm_num]
  repeat' first | apply Nat.Coprime.mul_right | exact part _ (by decide) (by decide)

theorem coprime_chain {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ha0 : 855 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    a.Coprime 26939325 ∧ b.Coprime (26939325 * a) ∧
      c.Coprime (26939325 * a * b) ∧ d.Coprime (26939325 * a * b * c) := by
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

lemma sigma_fixed : sigma 1 26939325 = 53760448 := by
  have hm : (26939325 : ℕ) = 3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 := by norm_num
  rw [hm]
  have h1 : (3 : ℕ).Coprime (5 ^ 2) := by decide
  have h2 : (3 * 5 ^ 2 : ℕ).Coprime 7 := by decide
  have h3 : (3 * 5 ^ 2 * 7 : ℕ).Coprime (23 ^ 2) := by decide
  have h4 : (3 * 5 ^ 2 * 7 * 23 ^ 2 : ℕ).Coprime 97 := by decide
  rw [isMultiplicative_sigma.map_mul_of_coprime h4,
      isMultiplicative_sigma.map_mul_of_coprime h3,
      isMultiplicative_sigma.map_mul_of_coprime h2,
      isMultiplicative_sigma.map_mul_of_coprime h1]
  have s3 : sigma 1 3 = 4 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 3)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  have s5 : sigma 1 (5 ^ 2) = 31 := by
    have := sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 5)
    norm_num [Finset.sum_range_succ] at this
    exact this
  have s7 : sigma 1 7 = 8 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 7)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  have s23 : sigma 1 (23 ^ 2) = 553 := by
    have := sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 23)
    norm_num [Finset.sum_range_succ] at this
    exact this
  have s97 : sigma 1 97 = 98 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 97)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  rw [s3, s5, s7, s23, s97]
  norm_num

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  norm_num [Finset.sum_range_succ] at this
  simpa [add_comm] using this

theorem sigma_chain {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : d.Prime)
    (ca : a.Coprime 26939325) (cb : b.Coprime (26939325 * a))
    (cc : c.Coprime (26939325 * a * b)) (cd : d.Coprime (26939325 * a * b * c)) :
    sigma 1 (26939325 * a * b * c * d) =
      53760448 * (a + 1) * (b + 1) * (c + 1) * (d + 1) := by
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


/-
The interval-covering lemmas up to span_mono_dvd are adapted from the proof
proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.lean
at upstream commit 6a05a3a299bf8292a7f12b46d0f9d7664c216d55.
The divisor list and base value are replaced for m = 26939325.
-/

namespace E470_855

open Finset ArithmeticFunction

def SpanCovers (m L U : ℕ) : Prop :=
  ∀ x : ℕ, L ≤ x → x ≤ U → ∃ s ⊆ m.properDivisors, ∑ i ∈ s, i = x

private def first : List ℕ := [1, 3, 5, 7, 15, 21, 23, 25, 35]

private def rest : List ℕ :=
  [8979775, 5387865, 3848475, 1795955, 1282825, 1171275, 1077573, 769695,
   390425, 359191, 277725, 256565, 234255, 167325, 153939, 92575,
   78085, 55775, 55545, 51313, 50925, 46851, 39675, 33465,
   18515, 16975, 15617, 13225, 12075, 11155, 11109, 10185,
   7935, 7275, 6693, 4025, 3703, 3395, 2645, 2425,
   2415, 2231, 2037, 1725, 1587, 1455, 805, 679,
   575, 529, 525, 485, 483, 345, 291, 175,
   161, 115, 105, 97, 75, 69]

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

set_option maxRecDepth 2048 in
private lemma seed : ∀ x ∈ Icc 18 117, x ∈ subsetSums first := by
  decide +kernel

private def fits : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ 100 + ds.sum) && fits ds

private lemma extend_interval (ds : List ℕ) (nd : (ds ++ first).Nodup) (ok : fits ds = true)
    (x : ℕ) (lo : 18 ≤ x) (hi : x ≤ 117 + ds.sum) :
    ∃ s ⊆ (ds ++ first).toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil =>
    exact realize_subset first nd x (seed x (mem_Icc.mpr ⟨lo, by simpa using hi⟩))
  | cons d ds ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.cons_append, List.toFinset_cons]
    by_cases bound : x ≤ 117 + ds.sum
    · obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 x lo bound
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · rw [List.sum_cons] at hi
      obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 (x - d) (by omega) (by omega)
      have ns : d ∉ s := fun hmem => nd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [sum_insert ns, eq]
      omega

set_option maxRecDepth 2048 in
private lemma base_span : SpanCovers 26939325 18 26821105 := by
  have valid : ∀ d ∈ rest ++ first, d ∣ 26939325 ∧ d < 26939325 := by decide +kernel
  have nodup : (rest ++ first).Nodup := by decide +kernel
  have ok : fits rest = true := by decide +kernel
  have total : 117 + rest.sum = 26821105 := by decide +kernel
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := extend_interval rest nodup ok x lo (by omega)
  exact ⟨s, fun d hd => Nat.mem_properDivisors.mpr (valid d (List.mem_toFinset.mp (hs hd))), eq⟩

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

private lemma extend_from18 {m U p : ℕ} (h : SpanCovers m 18 U) (hm : 0 < m)
    (cp : p.Coprime m) (hp : p.Prime) (hU : 18 * (p + 1) ≤ U) :
    SpanCovers (m * p) 18 (U * (p + 1)) := by
  intro x hlo hhi
  by_cases hx : x ≤ U
  · exact span_mono_dvd h ⟨p, rfl⟩ (lt_mul_of_one_lt_right hm hp.one_lt) x hlo hx
  · have hext := extend_span h hm cp hp (by omega : 18 + p ≤ U)
    exact hext x (by omega) (by simpa [mul_comm] using hhi)

theorem cover_four (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (ca : a.Coprime 26939325) (cb : b.Coprime (26939325 * a))
    (cc : c.Coprime (26939325 * a * b)) (cd : d.Coprime (26939325 * a * b * c))
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hdmax : d ≤ 60000) :
    SpanCovers (26939325 * a * b * c * d) 18
      (26821105 * (a + 1) * (b + 1) * (c + 1) * (d + 1)) := by
  have h1 : 26821105 ≤ 26821105 * (a + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2 : 26821105 * (a + 1) ≤ 26821105 * (a + 1) * (b + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : 26821105 * (a + 1) * (b + 1) ≤
      26821105 * (a + 1) * (b + 1) * (c + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hma : 0 < 26939325 * a := Nat.mul_pos (by decide) ha.pos
  have hmb : 0 < 26939325 * a * b := Nat.mul_pos hma hb.pos
  have hmc : 0 < 26939325 * a * b * c := Nat.mul_pos hmb hc.pos
  have sa := extend_from18 base_span (by decide) ca ha (by omega)
  have sb := extend_from18 sa hma cb hb (by omega)
  have sc := extend_from18 sb hmb cc hc (by omega)
  exact extend_from18 sc hmc cd hd (by omega)

end E470_855




namespace E470_855

private theorem excess_prime3 (p : ℕ) (hp : p.Prime) (hgt : 3 < p) :
    (p+1) % 3 = 0 ∨ (p+1) % 3 = 2 := by
  have hp3 : p % 3 ≠ 0 := by
    intro h
    have hdiv := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

private theorem excess_pair3 (x y : ℕ) (hx : x % 3 = 0 ∨ x % 3 = 2)
    (hy : y % 3 = 0 ∨ y % 3 = 2) : (x*y) % 3 = 0 ∨ (x*y) % 3 = 1 := by
  rcases hx with h|h <;> rcases hy with h'|h' <;>
    rw [Nat.mul_mod, h, h'] <;> norm_num

private theorem excess_lower_arithmetic (e s t : ℕ) (hst : t < s) (heq : e + t = s)
    (he14 : e % 14 = 0) (hs3 : s % 3 = 0 ∨ s % 3 = 1) (ht3 : t % 3 = 0) :
    18 ≤ e := by omega

private theorem excess_factor (x : ℕ) (hx : 8 ≤ x) : 8*(x+1) ≤ 9*x := by omega

private theorem excess_upper_arithmetic (e s t p q : ℕ) (heq : e+t = s)
    (hs : s = 53760448*p) (ht : t = 2*(26939325*q))
    (hscaled : 9^4 * (26939343*p) ≤ 9^4 * (2*(26939325*q))) :
    e ≤ 26821105*p := by omega

theorem excess_bounds (a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hd : d.Prime) (ha0 : 855 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (habund : 2 * (26939325 * a * b * c * d) <
      53760448 * (a+1) * (b+1) * (c+1) * (d+1)) :
    let e := 53760448 * (a+1) * (b+1) * (c+1) * (d+1) -
      2 * (26939325 * a * b * c * d)
    18 ≤ e ∧ e ≤ 26821105 * (a+1) * (b+1) * (c+1) * (d+1) := by
  let s := 53760448 * (a+1) * (b+1) * (c+1) * (d+1)
  let t := 2 * (26939325 * a * b * c * d)
  let e := s - t
  change t < s at habund
  change 18 ≤ e ∧ e ≤ _
  have heq : e + t = s := Nat.sub_add_cancel (Nat.le_of_lt habund)
  have hs14 : 14 ∣ s := by
    refine ⟨3840032 * (a+1)*(b+1)*(c+1)*(d+1), ?_⟩
    dsimp [s]
    ring
  have ht14 : 14 ∣ t := by
    refine ⟨3848475 * a*b*c*d, ?_⟩
    dsimp [t]
    ring
  have he14 : e % 14 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hs14 ht14)
  have hab3 := excess_pair3 (a+1) (b+1) (excess_prime3 a ha (by omega))
    (excess_prime3 b hb (by omega))
  have hcd3 := excess_pair3 (c+1) (d+1) (excess_prime3 c hc (by omega))
    (excess_prime3 d hd (by omega))
  have hs3 : s % 3 = 0 ∨ s % 3 = 1 := by
    have hgroup : s = 53760448 * (((a+1)*(b+1))*((c+1)*(d+1))) := by
      dsimp [s]
      ring
    rw [hgroup, Nat.mul_mod 53760448 _ 3,
      Nat.mul_mod ((a+1)*(b+1)) ((c+1)*(d+1)) 3]
    rcases hab3 with h|h <;> rcases hcd3 with h'|h' <;>
      rw [h, h'] <;> norm_num
  have ht3 : t % 3 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨17959550 * a*b*c*d, ?_⟩
    dsimp [t]
    ring
  refine ⟨excess_lower_arithmetic e s t habund heq he14 hs3 ht3, ?_⟩
  let p := (a+1)*(b+1)*(c+1)*(d+1)
  let q := a*b*c*d
  have hprod : 8^4 * p ≤ 9^4 * q := by
    dsimp [p, q]
    calc
      _ = (8*(a+1))*(8*(b+1))*(8*(c+1))*(8*(d+1)) := by ring
      _ ≤ (9*a)*(9*b)*(9*c)*(9*d) := Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (excess_factor a (by omega))
          (excess_factor b (by omega))) (excess_factor c (by omega))) (excess_factor d (by omega))
      _ = _ := by ring
  have hscaled : 9^4 * (26939343 * p) ≤ 9^4 * (2 * (26939325 * q)) := by
    calc
      _ = (9^4 * 26939343) * p := by ring
      _ ≤ (2 * 26939325 * 8^4) * p := Nat.mul_le_mul_right _ (by norm_num)
      _ = (2 * 26939325) * (8^4 * p) := by ring
      _ ≤ (2 * 26939325) * (9^4 * q) := Nat.mul_le_mul_left _ hprod
      _ = _ := by ring
  have hsp : s = 53760448 * p := by dsimp [s, p]; ring
  have htq : t = 2*(26939325 * q) := by dsimp [t, q]; ring
  have hgoal : 26821105 * (a+1)*(b+1)*(c+1)*(d+1) = 26821105 * p := by
    dsimp [p]
    ring
  rw [hgoal]
  exact excess_upper_arithmetic e s t p q heq hsp htq hscaled

end E470_855


open ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H4_R1.H2]
  intro xs ys data _ hbound weird _
  obtain ⟨hx, hy, len⟩ := data
  obtain ⟨a, b, c, d, pa, pb, pc, pd, ha, hab, hbc, hcd, hn⟩ :=
    E470Prefix.extract xs ys hx hy len hbound
  rw [hn] at hbound weird
  have hab' : a < b := by omega
  have hbc' : b < c := by omega
  have hcd' : c < d := by omega
  have hdmax := E470Prefix.last_upper ha (by omega : 855 ≤ b) (by omega : 855 ≤ c) hbound
  obtain ⟨ca, cb, cc, cd⟩ := E470Prefix.coprime_chain pa pb pc pd ha hab' hbc' hcd'
  have hsig := E470Prefix.sigma_chain pa pb pc pd ca cb cc cd
  have habund := E470Prefix.abundant_sigma weird
  rw [hsig] at habund
  let e := 53760448 * (a + 1) * (b + 1) * (c + 1) * (d + 1) -
    2 * (26939325 * a * b * c * d)
  have he : 18 ≤ e ∧
      e ≤ 26821105 * (a + 1) * (b + 1) * (c + 1) * (d + 1) :=
    E470_855.excess_bounds a b c d pa pb pc pd ha hab' hbc' hcd' habund
  have span := E470_855.cover_four a b c d pa pb pc pd ca cb cc cd hab' hbc' hcd' hdmax
  obtain ⟨T, hT, hTe⟩ := span e he.1 he.2
  apply E470Prefix.weird_excess_not_sum weird T hT
  rw [hsig]
  exact hTe