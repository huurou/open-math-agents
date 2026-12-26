import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @huurou
-- Credit: @seionwon
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
-- Wenjie Fang, Searching on the boundary of abundance for odd weird numbers: https://arxiv.org/abs/2207.12906.
-- Sibling proof and reusable lemmas adapted from @huurou,
-- https://github.com/lefttosolve2/open-math-agents/pull/326432.
-- Subset-sum interval and divisor-product techniques adapted from @chenyangsu,
-- https://github.com/lefttosolve2/open-math-agents/pull/274490.
-- Three-variable AM-GM and exponent-list divisibility adapted from @huurou,
-- https://github.com/lefttosolve2/open-math-agents/pull/324729.

namespace OMA.Erdos470Even41

open Finset ArithmeticFunction

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertSorted x as

private def sortDivisors : List ℕ → List ℕ
  | [] => []
  | a :: as => insertSorted a (sortDivisors as)

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => powList p e ++ [p ^ (e + 1)]

private def properDivsFromSpecs (specs : List (ℕ × ℕ)) (m : ℕ) : List ℕ :=
  let ds := specs.foldl (fun ds pe => ds.flatMap fun d => (powList pe.1 pe.2).map (d * ·)) [1]
  sortDivisors (ds.filter (· < m))

private def checkDivSet (specs : List (ℕ × ℕ)) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromSpecs specs m
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == targetSum) &&
  decide (2 * C ≤ Spref) &&
  checkBitsRange bits C (Spref - C) &&
  checkGreedy C Spref rest

private lemma checkDivSet_sound {specs : List (ℕ × ℕ)} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet specs m prefLen C targetSum = true) :
    Covered m.properDivisors C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromSpecs specs m
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) C (pref.sum + rest.sum - C) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add, hsum_eq] at hcov_all
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hcov_all x hlo hhi
  refine ⟨t, fun d hd => ?_, hs⟩
  have h1 := hdvd d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private def Residues (m p A : ℕ) : Prop :=
  ∀ r < p, ∃ d ≤ A, d % p = r ∧
    ∃ t ⊆ m.properDivisors, (∀ a ∈ t, ¬p ∣ a) ∧ ∑ a ∈ t, a = d

private lemma residues_mono {m n p A : ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : Residues m p A) : Residues n p A := by
  intro r hr
  obtain ⟨d, hd, he, t, ht, hp, hsum⟩ := h r hr
  exact ⟨d, hd, he, t, ht.trans (properDivisors_mono hmn hn), hp, hsum⟩

private def checkResidues (m p A : ℕ) (ds : List ℕ) : Bool :=
  let mask := subsetMask ds
  strictlyInc ds &&
    ds.all (fun d => m % d == 0 && decide (d < m) && decide (¬ p ∣ d)) &&
    (List.range p).all fun r => (List.range (A + 1)).any fun v => v % p == r && mask.testBit v

private lemma checkResidues_sound {m p A : ℕ} {ds : List ℕ}
    (h : checkResidues m p A ds = true) : Residues m p A := by
  simp only [checkResidues, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hinc, hds⟩, hres⟩ := h
  intro r hr
  obtain ⟨v, hv, hvr⟩ := List.any_eq_true.mp (hres r (List.mem_range.mpr hr))
  simp only [Bool.and_eq_true] at hvr
  obtain ⟨hvr, hbit⟩ := hvr
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hinc) hbit
  refine ⟨v, by have := List.mem_range.mp hv; omega, beq_iff_eq.mp hvr, t, ?_, ?_, hsum⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact h.2

private lemma residues_of_cover {m p C T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
    (hT : C + p - 1 ≤ T) (hcov : Covered m.properDivisors C T) :
    Residues m p (C + p - 1) := by
  intro r hr
  let d := C + (r + p - C % p) % p
  have hmod := Nat.mod_lt (r + p - C % p) hp
  have hCmod := Nat.mod_lt C hp
  have hl : C ≤ d := Nat.le_add_right _ _
  have hd : d ≤ C + p - 1 := by dsimp [d]; omega
  have hrem : d % p = r := by
    change (C + (r + p - C % p) % p) % p = r
    calc
      _ = (C % p + ((r + p - C % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = (C % p + (r + p - C % p)) % p := by
        have h := Nat.add_mod (C % p) (r + p - C % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by rw [show C % p + (r + p - C % p) = r + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨t, ht, hsum⟩ := hcov d hl (hd.trans hT)
  exact ⟨d, hd, hrem, t, ht, fun x hx hx' => hnd (hx'.trans (Nat.mem_properDivisors.mp (ht hx)).1), hsum⟩

private lemma cover_mul {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) : Covered (m * p).properDivisors C (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
  obtain ⟨a, ha, hamod, u, hu, hfree, hsum⟩ := hres (x % p) (Nat.mod_lt x hp)
  have hax : a ≤ x := by omega
  have hpa : p ∣ x - a := Nat.ModEq.dvd' hamod
  obtain ⟨y, hy⟩ := hpa
  have hxy : x = a + p * y := by omega
  have hyl : C ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  have hyh : y ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p T]
    omega
  obtain ⟨t, ht, hts⟩ := hcov y hyl hyh
  have hdis : Disjoint u (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz hzi
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hzi
    exact hfree _ hz (dvd_mul_right p d)
  refine ⟨u ∪ t.image (p * ·), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hsub (hu hz)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (ht hd)
      rw [mul_comm p d]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdiv p, Nat.mul_lt_mul_of_pos_right hlt hp⟩
  · rw [Finset.sum_union hdis, hsum,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
      ← Finset.mul_sum, hts, hxy]

private lemma cover_mul_pow {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    have hpow : 0 < p ^ e := pow_pos hp _
    have hm' := Nat.mul_pos hm hpow
    have hstep' := hstep.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T hpow) 1)
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih hstep'

private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p) (hC : 1 ≤ C)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hpC : p * C + p = p * (C + 1) := by ring
  have hCp : C + p - 1 + 1 = C + p := Nat.sub_add_cancel (by omega)
  have hpC_pos : 1 ≤ p * C := Nat.mul_pos hp hC
  have hT : C + p - 1 ≤ T := by omega
  have hres := residues_of_cover hp hnd hT hcov
  exact cover_mul_pow hm hp hres hcov (by omega) e

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private lemma sigma_bound (p e a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) ≤ p ^ e * a := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hg := geom_sum_mul_of_one_le hp1 (e + 1)
  rw [← sigma_one_apply_prime_pow hp] at hg
  have hx : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    have hpos : 0 < p ^ (e + 1) := Nat.pow_pos hp.pos
    omega
  have hh : p ^ e ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun k : ℕ => p ^ k) (fun _ _ => Nat.zero_le _) (by simp)
  have hmul := Nat.mul_le_mul_right (p - a) hh
  have hp' : p - 1 = (a - 1) + (p - a) := by omega
  have hpa : p = a + (p - a) := by omega
  rw [hp', Nat.mul_add, pow_succ] at hx
  have hsplit : p ^ e * p = p ^ e * a + p ^ e * (p - a) := by
    calc p ^ e * p = p ^ e * (a + (p - a)) := congrArg (p ^ e * ·) hpa
      _ = _ := Nat.mul_add ..
  omega

private lemma bound_mul {s t a b c d n m : ℕ}
    (h₁ : s * a ≤ n * b) (h₂ : t * c ≤ m * d) :
    (s * t) * (a * c) ≤ (n * m) * (b * d) := by
  calc (s * t) * (a * c) = (s * a) * (t * c) := by ac_rfl
    _ ≤ (n * b) * (m * d) := Nat.mul_le_mul h₁ h₂
    _ = (n * m) * (b * d) := by ac_rfl

private lemma sigma_list (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 ((l.map fun x => x.1 ^ x.2).prod) = (l.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcop : (a.1 ^ a.2).Coprime (l.map fun x => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hab := (List.pairwise_cons.mp hs).1 b hb
      have hcop' : a.1.Coprime b.1 :=
        (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr hab.ne
      exact (hcop'.pow_left _).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun x hx => hp x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hs).2]

private lemma not_dvd_prime_pow_of_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ e := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma not_dvd_mul_iff {p a b : ℕ} (hp : p.Prime) :
    ¬ p ∣ a * b ↔ ¬ p ∣ a ∧ ¬ p ∣ b := by
  rw [hp.dvd_mul, not_or]

private lemma odd_pow_of_odd {a e : ℕ} (ha : Odd a) : Odd (a ^ e) := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih => rw [pow_succ]; exact ih.mul ha

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private lemma dvd_excess {d n s : ℕ} (hdn : d ∣ n) (hds : d ∣ s) (h2n : 2 * n ≤ s) :
    d ∣ s - 2 * n := by
  rcases hdn with ⟨a, rfl⟩
  rcases hds with ⟨b, rfl⟩
  refine ⟨b - 2 * a, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have : d * (2 * a) = 2 * (d * a) := by ring
  rw [this]

private lemma step_bound_of_pow {B T C X q rem mp lim : ℕ}
    (hX : mp ≤ X) (hmp : 1 ≤ mp) (hCT : C ≤ T) (hrem : 1 ≤ rem)
    (hsize : B * X * q ^ rem ≤ lim)
    (hcmp : lim * (C + 1) ^ rem < B * mp * ((T - C) * mp) ^ rem) :
    q * (C + 1) + C ≤ T * X + 2 := by
  by_contra! hgt
  have h1 : (T - C) * X < q * (C + 1) := by
    have hCX : C ≤ C * X := Nat.le_mul_of_pos_right C (by omega)
    have hTX : (T - C) * X + C * X = T * X := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hCT]
    omega
  have h2 : (T - C) * mp < q * (C + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (T - C) hX) h1
  have h3 : ((T - C) * mp) ^ rem < (q * (C + 1)) ^ rem :=
    Nat.pow_lt_pow_left h2 (by omega)
  have h4 : B * mp * ((T - C) * mp) ^ rem ≤ B * X * (q * (C + 1)) ^ rem :=
    Nat.mul_le_mul (Nat.mul_le_mul_left B hX) (le_of_lt h3)
  rw [mul_pow q (C + 1)] at h4
  have h5 : B * X * (q ^ rem * (C + 1) ^ rem) ≤ lim * (C + 1) ^ rem := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hsize
  linarith

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.sum_mul, Finset.sum_range_succ' (fun i => p ^ i) (e + 1)]
    simp only [pow_zero, pow_succ]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]


private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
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



private def limit : ℕ := 10 ^ 21 - 1
private def B0 : ℕ := 575025
private def T0 : ℕ := 549889
private def C0 : ℕ := 14

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma baseCover : Covered B0.properDivisors C0 T0 := by
  have h : checkDivSet [(3, 1), (5, 2), (11, 1), (17, 1), (41, 1)] B0 7 C0 549903 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma smallNear (m : ℕ) (hm : 0 < m) (hdvd : B0 ∣ m)
    (k : ℕ) (hk : k < 14) :
    ∃ u ⊆ m.properDivisors, (∑ d ∈ u, d) = k ∨ (∑ d ∈ u, d) + 1 = k := by
  have hmask : (subsetMask [1,3,5,11,15,17,25]).testBit k = true ∨
      (0 < k ∧ (subsetMask [1,3,5,11,15,17,25]).testBit (k-1) = true) := by
    interval_cases k <;> decide
  have hsub : ([1,3,5,11,15,17,25] : List ℕ).toFinset ⊆ B0.properDivisors := by
    intro d hd
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Nat.mem_properDivisors.mpr ⟨by decide,by decide⟩
  have hsub' := hsub.trans (properDivisors_mono hdvd hm)
  rcases hmask with h|⟨hkpos,h⟩
  · obtain ⟨u,hu,hs⟩ := subsetSum_of_testBit (by decide : ([1,3,5,11,15,17,25] : List ℕ).Nodup) h
    exact ⟨u,hu.trans hsub',Or.inl hs⟩
  · obtain ⟨u,hu,hs⟩ := subsetSum_of_testBit (by decide : ([1,3,5,11,15,17,25] : List ℕ).Nodup) h
    exact ⟨u,hu.trans hsub',Or.inr (by omega)⟩

private lemma freshPowNear {m p T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hB : B0 ∣ m) (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 14 T)
    (hstep : 2*p+14 ≤ T) (e : ℕ) :
    Covered (m*p^e).properDivisors 14 (T*p^e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    intro x hx htop
    have hpow : 0 < p^e := pow_pos hp _
    have hm' : 0 < m*p^e := Nat.mul_pos hm hpow
    have hm'' : 0 < m*p^(e+1) := Nat.mul_pos hm (pow_pos hp _)
    have hsub := properDivisors_mono (dvd_mul_right m (p^(e+1))) hm''
    by_cases hsmall : x ≤ T
    · obtain ⟨t,ht,hs⟩ := hcov x hx hsmall
      exact ⟨t,ht.trans hsub,hs⟩
    let q := (x-14)/p
    have hqr := Nat.mod_add_div (x-14) p
    have hrem := Nat.mod_lt (x-14) hp
    have hqlo : p*q ≤ x-14 := by dsimp [q]; omega
    have hqhi : x-14 < p*q+p := by dsimp [q]; omega
    have hqt : q ≤ T*p^e := by
      apply Nat.le_of_mul_le_mul_left _ hp
      rw [mul_left_comm p T, ← pow_succ'] 
      exact hqlo.trans (Nat.sub_le _ _ |>.trans htop)
    have hb : ∃ u ⊆ (m*p^e).properDivisors,
        (∑ d ∈ u,d) = q ∨ (∑ d ∈ u,d)+1=q := by
      by_cases hq : 14 ≤ q
      · obtain ⟨u,hu,hs⟩ := ih q hq hqt
        exact ⟨u,hu,Or.inl hs⟩
      · exact smallNear _ hm' (dvd_trans hB (dvd_mul_right m _)) q (by omega)
    obtain ⟨u,hu,hs⟩ := hb
    let b := ∑ d ∈ u,d
    change b=q ∨ b+1=q at hs
    have hbp : p*b ≤ p*q := Nat.mul_le_mul_left _ (by omega)
    have hqb : p*q ≤ p*b+p := by
      rcases hs with hs|hs
      · rw [hs]; omega
      · rw [← hs, Nat.mul_add, mul_one]
    have hlt : p*b ≤ x := hbp.trans (hqlo.trans (Nat.sub_le _ _))
    let a := x-p*b
    have hal : 14 ≤ a := by dsimp [a]; omega
    have hau : a ≤ T := by dsimp [a]; omega
    obtain ⟨t,ht,hts⟩ := hcov a hal hau
    have hdis : Disjoint t (u.image (p*·)) := by
      rw [Finset.disjoint_left]
      intro d hd hdi
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hdi
      exact hnd (dvd_trans (dvd_mul_right p v) (Nat.mem_properDivisors.mp (ht hd)).1)
    refine ⟨t ∪ u.image (p*·), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hd|hd
      · exact hsub (ht hd)
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hdvd,hlt⟩ := Nat.mem_properDivisors.mp (hu hv)
        rw [pow_succ, ← mul_assoc, mul_comm p v]
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hdvd p, Nat.mul_lt_mul_of_pos_right hlt hp⟩
    · rw [Finset.sum_union hdis, hts,
        Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
        ← Finset.mul_sum]
      change a+p*b=x
      dsimp [a]; omega

private lemma res5 : Residues B0 5 15 :=
  checkResidues_sound (ds := [1, 3, 11]) (by decide +kernel)

private lemma res11 : Residues B0 11 24 :=
  checkResidues_sound (ds := [1, 3, 5, 15]) (by decide +kernel)

private lemma res17 : Residues B0 17 35 :=
  checkResidues_sound (ds := [1, 3, 5, 11, 15]) (by decide +kernel)

private lemma resp5 : Residues B0 41 77 :=
  checkResidues_sound (ds := [1, 3, 5, 11, 15, 17, 25]) (by decide +kernel)

private lemma sigma_3_1 : sigma 1 (3 ^ 1) = 4 := by
  rw [powerSum_eq_sigma (by decide)]
  decide

private lemma sigma_pp_power (l : List (ℕ × ℕ)) (hpr : ∀ t ∈ l, t.1.Prime)
    (hpw : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 (pp l) = (l.map fun t => powerSum t.1 t.2).prod := by
  rw [pp, sigma_list l hpr hpw]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact powerSum_eq_sigma (hpr t ht) t.2

private lemma fixed_mod3 (p e : ℕ) (hp : p % 3 = 2) :
    powerSum p e % 3 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, Nat.add_mod, Nat.mul_mod, ih, hp]
    by_cases he : e % 2 = 0
    · have hs : (e+1)%2 = 1 := by omega
      simp [he, hs]
    · have hs : (e+1)%2 = 0 := by omega
      simp [he, hs]

private lemma even_from_sigma {p e n : ℕ} (hp : p.Prime) (hm : p%3=2)
    (hd : sigma 1 (p^e) ∣ sigma 1 n) (h3 : ¬ 3 ∣ sigma 1 n) : e%2=0 := by
  by_contra he
  apply h3
  apply dvd_trans _ hd
  rw [powerSum_eq_sigma hp]
  exact Nat.dvd_of_mod_eq_zero (by rw [fixed_mod3 p e hm, if_neg he])

private lemma amgm4_int (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256*a*b*c*d ≤ (a+b+c+d)^4 := by
  have pair (x y : ℤ) : 4*x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  have hmul := mul_le_mul (pair a b) (pair c d) (by positivity) (by positivity)
  have hsum := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(a+b)*(c+d))
    (pair (a+b) (c+d)) 2
  calc
    256*a*b*c*d = 16*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 16*((a+b)^2*(c+d)^2) := mul_le_mul_of_nonneg_left hmul (by decide)
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ (((a+b)+(c+d))^2)^2 := hsum
    _ = ((a+b)+(c+d))^4 := by ring
    _ = (a+b+c+d)^4 := by ring

private lemma amgm4_nat (a b c d : ℕ) :
    256*a*b*c*d ≤ (a+b+c+d)^4 := by
  exact_mod_cast amgm4_int (a:ℤ) (b:ℤ) (c:ℤ) (d:ℤ)
    (by positivity) (by positivity) (by positivity) (by positivity)

private lemma prime_mod3 {p : ℕ} (hp : p.Prime) (hlo : 43 ≤ p)
    (h : ¬ 3 ∣ p+1) : p%3=1 := by
  have hnd : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    omega
  have h0 : p%3≠0 := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
  have h2 : p%3≠2 := fun hm => h (Nat.dvd_of_mod_eq_zero (by omega))
  omega

private lemma exact_small_excess (s n : ℕ) (hab : 2*n < s)
    (hsm : s%3=1) (hnm : n%3=0) (hE : s-2*n=2 ∨ s-2*n=10) : s-2*n=10 := by
  omega

private lemma product_equation (s n P Q : ℕ) (hab : 2*n < s)
    (hn : n=4408716675*P) (hs : s=8723624812*Q) (he : s-2*n=10) :
    8723624812*Q=8817433350*P+10 := by
  have h := Nat.sub_add_cancel hab.le
  rw [he,hs,hn] at h
  calc
    _ = 10+2*(4408716675*P) := h.symm
    _ = _ := by ring

private lemma int_interval_zero (a : ℤ) (hl : -1 < a) (hu : a < 1) : a=0 := by omega

private lemma int_interval_three (a : ℤ) (hl : -1 < a) (hu : a < 3) :
    a=0 ∨ a=1 ∨ a=2 := by omega

private lemma product_unique (P T : ℕ) (he : 69788998496*T=4408716675*P+5)
    (hp : P ≤ 226823375988) : P=34029557385 ∨ P=103818555881 ∨ P=173607554377 := by
  have heqInt : (69788998496:ℤ)*T=4408716675*(P:ℤ)+5 := by exact_mod_cast he
  let J : ℤ := 62983087019*((T:ℤ)-2149718155)-3978773044*((P:ℤ)-34029557385)
  have hi : (P:ℤ)-34029557385=69788998496*J := by dsimp [J]; linarith
  have hpz : (P:ℤ) ≤ 226823375988 := by exact_mod_cast hp
  have hpn : 0 ≤ (P:ℤ) := by positivity
  clear_value J
  have hl : -1 < J := by linarith only [hi,hpn]
  have hu : J < 3 := by linarith only [hi,hpz]
  have hj := int_interval_three J hl hu
  rcases hj with hj|hj|hj
  · left; exact_mod_cast (show (P:ℤ)=34029557385 by linarith only [hi,hj])
  · right; left; exact_mod_cast (show (P:ℤ)=103818555881 by linarith only [hi,hj])
  · right; right; exact_mod_cast (show (P:ℤ)=173607554377 by linarith only [hi,hj])

private lemma congruence_product {x y z w n : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 43 ≤ x) (hy : 43 ≤ y) (hz : 43 ≤ z) (hw : 43 ≤ w)
    (hxodd : Odd x) (hyodd : Odd y) (hzodd : Odd z) (hwodd : Odd w)
    (hn : n = 4408716675*(x*y*z*w)) (hlim : n ≤ limit)
    (hs : sigma 1 n = 8723624812*((x+1)*(y+1)*(z+1)*(w+1)))
    (h3 : ¬ 3 ∣ sigma 1 n) (hab : 2*n < sigma 1 n)
    (hE : sigma 1 n-2*n=2 ∨ sigma 1 n-2*n=10) : False := by
  let P := x*y*z*w
  let Q := (x+1)*(y+1)*(z+1)*(w+1)
  change n = 4408716675*P at hn
  change sigma 1 n = 8723624812*Q at hs
  have hnd (p : ℕ) (hp : p+1 ∣ Q) : ¬ 3 ∣ p+1 := by
    intro hh
    apply h3
    rw [hs]
    exact dvd_mul_of_dvd_right (dvd_trans hh hp) _
  have hmx := prime_mod3 px hx (hnd x ⟨(y+1)*(z+1)*(w+1), by dsimp [Q]; ring⟩)
  have hmy := prime_mod3 py hy (hnd y ⟨(x+1)*(z+1)*(w+1), by dsimp [Q]; ring⟩)
  have hmz := prime_mod3 pz hz (hnd z ⟨(x+1)*(y+1)*(w+1), by dsimp [Q]; ring⟩)
  have hmw := prime_mod3 pw hw (hnd w ⟨(x+1)*(y+1)*(z+1), by dsimp [Q]; ring⟩)
  have hPm : P%3=1 := by
    dsimp [P]
    rw [Nat.mul_mod (x*y*z) w 3, Nat.mul_mod (x*y) z 3, Nat.mul_mod x y 3, hmx,hmy,hmz,hmw]
  have hQm : Q%3=1 := by
    have hx' : (x+1)%3=2 := by omega
    have hy' : (y+1)%3=2 := by omega
    have hz' : (z+1)%3=2 := by omega
    have hw' : (w+1)%3=2 := by omega
    dsimp [Q]
    rw [Nat.mul_mod ((x+1)*(y+1)*(z+1)) (w+1) 3,
      Nat.mul_mod ((x+1)*(y+1)) (z+1) 3, Nat.mul_mod (x+1) (y+1) 3,
      hx',hy',hz',hw']
  have hsigMod : sigma 1 n % 3=1 := by
    rw [hs, Nat.mul_mod, hQm]
  have hnMod : n%3=0 := by rw [hn,Nat.mul_mod]; norm_num
  have hE10 := exact_small_excess (sigma 1 n) n hab hsigMod hnMod hE
  have hEq := product_equation (sigma 1 n) n P Q hab hn hs hE10
  have heven (p : ℕ) (hp : Odd p) : 2 ∣ p+1 := by
    obtain ⟨j,hj⟩ := hp
    exact ⟨j+1, by omega⟩
  have hdiv16 : 16 ∣ Q := by
    dsimp [Q]
    have hd := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (heven x hxodd) (heven y hyodd))
      (heven z hzodd)) (heven w hwodd)
    norm_num at hd
    exact hd
  obtain ⟨T,hT⟩ := hdiv16
  rw [hT] at hEq
  have hEq' : 69788998496*T=4408716675*P+5 := by
    have hcalc : 2*(69788998496*T) = 2*(4408716675*P+5) := by
      calc
        _ = 8723624812*(16*T) := by ring
        _ = 8817433350*P+10 := hEq
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hcalc
  have hpBound : P ≤ 226823375988 := by
    rw [hn] at hlim
    by_contra! hbad
    have hp : 4408716675*226823375989 ≤ 4408716675*P :=
      Nat.mul_le_mul_left _ hbad
    exact (not_le_of_gt (by decide : limit < 4408716675*226823375989)) (hp.trans hlim)
  have hP := product_unique P T hEq' hpBound
  rcases hP with hP|hP|hP
  · rw [hP] at hPm
    norm_num at hPm
  · rw [hP] at hPm
    norm_num at hPm
  · have h17 : 17 ∣ P := by rw [hP]; decide
    have hn17 (p : ℕ) (hp : p.Prime) (hlo : 43 ≤ p) : ¬ 17 ∣ p := by
      intro h
      have hEq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hp).mp h
      omega
    dsimp [P] at h17
    have hp17 : Nat.Prime 17 := by decide
    rw [hp17.dvd_mul,hp17.dvd_mul,hp17.dvd_mul] at h17
    rcases h17 with ((hd|hd)|hd)|hd
    · exact hn17 x px hx hd
    · exact hn17 y py hy hd
    · exact hn17 z pz hz hd
    · exact hn17 w pw hw hd

set_option maxHeartbeats 1500000 in
private lemma four_deficient (P R Q : ℕ)
    (hPR : P+R ≤ Q) (hR : 4*P ≤ 270*R)
    (hdef : 8723624812*Q < 8817433350*P) : False := by
  linarith only [hPR,hR,hdef,Nat.zero_le P]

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


private def evenFactors (a : ℕ) : List (ℕ × ℕ) :=
  [(3,1),(5,a),(11,2),(17,2),(41,2)]

private lemma even_primes (a : ℕ) : ∀ t ∈ evenFactors a, t.1.Prime := by
  intro t ht
  simp [evenFactors] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> norm_num

private lemma even_pairwise (a : ℕ) :
    (evenFactors a).Pairwise (fun x y => x.1 < y.1) := by
  simp [evenFactors,List.pairwise_cons]

private lemma even_coprime (a p : ℕ) (hp : p.Prime) (hlo : 43 ≤ p) :
    p.Coprime (pp (evenFactors a)) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨t,ht,heq⟩ := prime_dvd_pp hp (even_primes a) hd
  simp [evenFactors] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl <;> omega

private lemma fixed_sigma (a : ℕ) :
    sigma 1 (pp (evenFactors a)) =
      (List.map (fun t => powerSum t.1 t.2) (evenFactors a)).prod :=
  sigma_pp_power _ (even_primes a) (even_pairwise a)

private lemma sigma_C : sigma 1 4408716675 = 8723624812 := by
  simpa only [show pp (evenFactors 2) = 4408716675 by decide,
    show (List.map (fun t => powerSum t.1 t.2) (evenFactors 2)).prod = 8723624812 by decide]
    using fixed_sigma 2

private lemma sigma_V : sigma 1 110217916875 = 219779063812 := by
  simpa only [show pp (evenFactors 4) = 110217916875 by decide,
    show (List.map (fun t => powerSum t.1 t.2) (evenFactors 4)).prod = 219779063812 by decide]
    using fixed_sigma 4

private lemma coprime_C (p : ℕ) (hp : p.Prime) (hlo : 43 ≤ p) : p.Coprime 4408716675 := by
  simpa only [show pp (evenFactors 2) = 4408716675 by decide] using even_coprime 2 p hp hlo

private lemma coprime_V (p : ℕ) (hp : p.Prime) (hlo : 43 ≤ p) : p.Coprime 110217916875 := by
  simpa only [show pp (evenFactors 4) = 110217916875 by decide] using even_coprime 4 p hp hlo

private lemma sigma_newprime {m p : ℕ} (hp : p.Prime) (hcop : p.Coprime m) :
    sigma 1 (m*p) = sigma 1 m*(p+1) := by
  have hsig : sigma 1 p = p+1 := by simpa [powerSum] using powerSum_eq_sigma hp 1
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop.symm,hsig]

private lemma sigma_three {M x y z : ℕ}
    (hM : ∀ p : ℕ, p.Prime → 43 ≤ p → p.Coprime M)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (hx : 43 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) :
    sigma 1 (M*x*y*z) = sigma 1 M*(x+1)*(y+1)*(z+1) := by
  have hcx := hM x px hx
  have hcy := (hM y py (by omega)).mul_right ((Nat.coprime_primes py px).mpr (by omega))
  have hcz := ((hM z pz (by omega)).mul_right
    ((Nat.coprime_primes pz px).mpr (by omega))).mul_right
    ((Nat.coprime_primes pz py).mpr (by omega))
  rw [sigma_newprime pz hcz,sigma_newprime py hcy,sigma_newprime px hcx]

private lemma sigma_four {M x y z w : ℕ}
    (hM : ∀ p : ℕ, p.Prime → 43 ≤ p → p.Coprime M)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 43 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w) :
    sigma 1 (M*x*y*z*w) = sigma 1 M*(x+1)*(y+1)*(z+1)*(w+1) := by
  have hcw := (((hM w pw (by omega)).mul_right
    ((Nat.coprime_primes pw px).mpr (by omega))).mul_right
    ((Nat.coprime_primes pw py).mpr (by omega))).mul_right
    ((Nat.coprime_primes pw pz).mpr (by omega))
  rw [sigma_newprime pw hcw,sigma_three hM px py pz hx hxy hyz]

private lemma sigma_four_C {x y z w : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 43 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w) :
    sigma 1 (4408716675*(x*y*z*w)) = 8723624812*((x+1)*(y+1)*(z+1)*(w+1)) := by
  rw [show 4408716675*(x*y*z*w) = 4408716675*x*y*z*w by simp only [mul_assoc]]
  rw [sigma_four coprime_C px py pz pw hx hxy hyz hzw,sigma_C]
  simp only [mul_assoc]

private lemma three_deficient (P R Q : ℕ) (hp : P+R ≤ Q)
    (hd : 219779063812*Q < 220435833750*P) :
    219779063812*R < 656769938*P := by
  linarith only [hp,hd]

set_option maxHeartbeats 800000 in
private lemma large_five_impossible {n x y z w : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 43 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w)
    (hnPos : 0 < n) (hlim : n ≤ limit)
    (hprim : ∀ t ∈ n.properDivisors, t.Deficient)
    (hVdvd : 110217916875*(x*y*z*w) ∣ n) : False := by
  let P := x*y*z*w
  change 110217916875*P ∣ n at hVdvd
  have hxpos := px.pos
  have hypos := py.pos
  have hzpos := pz.pos
  have hwpos := pw.pos
  have hVprod : 110217916875*P ≤ n := Nat.le_of_dvd hnPos hVdvd
  have hV3dvd : 110217916875*x*y*z ∣ n := by
    apply dvd_trans (dvd_mul_right _ w)
    simpa [P,mul_assoc] using hVdvd
  have hV3pos : 0 < 110217916875*x*y*z := by positivity
  have hV3lt : 110217916875*x*y*z < n := by
    have hlt := lt_mul_of_one_lt_right hV3pos pw.one_lt
    exact hlt.trans_le (by simpa [P,mul_assoc] using hVprod)
  have hVs : sigma 1 (110217916875*x*y*z) = 219779063812*(x+1)*(y+1)*(z+1) := by
    rw [sigma_three coprime_V px py pz hx hxy hyz,sigma_V]
  have hdef := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hV3dvd,hV3lt⟩))
  rw [hVs] at hdef
  have hminor : x*y*z+(x*y+x*z+y*z) ≤ (x+1)*(y+1)*(z+1) := by
    rw [show (x+1)*(y+1)*(z+1) = x*y*z+(x*y+x*z+y*z)+(x+y+z+1) by ring]
    exact Nat.le_add_right _ _
  have hineq : 219779063812*(x*y+x*z+y*z) < 656769938*(x*y*z) := by
    have hd' : 219779063812*((x+1)*(y+1)*(z+1)) < 220435833750*(x*y*z) := by
      convert hdef using 1 <;> ring
    exact three_deficient (x*y*z) (x*y+x*z+y*z) _ hminor hd' 
  have ham := amgm_bound pw.pos (by omega) (by omega) (by omega) hineq
  norm_num at ham
  have hXYZ : 309^3 ≤ x*y*z := by linarith only [ham.1]
  have hW : 309 ≤ w := by linarith only [ham.2]
  have hB := Nat.mul_le_mul (Nat.mul_le_mul_left 110217916875 hXYZ) hW
  have hB' : 110217916875*309^4 ≤ n := by
    calc
      _ = 110217916875*309^3*309 := by ring
      _ ≤ 110217916875*(x*y*z)*w := hB
      _ = 110217916875*P := by dsimp [P]; ring
      _ ≤ n := hVprod
  exact (not_le_of_gt (by decide : limit < 110217916875*309^4)) (hB'.trans hlim)

set_option maxHeartbeats 800000 in
private lemma multiplier_small {n x y z w K : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 43 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w)
    (hPpos : 0 < x*y*z*w) (hlim : n ≤ limit)
    (hnEq : n=4408716675*(x*y*z*w)*K)
    (hprim : ∀ t ∈ n.properDivisors, t.Deficient) : K < 43 := by
  let P := x*y*z*w
  change 0 < P at hPpos
  change n=4408716675*P*K at hnEq

  by_contra! hge
  have hPbound : P < 270^4 := by
    by_contra! hlarge
    have hlo := Nat.mul_le_mul (Nat.mul_le_mul_left 4408716675 hlarge) hge
    rw [← hnEq] at hlo
    exact (not_le_of_gt (by decide : limit < 4408716675*270^4*43)) (hlo.trans hlim)
  have hproper : 4408716675*P < n := by
    rw [hnEq]
    exact lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hPpos) (lt_of_lt_of_le (by decide : 1 < 43) hge)
  have hdvd : 4408716675*P ∣ n := by rw [hnEq]; exact dvd_mul_right _ _
  let R := x*y*z+x*y*w+x*z*w+y*z*w
  have ham : 256*P^3 ≤ R^4 := by
    dsimp [P,R]
    convert amgm4_nat (x*y*z) (x*y*w) (x*z*w) (y*z*w) using 1 <;> ring
  have hR : 4*P ≤ 270*R := by
    by_contra! hless
    have hpow := Nat.pow_lt_pow_left hless (n := 4) (by decide)
    have hineq : 270^4*(256*P^3) < 256*P*P^3 := calc
      _ ≤ 270^4*R^4 := Nat.mul_le_mul_left _ ham
      _ = (270*R)^4 := by ring
      _ < (4*P)^4 := hpow
      _ = _ := by ring
    have hcancel : 270^4*256 < 256*P := Nat.lt_of_mul_lt_mul_right
      (show (270^4*256)*P^3 < (256*P)*P^3 by
        calc
          _ = 270^4*(256*P^3) := by ring
          _ < 256*P*P^3 := hineq)
    have hc : 256*270^4 < 256*P := by rwa [Nat.mul_comm 256 (270^4)]
    exact (not_lt_of_ge hPbound.le) (Nat.lt_of_mul_lt_mul_left hc)
  have hs := sigma_four_C px py pz pw hx hxy hyz hzw
  change sigma 1 (4408716675*P) = _ at hs
  have hdef := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd,hproper⟩))
  rw [hs] at hdef
  have hPR : P+R ≤ (x+1)*(y+1)*(z+1)*(w+1) := by
    rw [show (x+1)*(y+1)*(z+1)*(w+1) =
        P+R+(x*y+x*z+x*w+y*z+y*w+z*w+x+y+z+w+1) by dsimp [P,R]; ring]
    exact Nat.le_add_right _ _
  have hdef' : 8723624812*((x+1)*(y+1)*(z+1)*(w+1)) < 8817433350*P := by
    convert hdef using 1 <;> ring
  exact four_deficient P R _ hPR hR hdef' 

private lemma small_power (K p e : ℕ) (hK : K < 43) (hp : 43 ≤ p) (hl : p^e ≤ K) :
    e=0 := by
  by_contra he
  have hle := Nat.le_self_pow he p
  exact (not_le_of_gt hK) (hp.trans (hle.trans hl))

private lemma even_sub_two (e : ℕ) (he : e%2=0) : (e-2)%2=0 := by omega

private lemma even_lower_two (e : ℕ) (he : e%2=0) (h : 1 ≤ e) : 2 ≤ e := by omega

private lemma even_lower_four (e : ℕ) (he : e%2=0) (h : 2 ≤ e) (hne : e≠2) :
    4 ≤ e := by omega

private lemma small_even_power (K p e : ℕ) (hK : K < 43) (hp : 11 ≤ p)
    (he : e%2=0) (hl : p^e ≤ K) : e=0 := by
  by_contra hn0
  have hle : p^2 ≤ p^e := Nat.pow_le_pow_right (by omega) (by omega)
  have hnum : 121 ≤ p^2 := Nat.pow_le_pow_left hp 2
  exact (not_le_of_gt hK) ((by decide : 43 ≤ 121).trans (hnum.trans (hle.trans hl)))

set_option maxHeartbeats 800000 in
private lemma small_contra (a b c d x y z w f g h i : ℕ)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hx : 43 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hpr : ∀ t ∈ [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)], t.1.Prime)
    (hpw : [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)].Pairwise
      (fun x y => x.1 < y.1))
    (hlim : pp [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)] ≤ limit)
    (hab : 2*pp [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)] <
      sigma 1 (pp [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)]))
    (hE : sigma 1 (pp [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)]) -
      2*pp [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)] = 2 ∨
      sigma 1 (pp [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)]) -
      2*pp [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)] = 10)
    (hprim : ∀ t ∈ (pp [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)]).properDivisors,
      t.Deficient) : False := by
  let l := [(3,1),(5,a),(11,b),(17,c),(41,d),(x,f),(y,g),(z,h),(w,i)]
  let n := pp l
  change ∀ t ∈ l, t.1.Prime at hpr
  change l.Pairwise (fun x y => x.1 < y.1) at hpw
  change n ≤ limit at hlim
  change 2*n < sigma 1 n at hab
  change sigma 1 n-2*n=2 ∨ sigma 1 n-2*n=10 at hE
  change ∀ t ∈ n.properDivisors, t.Deficient at hprim
  have hxpos := px.pos
  have hypos := py.pos
  have hzpos := pz.pos
  have hwpos := pw.pos
  have hnPos : 0 < n := by
    simp only [n,l,pp,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    positivity
  have h3n : 3 ∣ n := by
    dsimp [n, l, pp]
    simp only [List.map_cons, List.map_nil,List.prod_cons,List.prod_nil,pow_one,mul_one]
    exact dvd_mul_right 3 _
  have h3 : ¬ 3 ∣ sigma 1 n := by
    intro hdvd
    have hd := dvd_excess h3n hdvd hab.le
    rcases hE with hE|hE <;> rw [hE] at hd <;> norm_num at hd
  have hdiv (p e : ℕ) (hm : (p,e) ∈ l) : sigma 1 (p^e) ∣ sigma 1 n := by
    dsimp only [n, pp]
    rw [sigma_list l hpr hpw]
    exact List.dvd_prod (List.mem_map.mpr ⟨(p,e),hm,rfl⟩)
  have hae := even_from_sigma (by decide : Nat.Prime 5) (by decide) (hdiv 5 a (by simp [l])) h3
  have hbe := even_from_sigma (by decide : Nat.Prime 11) (by decide) (hdiv 11 b (by simp [l])) h3
  have hce := even_from_sigma (by decide : Nat.Prime 17) (by decide) (hdiv 17 c (by simp [l])) h3
  have hde := even_from_sigma (by decide : Nat.Prime 41) (by decide) (hdiv 41 d (by simp [l])) h3
  have hb2 := even_lower_two b hbe hb
  have hc2 := even_lower_two c hce hc
  have hd2 := even_lower_two d hde hd
  let P := x*y*z*w
  have hPpos : 0 < P := by dsimp [P]; positivity
  -- If the exponent of 5 is at least four, deficiency of V*x*y*z
  -- yields incompatible AM-GM lower bounds for x*y*z and w.
  have ha2 : a = 2 := by
    by_contra hne
    have h4 := even_lower_four a hae ha hne
    have hVdvd : 110217916875*P ∣ n := by
      have hv := pp_dvd_pp (xs := [(3,1),(5,4),(11,2),(17,2),(41,2),(x,1),(y,1),(z,1),(w,1)])
        (ys := l) (by
          simp [l,List.forall₂_cons]
          exact ⟨h4,hb2,hc2,hd2,hf,hg,hh,hi⟩)
      have he : pp [(3,1),(5,4),(11,2),(17,2),(41,2),(x,1),(y,1),(z,1),(w,1)] =
          110217916875*P := by simp [pp,P]; ring
      rwa [he] at hv
    exact large_five_impossible px py pz pw hx hxy hyz hzw hnPos hlim hprim hVdvd
  -- Express all possible additional exponents as an integer multiplier.
  let extra := [(11,b-2),(17,c-2),(41,d-2),(x,f-1),(y,g-1),(z,h-1),(w,i-1)]
  let K := pp extra
  have hkPos : 0 < K := by
    simp only [K,extra,pp,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    positivity
  have hnEq : n = 4408716675*P*K := by
    have hs (p e t : ℕ) (ht : t ≤ e) : p^e = p^t * p^(e-t) := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    simp only [n,l,pp,P,K,extra,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil]
    rw [ha2, hs 11 b 2 hb2, hs 17 c 2 hc2, hs 41 d 2 hd2,
      hs x f 1 hf, hs y g 1 hg, hs z h 1 hh, hs w i 1 hi]
    simp only [List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one,pow_add,pow_one]
    ring
  have hKsmall := multiplier_small px py pz pw hx hxy hyz hzw hPpos hlim hnEq hprim
  have hfactor (p e : ℕ) (hm : (p,e) ∈ extra) : p^e ≤ K :=
    Nat.le_of_dvd hkPos (List.dvd_prod (List.mem_map.mpr ⟨(p,e),hm,rfl⟩))
  have hbEq : b=2 := by
    have h0 := small_even_power K 11 (b-2) hKsmall (by decide) (even_sub_two b hbe) (hfactor 11 (b-2) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hb2
  have hcEq : c=2 := by
    have h0 := small_even_power K 17 (c-2) hKsmall (by decide) (even_sub_two c hce) (hfactor 17 (c-2) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hc2
  have hdEq : d=2 := by
    have h0 := small_even_power K 41 (d-2) hKsmall (by decide) (even_sub_two d hde) (hfactor 41 (d-2) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hd2
  have hfEq : f=1 := by
    have h0 := small_power K x (f-1) hKsmall hx (hfactor x (f-1) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hf
  have hgEq : g=1 := by
    have h0 := small_power K y (g-1) hKsmall (by omega) (hfactor y (g-1) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hg
  have hhEq : h=1 := by
    have h0 := small_power K z (h-1) hKsmall (by omega) (hfactor z (h-1) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hh
  have hiEq : i=1 := by
    have h0 := small_power K w (i-1) hKsmall (by omega) (hfactor w (i-1) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hi
  have hnFinal : n = 4408716675*P := by
    have hk1 : K=1 := by simp [K,extra,pp,hbEq,hcEq,hdEq,hfEq,hgEq,hhEq,hiEq]
    rw [hnEq,hk1,mul_one]
  have hsFinal : sigma 1 n =
      8723624812*((x+1)*(y+1)*(z+1)*(w+1)) := by
    rw [hnFinal]
    exact sigma_four_C px py pz pw hx hxy hyz hzw
  have hxodd := px.odd_of_ne_two (by omega)
  have hyodd := py.odd_of_ne_two (by omega)
  have hzodd := pz.odd_of_ne_two (by omega)
  have hwodd := pw.odd_of_ne_two (by omega)
  exact congruence_product px py pz pw hx (by omega) (by omega) (by omega)
    hxodd hyodd hzodd hwodd hnFinal hlim hsFinal h3 hab hE

set_option maxHeartbeats 800000 in
theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨hprimes, hpw⟩ n hlt hweird hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, hfa⟩
    rcases hfa with _ | ⟨h3, hfa⟩
    rcases hfa with _ | ⟨h4, _⟩
    rcases x0 with ⟨p3', e3⟩; rcases x1 with ⟨p5', e5⟩; rcases x2 with ⟨p11', e11⟩
    rcases x3 with ⟨p17', e17⟩; rcases x4 with ⟨pp5', ep5⟩
    have hp3 : p3' = 3 := h0.2.1.symm
    have he3 : e3 = 1 := (h0.2.2.2 rfl).symm
    have hp5 : p5' = 5 := h1.2.1.symm
    have he5 : 2 ≤ e5 := h1.2.2.1
    have hp11 : p11' = 11 := h2.2.1.symm
    have he11 : 1 ≤ e11 := h2.2.2.1
    have hp17 : p17' = 17 := h3.2.1.symm
    have he17 : 1 ≤ e17 := h3.2.2.1
    have hpp5 : pp5' = 41 := h4.2.1.symm
    have hep5 : 1 ≤ ep5 := h4.2.2.1
    subst hp3; subst he3; subst hp5; subst hp11; subst hp17; subst hpp5
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases y1 with ⟨q1, f1⟩; rcases y2 with ⟨q2, f2⟩; rcases y3 with ⟨q3, f3⟩; rcases y4 with ⟨q4, f4⟩
      simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨hq1_lo, _, hq1p, hq1o, hf1,
        hq2_lo, _, hq2p, hq2o, hf2,
        hq3_lo, _, hq3p, hq3o, hf3,
        hq4_lo, _, hq4p, hq4o, hf4, _⟩
      have hq1_min : 43 ≤ q1 := by omega
      have hq2_min : 47 ≤ q2 := by
        have hlo : 45 ≤ q2 := by omega
        by_contra! hlt_p
        interval_cases q2 <;> exact absurd hq2p (by decide)
      have hq3_min : 53 ≤ q3 := by
        have hlo : 49 ≤ q3 := by omega
        by_contra! hlt_p
        interval_cases q3 <;> exact absurd hq3p (by decide)
      have hq4_min : 59 ≤ q4 := by
        have hlo : 55 ≤ q4 := by omega
        by_contra! hlt_p
        interval_cases q4 <;> exact absurd hq4p (by decide)
      have hn_eq : n = 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 41 ^ ep5 *
          (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      have hsig_eq : sigma 1 n = sigma 1 (3 ^ 1) * sigma 1 (5 ^ e5) * sigma 1 (11 ^ e11) *
          sigma 1 (17 ^ e17) * sigma 1 (41 ^ ep5) *
          (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4)) := by
        dsimp only [n]
        rw [sigma_list _ hprimes hpw]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      let K_slot : ℕ := 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 17 ^ (e17 - 1) * 41 ^ (ep5 - 1)
      let m_s1 : ℕ := B0 * 5 ^ (e5 - 2)
      let m_s2 : ℕ := m_s1 * 11 ^ (e11 - 1)
      let m_s3 : ℕ := m_s2 * 17 ^ (e17 - 1)
      let m_s4 : ℕ := m_s3 * 41 ^ (ep5 - 1)
      let m1 : ℕ := m_s4 * q1 ^ f1
      let m2 : ℕ := m1 * q2 ^ f2
      let m3 : ℕ := m2 * q3 ^ f3
      let m4 : ℕ := m3 * q4 ^ f4
      have hms4_eq : m_s4 = 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 41 ^ ep5 := by
        dsimp [m_s4, m_s3, m_s2, m_s1, B0]
        have h5 : 25 * 5 ^ (e5 - 2) = 5 ^ e5 := by
          calc 25 * 5 ^ (e5 - 2) = 5 ^ 2 * 5 ^ (e5 - 2) := by norm_num
            _ = 5 ^ (2 + (e5 - 2)) := (pow_add 5 2 (e5 - 2)).symm
            _ = 5 ^ e5 := by rw [show 2 + (e5 - 2) = e5 by omega]
        have h11 : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by
          rw [← pow_succ', show e11 - 1 + 1 = e11 by omega]
        have h17 : 17 * 17 ^ (e17 - 1) = 17 ^ e17 := by
          rw [← pow_succ', show e17 - 1 + 1 = e17 by omega]
        have hp5_pow : 41 * 41 ^ (ep5 - 1) = 41 ^ ep5 := by
          rw [← pow_succ', show ep5 - 1 + 1 = ep5 by omega]
        calc 575025 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 17 ^ (e17 - 1) * 41 ^ (ep5 - 1)
            = 3 * (25 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e11 - 1)) * (17 * 17 ^ (e17 - 1)) *
                (41 * 41 ^ (ep5 - 1)) := by ring
          _ = 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 41 ^ ep5 := by
              rw [h5, h11, h17, hp5_pow, pow_one]
      have hm4_eq : n = m4 := by
        rw [hn_eq, ← hms4_eq]; dsimp [m4, m3, m2, m1]; ring
      have hK_slot_pos : 0 < K_slot := by positivity
      have hm_s1_pos : 0 < m_s1 := by dsimp [m_s1, B0]; positivity
      have hm_s2_pos : 0 < m_s2 := by dsimp [m_s2]; exact Nat.mul_pos hm_s1_pos (by positivity)
      have hm_s3_pos : 0 < m_s3 := by dsimp [m_s3]; exact Nat.mul_pos hm_s2_pos (by positivity)
      have hm_s4_pos : 0 < m_s4 := by dsimp [m_s4]; exact Nat.mul_pos hm_s3_pos (by positivity)
      have hm1_pos : 0 < m1 := Nat.mul_pos hm_s4_pos (Nat.pow_pos hq1p.pos)
      have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hq2p.pos)
      have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hq3p.pos)
      have hq1_le_pow : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
      have hq2_le_pow : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
      have hq3_le_pow : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
      have hq4_le_pow : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
      -- Propagate base cover through extra slot powers
      have hcov_s1 : Covered m_s1.properDivisors C0 (T0 * 5 ^ (e5 - 2)) :=
        cover_mul_pow (by dsimp [B0]; omega) (by omega) res5 baseCover (by dsimp [T0, C0]; omega) (e5 - 2)
      have hcov_s2 : Covered m_s2.properDivisors C0 (T0 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1)) := by
        have hres11' : Residues m_s1 11 24 := residues_mono (dvd_mul_right B0 _) hm_s1_pos res11
        have hTle : T0 ≤ T0 * 5 ^ (e5 - 2) := Nat.le_mul_of_pos_right T0 (by positivity)
        exact cover_mul_pow hm_s1_pos (by omega) hres11' hcov_s1 (by dsimp [T0, C0] at hTle ⊢; omega) (e11 - 1)
      have hcov_s3 : Covered m_s3.properDivisors C0 (T0 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 17 ^ (e17 - 1)) := by
        have hres17' : Residues m_s2 17 35 :=
          residues_mono (dvd_trans (dvd_mul_right B0 _) (dvd_mul_right m_s1 _)) hm_s2_pos res17
        have hTle : T0 ≤ T0 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) :=
          (Nat.le_mul_of_pos_right T0 (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
        exact cover_mul_pow hm_s2_pos (by omega) hres17' hcov_s2 (by dsimp [T0, C0] at hTle ⊢; omega) (e17 - 1)
      have hcov_s4 : Covered m_s4.properDivisors C0 (T0 * K_slot) := by
        have hresp5' : Residues m_s3 41 77 :=
          residues_mono (dvd_trans (dvd_trans (dvd_mul_right B0 _) (dvd_mul_right m_s1 _)) (dvd_mul_right m_s2 _)) hm_s3_pos resp5
        have hTle : T0 ≤ T0 * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 17 ^ (e17 - 1) :=
          ((Nat.le_mul_of_pos_right T0 (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
            (Nat.le_mul_of_pos_right _ (by positivity))
        simpa only [K_slot, mul_assoc] using
          cover_mul_pow hm_s3_pos (by omega) hresp5' hcov_s3 (by dsimp [T0, C0] at hTle ⊢; omega) (ep5 - 1)
      -- Coprimality of fresh primes with m_s4
      have hnd_ms4 : ∀ {q : ℕ}, q.Prime → 43 ≤ q → ¬ q ∣ m_s4 := by
        intro q hqp hqlo
        rw [hms4_eq, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp]
        exact ⟨⟨⟨⟨not_dvd_prime_pow_of_ne hqp (by decide) (by omega),
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩
      -- Step bounds for q1..q4
      have hn_le_lim : n ≤ limit := by dsimp [limit]; omega
      have hq1_step : q1 * (C0 + 1) + C0 ≤ T0 * K_slot + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot) (q := q1) (rem := 4) (mp := 1) (lim := limit)
          (by omega) (by omega) (by dsimp [T0, C0]; omega) (by omega)
        · calc B0 * K_slot * q1 ^ 4
              = m_s4 * (q1 * q1 * q1 * q1) := by dsimp [m_s4, m_s3, m_s2, m_s1, K_slot]; ring
            _ ≤ m_s4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
                apply Nat.mul_le_mul_left
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1_le_pow
                  (le_trans (by omega) hq2_le_pow)) (le_trans (by omega) hq3_le_pow))
                  (le_trans (by omega) hq4_le_pow)
            _ = n := by rw [hm4_eq]; dsimp [m4, m3, m2, m1]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq2_step : q2 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1) (q := q2) (rem := 3) (mp := 43) (lim := limit)
        · calc 43 = 1 * 43 := by norm_num
            _ ≤ K_slot * q1 ^ f1 := Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1) * q2 ^ 3
              = m1 * (q2 * q2 * q2) := by dsimp [m1, m_s4, m_s3, m_s2, m_s1, K_slot]; ring
            _ ≤ m1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
                apply Nat.mul_le_mul_left
                exact Nat.mul_le_mul (Nat.mul_le_mul hq2_le_pow (le_trans (by omega) hq3_le_pow))
                  (le_trans (by omega) hq4_le_pow)
            _ = n := by rw [hm4_eq]; dsimp [m4, m3, m2]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq3_step : q3 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1 * q2 ^ f2) (q := q3) (rem := 2) (mp := 2021) (lim := limit)
        · calc 2021 = 1 * 43 * 47 := by norm_num
            _ ≤ K_slot * q1 ^ f1 * q2 ^ f2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow))
                (le_trans hq2_min hq2_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1 * q2 ^ f2) * q3 ^ 2
              = m2 * (q3 * q3) := by dsimp [m2, m1, m_s4, m_s3, m_s2, m_s1, K_slot]; ring
            _ ≤ m2 * (q3 ^ f3 * q4 ^ f4) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq3_le_pow (le_trans (by omega) hq4_le_pow))
            _ = n := by rw [hm4_eq]; dsimp [m4, m3]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq4_step : 2*q4 + 14 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
        let X := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3
        change 2*q4+14 ≤ T0*X
        have hX : 107113 ≤ X := by
          dsimp [X]
          calc 107113 = 1*43*47*53 := by norm_num
            _ ≤ K_slot*q1^f1*q2^f2*q3^f3 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow))
                (le_trans hq2_min hq2_le_pow)) (le_trans hq3_min hq3_le_pow)
        have hsize : B0*X*q4^1 ≤ limit := by
          dsimp [X]
          calc B0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * q4 ^ 1
              = m3 * q4 := by dsimp [m3, m2, m1, m_s4, m_s3, m_s2, m_s1, K_slot]; ring
            _ ≤ m3 * q4 ^ f4 := Nat.mul_le_mul_left _ hq4_le_pow
            _ = n := hm4_eq.symm
            _ ≤ limit := hn_le_lim
        by_contra! hgt
        have hT : 549889*107113 ≤ T0*X := Nat.mul_le_mul_left _ hX
        have hq : 549889*107113-14 < 2*q4 := by omega
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left B0 hX) hq.le
        have hmax : B0*X*(2*q4) ≤ 2*limit := by
          calc B0*X*(2*q4) = 2*(B0*X*q4^1) := by ring
            _ ≤ 2*limit :=
              Nat.mul_le_mul_left 2 hsize
        have hsmall : 2*limit < B0*107113*(549889*107113-14) := by decide
        have hbad := hmul.trans hmax
        exact (not_lt_of_ge hbad) hsmall
      -- Propagate cover through q1..q4
      have hcov1 : Covered m1.properDivisors C0 (T0 * (K_slot * q1 ^ f1)) := by
        simpa only [mul_assoc] using
          cover_mul_fresh_pow hm_s4_pos hq1p.pos (by dsimp [C0]; omega) (hnd_ms4 hq1p hq1_lo) hcov_s4 hq1_step f1
      have hcov2 : Covered m2.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2)) := by
        have hnd2 : ¬ q2 ∣ m1 := by
          dsimp [m1]; rw [not_dvd_mul_iff hq2p]
          exact ⟨hnd_ms4 hq2p (by omega), not_dvd_prime_pow_of_ne hq2p hq1p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm1_pos hq2p.pos (by dsimp [C0]; omega) hnd2 hcov1 hq2_step f2
      have hcov3 : Covered m3.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3)) := by
        have hnd3 : ¬ q3 ∣ m2 := by
          dsimp [m2, m1]; rw [not_dvd_mul_iff hq3p, not_dvd_mul_iff hq3p]
          exact ⟨⟨hnd_ms4 hq3p (by omega), not_dvd_prime_pow_of_ne hq3p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq3p hq2p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm2_pos hq3p.pos (by dsimp [C0]; omega) hnd3 hcov2 hq3_step f3
      let K_all : ℕ := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
      have hcov4 : Covered n.properDivisors C0 (T0 * K_all) := by
        have hnd4 : ¬ q4 ∣ m3 := by
          dsimp [m3, m2, m1]
          rw [not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p]
          exact ⟨⟨⟨hnd_ms4 hq4p (by omega), not_dvd_prime_pow_of_ne hq4p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq4p hq2p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq4p hq3p (by omega)⟩
        rw [hm4_eq]
        simpa only [C0, m4, K_all, mul_assoc] using freshPowNear hm3_pos hq4p.pos
            (dvd_trans (dvd_mul_right B0 _) (dvd_trans (dvd_mul_right m_s1 _)
              (dvd_trans (dvd_mul_right m_s2 _) (dvd_trans (dvd_mul_right m_s3 _)
                (dvd_trans (dvd_mul_right m_s4 _) (dvd_trans (dvd_mul_right m1 _) (dvd_mul_right m2 _)))))))
            hnd4 hcov3 hq4_step f4
      -- Upper bound E = sigma 1 n - 2 * n <= T0 * K_all
      have hn_B0K : n = B0 * K_all := by
        rw [hm4_eq]; dsimp [m4, m3, m2, m1, m_s4, m_s3, m_s2, m_s1, K_all, K_slot]; ring
      have hE_upper : sigma 1 n - 2 * n ≤ T0 * K_all := by
        have hb3 : sigma 1 (3 ^ 1) * 3 ≤ 3 ^ 1 * 4 := by rw [sigma_3_1]; norm_num
        have hb5 : sigma 1 (5 ^ e5) * 4 ≤ 5 ^ e5 * 5 := sigma_bound 5 e5 5 (by decide) (by omega) (by omega)
        have hb11 : sigma 1 (11 ^ e11) * 10 ≤ 11 ^ e11 * 11 := sigma_bound 11 e11 11 (by decide) (by omega) (by omega)
        have hb17 : sigma 1 (17 ^ e17) * 16 ≤ 17 ^ e17 * 17 := sigma_bound 17 e17 17 (by decide) (by omega) (by omega)
        have hbp5 : sigma 1 (41 ^ ep5) * (41 - 1) ≤ 41 ^ ep5 * 41 :=
          sigma_bound 41 ep5 41 (by decide) (by omega) (by omega)
        have hbq1 : sigma 1 (q1 ^ f1) * (43 - 1) ≤ q1 ^ f1 * 43 :=
          sigma_bound q1 f1 43 hq1p (by omega) hq1_min
        have hbq2 : sigma 1 (q2 ^ f2) * (47 - 1) ≤ q2 ^ f2 * 47 :=
          sigma_bound q2 f2 47 hq2p (by omega) hq2_min
        have hbq3 : sigma 1 (q3 ^ f3) * (53 - 1) ≤ q3 ^ f3 * 53 :=
          sigma_bound q3 f3 53 hq3p (by omega) hq3_min
        have hbq4 : sigma 1 (q4 ^ f4) * (59 - 1) ≤ q4 ^ f4 * 59 :=
          sigma_bound q4 f4 59 hq4p (by omega) hq4_min
        have hball := bound_mul (bound_mul (bound_mul (bound_mul hb3 hb5) hb11) (bound_mul hb17 hbp5))
          (bound_mul (bound_mul hbq1 hbq2) (bound_mul hbq3 hbq4))
        have hsig_re : sigma 1 (3 ^ 1) * sigma 1 (5 ^ e5) * sigma 1 (11 ^ e11) *
            (sigma 1 (17 ^ e17) * sigma 1 (41 ^ ep5)) *
            (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * (sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4))) = sigma 1 n := by
          rw [hsig_eq]; ring
        have hn_re : 3 ^ 1 * 5 ^ e5 * 11 ^ e11 * (17 ^ e17 * 41 ^ ep5) *
            (q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)) = n := by
          rw [hn_eq]; ring
        rw [hsig_re, hn_re] at hball
        have hcoeff : B0 * 969057737780 ≤ (2 * B0 + T0) * 447506841600 := by dsimp [B0, T0]; norm_num
        have hsig_le : sigma 1 n * 447506841600 ≤ (2 * B0 + T0) * K_all * 447506841600 := by
          calc sigma 1 n * 447506841600
              = sigma 1 n * (3 * 4 * 10 * (16 * (41 - 1)) * ((43 - 1) * (47 - 1) * ((53 - 1) * (59 - 1)))) := by norm_num
            _ ≤ n * (4 * 5 * 11 * (17 * 41) * (43 * 47 * (53 * 59))) := hball
            _ = B0 * 969057737780 * K_all := by rw [hn_B0K]; ring
            _ ≤ (2 * B0 + T0) * 447506841600 * K_all := Nat.mul_le_mul_right K_all hcoeff
            _ = (2 * B0 + T0) * K_all * 447506841600 := by ring
        have hsig_le' : sigma 1 n ≤ (2 * B0 + T0) * K_all := Nat.le_of_mul_le_mul_right hsig_le (by omega)
        have hsig_le'' : sigma 1 n ≤ T0 * K_all + 2 * n := by
          rw [show (2 * B0 + T0) * K_all = T0 * K_all + 2 * n by rw [hn_B0K]; ring] at hsig_le'
          exact hsig_le'
        exact Nat.sub_le_of_le_add hsig_le''
      -- Analyze E = sigma 1 n - 2 * n
      have habund : 2 * n < sigma 1 n := by
        simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hweird.1
      by_cases hE_big : C0 ≤ sigma 1 n - 2 * n
      · exact hweird.2 (pp_of_sum hweird.1 (hcov4 (sigma 1 n - 2 * n) hE_big hE_upper))
      · have h4_sig : 4 ∣ sigma 1 n := by
          rw [hsig_eq, sigma_3_1]
          exact ⟨sigma 1 (5 ^ e5) * sigma 1 (11 ^ e11) * sigma 1 (17 ^ e17) * sigma 1 (41 ^ ep5) *
            (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4)), by ring⟩
        have hn_odd : Odd n := by
          rw [hn_eq]
          exact (((((odd_pow_of_odd (by decide : Odd 3)).mul (odd_pow_of_odd (by decide : Odd 5))).mul
            (odd_pow_of_odd (by decide : Odd 11))).mul (odd_pow_of_odd (by decide : Odd 17))).mul
            (odd_pow_of_odd (by decide : Odd 41))).mul
            ((((odd_pow_of_odd hq1o).mul (odd_pow_of_odd hq2o)).mul (odd_pow_of_odd hq3o)).mul
              (odd_pow_of_odd hq4o))
        have hE_cases : sigma 1 n - 2 * n = 6 ∨ (sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 10) := by
          rcases h4_sig with ⟨a, ha⟩
          rcases hn_odd with ⟨k, hk⟩
          dsimp [C0] at hE_big
          omega
        rcases hE_cases with hE6 | hE_bad
        · -- E = 6 covered by {1, 5}
          apply hweird.2
          apply pp_of_sum hweird.1
          refine ⟨{1, 5}, ?_, by rw [hE6]; decide⟩
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          have hK_all_pos : 0 < K_all := by dsimp [K_all]; positivity
          have hn_gt5 : 5 < n := by
            rw [hn_B0K]; dsimp [B0]
            have : 575025 * 1 ≤ 575025 * K_all := Nat.mul_le_mul_left _ hK_all_pos
            omega
          rcases hd with rfl | rfl
          · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
          · refine Nat.mem_properDivisors.mpr ⟨?_, hn_gt5⟩
            rw [hn_B0K]; dsimp [B0]; exact ⟨115005 * K_all, by ring⟩
        · exact small_contra e5 e11 e17 ep5 q1 q2 q3 q4 f1 f2 f3 f4
            he5 he11 he17 hep5 hq1_lo hq2_lo hq3_lo hq4_lo hf1 hf2 hf3 hf4
            hq1p hq2p hq3p hq4p hprimes hpw hn_le_lim habund hE_bad hprim
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa

end OMA.Erdos470Even41

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=
  OMA.Erdos470Even41.solve





