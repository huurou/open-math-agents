import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @huurou
-- Fang, Searching on the boundary of abundance for odd weird numbers: arXiv:2207.12906.
-- Divisor sum, interval and search lemmas adapted from neighboring merged reduction proofs by @tic-top and @bdolan02.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.lean

namespace E470Prime313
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

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def insD (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => bif Nat.ble y x then x :: y :: ys else y :: insD x ys

private def divsD (fs : List (ℕ × ℕ)) : List ℕ :=
  (fs.foldr (fun pe acc => acc.flatMap (fun d => (List.range (pe.2 + 1)).map (fun i => d * pe.1 ^ i))) [1]).foldr insD []

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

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

private lemma tail_ratio {p : ℕ} (hp : 2 ≤ p) : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1) →
    ps ys * (p - 1) ^ ys.length ≤ pp ys * p ^ ys.length
  | [], _ => by simp [pp, ps]
  | (q, a) :: t, h => by
    have hq : p ≤ q := h (q, a) (by simp)
    have ih := tail_ratio hp t (fun y hy => h y (by simp [hy]))
    have h1 := sigmaPE_mul_sub_lt_of_le hp hq a
    rw [ps_cons, pp_cons, List.length_cons, pow_succ, pow_succ]
    calc sigmaPE q a * ps t * ((p - 1) ^ t.length * (p - 1))
        = (sigmaPE q a * (p - 1)) * (ps t * (p - 1) ^ t.length) := by ring
      _ ≤ (q ^ a * p) * (pp t * p ^ t.length) := Nat.mul_le_mul h1.le ih
      _ = q ^ a * pp t * (p ^ t.length * p) := by ring

private lemma tail_size {p : ℕ} : ∀ ys : List (ℕ × ℕ), (∀ y ∈ ys, p ≤ y.1 ∧ 0 < y.2) →
    p ^ ys.length ≤ pp ys
  | [], _ => by simp [pp]
  | (q, a) :: t, h => by
    have hq := h (q, a) (by simp)
    have ha : 0 < a := hq.2
    have hq1 : p ≤ q := hq.1
    have ih := tail_size t (fun y hy => h y (by simp [hy]))
    rw [pp_cons, List.length_cons, pow_succ']
    have h1 : p ≤ q ^ a := le_trans hq1 (Nat.le_self_pow (by omega) q)
    exact Nat.mul_le_mul h1 ih

private def F : ℕ × ℕ → (ℕ → Prop) → ℕ → Prop := fun x rest cutoff =>
  cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)

private lemma foldr_all : ∀ (ys : List (ℕ × ℕ)) (c : ℕ), ys.foldr F (fun _ => True) c →
    ∀ y ∈ ys, c ≤ y.1 ∧ 0 < y.2
  | [], _, _ => by simp
  | (q, a) :: t, c, h => by
    simp only [List.foldr_cons, F] at h
    obtain ⟨hc, _, _, _, ha, hr⟩ := h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hc, ha⟩
    · have h2 := foldr_all t (q + 2) hr y hy
      have h3 := h2.1
      exact ⟨by omega, h2.2⟩

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]


private def PP (m : ℕ) : Prop :=
  ∀ t, 4000 ≤ t → t ≤ 250 * m → ∃ T ⊆ (315 * m).properDivisors, ∑ d ∈ T, d = t

private lemma extend_aux {m b q : ℕ} (hm : 0 < m) (hb : 0 < b) (hq : q.Prime)
    (hqA : ¬ q ∣ 315*m) (hmb : m ∣ b) (hA : PP m) (hB : PP b)
    (hsize : 4000 * (q+1) ≤ 250*m) : PP (q*b) := by
  intro t htlo hthi
  have hdiv : 315*m ∣ 315*b := Nat.mul_dvd_mul_left _ hmb
  have hbpos : 0 < 315*b := by positivity
  by_cases ht : t ≤ 250*m
  · obtain ⟨T,hT,hTs⟩ := hA t htlo ht
    refine ⟨T, ?_, hTs⟩
    intro d hd
    obtain ⟨dd, dlt⟩ := Nat.mem_properDivisors.mp (hT hd)
    have h1 := Nat.le_of_dvd hbpos hdiv
    have h2 : 315*b ≤ 315*(q*b) := by nlinarith [hq.two_le]
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans dd (dvd_trans hdiv (by exact ⟨q, by ring⟩)), lt_of_lt_of_le dlt (h1.trans h2)⟩
  · let z := min (250*b) ((t-4000)/q)
    have hz1 : 4000 ≤ z := by
      have hmb' := Nat.le_of_dvd hb hmb
      apply le_min (by omega)
      apply (Nat.le_div_iff_mul_le hq.pos).mpr
      omega
    have hz2 : z ≤ 250*b := min_le_left _ _
    have hz3 : q*z ≤ t-4000 := by
      have hh := (Nat.le_div_iff_mul_le hq.pos).mp (min_le_right (250*b) ((t-4000)/q))
      rw [mul_comm]; exact hh
    let y := t-q*z
    have hy1 : 4000 ≤ y := by dsimp [y]; omega
    have hy2 : y ≤ 250*m := by
      unfold y z
      rcases le_total (250*b) ((t-4000)/q) with h|h
      · rw [min_eq_left h]
        have he : 250*(q*b) = q*(250*b) := by ring
        omega
      · rw [min_eq_right h]
        have hh := Nat.div_add_mod (t-4000) q
        have hr := Nat.mod_lt (t-4000) hq.pos
        omega
    obtain ⟨U,hU,hUs⟩ := hA y hy1 hy2
    obtain ⟨V,hV,hVs⟩ := hB z hz1 hz2
    obtain ⟨T,hT,hTs⟩ := combine (A := 315*m) (q := q) (B := 315*b)
      (by positivity) hq hqA hdiv hbpos (hU.trans Nat.properDivisors_subset_divisors) hV
    refine ⟨T, ?_, ?_⟩
    · convert hT using 1 <;> ring
    · rw [hTs,hUs,hVs]; dsimp [y]; omega

private lemma growPP {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hqA : ¬ q ∣ 315*m) (hA : PP m) (hsize : 4000*(q+1) ≤ 250*m) : ∀ e, PP (m*q^e) := by
  intro e
  induction e with
  | zero => simpa using hA
  | succ e ih =>
    have heq : m*q^(e+1) = q*(m*q^e) := by rw [pow_succ]; ring
    rw [heq]
    exact extend_aux hm (Nat.mul_pos hm (pow_pos hq.pos _)) hq hqA (dvd_mul_right _ _) hA ih hsize

private lemma size_ok {m q k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hM : 313^(6-k) ≤ m) (h : 315*m*q^k < 10^21) : 4000*(q+1) ≤ 250*m := by
  by_contra hc
  have hq : 313^(6-k)/16 ≤ q := by omega
  have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 315 hM) (Nat.pow_le_pow_left hq k)
  have hbig : (10:ℕ)^21 ≤ 315*(313^(6-k))*(313^(6-k)/16)^k := by
    interval_cases k <;> norm_num
  omega

private lemma sigma_pp_bound {xs : List (ℕ × ℕ)}
    (hlen : xs.length = 6) (hp : ∀ x ∈ xs, 313 ≤ x.1) : 624*ps xs ≤ 880*pp xs := by
  have h := tail_ratio (p:=313) (by decide) xs hp
  rw [hlen] at h
  have hh : 624*313^6 ≤ (880:ℕ)*312^6 := by norm_num
  calc
    _ ≤ _ := by
      have h1 := Nat.mul_le_mul_left 624 h
      have h2 := Nat.mul_le_mul_right (pp xs) hh
      have h3 : 624 * ps xs * 312^6 ≤ 880 * pp xs * 312^6 := by
        calc
          _ = 624 * (ps xs * 312^6) := by ring
          _ ≤ 624 * (pp xs * 313^6) := h1
          _ = 624*313^6 * pp xs := by ring
          _ ≤ 880*312^6 * pp xs := h2
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_right h3 (by norm_num)




private def hasDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then false else if p % d = 0 then true else hasDiv p f (d + 2)

private lemma hasDiv_spec {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → hasDiv p f d = true → False
  | 0, d, _, h => by simp [hasDiv] at h
  | f + 1, d, hd, h => by
    simp only [hasDiv] at h
    by_cases h1 : p < d * d
    · rw [if_pos h1] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : p % d = 0
      · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
        rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3
        · omega
        · have : d * 2 ≤ d * d := Nat.mul_le_mul_left d hd
          omega
      · rw [if_neg h2] at h
        exact hasDiv_spec hp f (d + 2) (by omega) h

private abbrev Fn := List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))

private def Ext (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) →
    ∀ E, E + 2 * pp (fs ++ ys) = ps (fs ++ ys) → E < 4000 → E % 12 = 6 → False

private def loopE (g : Fn) (fs : List (ℕ × ℕ)) (N S k p : ℕ) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, e, ws =>
    if 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k then some ws
    else match g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 ws with
      | none => none
      | some ws' => loopE g fs N S k p f (e + 1) ws'

private def loopP (g : Fn) (fs : List (ℕ × ℕ)) (N S k U : ℕ) :
    ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _ => none
  | f + 1, p, ws =>
    if (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨ 10 ^ 21 ≤ N * p ^ (k + 1) then
      some ws
    else if hasDiv p p 3 then loopP g fs N S k U f (p + 2) ws
    else match loopE g fs N S k p 64 1 ws with
      | none => none
      | some ws' => loopP g fs N S k U f (p + 2) ws'


private def ds315 : List ℕ := [1,3,5,7,9,15,21,35,45,63,105,315]
private lemma tail_gt_one {ys : List (ℕ × ℕ)} (hn : ys ≠ [])
    (h : ∀ y ∈ ys, y.1.Prime ∧ 0 < y.2) : 1 < pp ys := by
  cases ys with
  | nil => contradiction
  | cons y ys =>
    obtain ⟨hp,he⟩ := h y (by simp)
    have hpos := pp_pos ys (by intro x hx; exact (h x (by simp [hx])).1.pos)
    have h2 : 2 ≤ y.1^y.2 := hp.two_le.trans (Nat.le_self_pow he.ne' _)
    rw [pp_cons]
    exact lt_of_lt_of_le (by decide : 1 < 2) (h2.trans (Nat.le_mul_of_pos_right _ hpos))

private lemma prefix_deficient {fs ys : List (ℕ × ℕ)}
    (hpr : ∀ x ∈ fs++ys, x.1.Prime) (hpw : (fs++ys).Pairwise (fun x y => x.1 < y.1))
    (hy : ∀ y ∈ ys, 0 < y.2) (hne : ys ≠ [])
    (hdef : ∀ d ∈ (pp (fs++ys)).properDivisors, d.Deficient) : ps fs < 2*pp fs := by
  have ht := tail_gt_one hne (by intro x hx; exact ⟨hpr x (by simp [hx]),hy x hx⟩)
  have hm : 0 < pp fs := pp_pos fs (by intro x hx; exact (hpr x (by simp [hx])).pos)
  have hmem : pp fs ∈ (pp (fs++ys)).properDivisors := by
    rw [pp_append,Nat.mem_properDivisors]
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hm ht⟩
  have h := hdef _ hmem
  have hs : ∑ d ∈ (pp fs).divisors, d = ps fs := sigma_pp fs (by intro x hx; exact hpr x (by simp [hx])) (List.pairwise_append.mp hpw).1
  have hsplit : ∑ d ∈ (pp fs).divisors, d = (∑ d ∈ (pp fs).properDivisors, d) + pp fs := by
    rw [← Nat.insert_self_properDivisors hm.ne',Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  unfold Nat.Deficient at h
  omega


private def kBound (N start : ℕ) : ℕ :=
  2*((10^21/N)/start) + 2*((10^21/N)/start^2) + 1
private def natInvAux (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,_,_,_ => (0,0)
  | f+1,x,y,a,b => if y=0 then (x,a) else
    natInvAux M f y (x%y) b ((a+M-(x/y*b)%M)%M)
private def modReject (N S start E : ℕ) : Bool :=
  let D := 2*N-S
  let z := natInvAux D 128 S D 1 0
  let g := z.1
  let a := z.2
  let r := S*a%D
  let v := E*a%D
  decide (0 < g ∧ g ∣ S ∧ g ∣ D ∧ E%g ≠ 0) ||
    decide (r*kBound N start < v ∨ (v=0 ∧ 0 < r ∧ r*kBound N start < D))

private lemma modReject_sound {N S start E P K : ℕ} (hdef : S < 2*N)
    (hK : 0 < K) (hKb : K ≤ kBound N start) (hEq : E+(2*N-S)*P=S*K)
    (hok : modReject N S start E = true) : False := by
  let D := 2*N-S
  let z := natInvAux D 128 S D 1 0
  let g := z.1
  let a := z.2
  let r := S*a%D
  let v := E*a%D
  have hD : 0 < D := by dsimp [D]; omega
  have hEq' : E+D*P=S*K := hEq
  change (decide (0 < g ∧ g ∣ S ∧ g ∣ D ∧ E%g ≠ 0) ||
    decide (r*kBound N start < v ∨ (v=0 ∧ 0 < r ∧ r*kBound N start < D))) = true at hok
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hok
  rcases hok with ⟨hg,hgS,hgD,hEne⟩|hm
  · have h1 : g ∣ S*K := dvd_mul_of_dvd_left hgS _
    have h2 : g ∣ D*P := dvd_mul_of_dvd_left hgD _
    have hdiv : g ∣ E := by rw [show E=S*K-D*P by omega]; exact Nat.dvd_sub h1 h2
    exact hEne (Nat.mod_eq_zero_of_dvd hdiv)
  · have heq : E*a+D*(P*a)=(S*a)*K := by
      calc
        _ = (E+D*P)*a := by ring
        _ = S*K*a := by rw [hEq']
        _ = _ := by ring
    have hmod : (r*K)%D=v := by
      dsimp [r,v]
      rw [Nat.mod_mul_mod,← heq,Nat.add_mul_mod_self_left]
    have hmul : r*K ≤ r*kBound N start := Nat.mul_le_mul_left _ hKb
    rcases hm with hh|⟨hv,hr,hh⟩
    · have hlt : r*K < D := lt_trans (lt_of_le_of_lt hmul hh) (Nat.mod_lt _ hD)
      rw [Nat.mod_eq_of_lt hlt] at hmod
      omega
    · have hlt : r*K < D := lt_of_le_of_lt hmul hh
      rw [Nat.mod_eq_of_lt hlt,hv] at hmod
      exact (Nat.mul_pos hr hK).ne' hmod

private lemma rem2_bound {v w a b N start : ℕ} (hN : 0 < N) (hstart : 0 < start)
    (hv : start ≤ v) (hw : start ≤ w) (ha : 0 < a) (hb : 0 < b)
    (hsize : N*(v^a*w^b) < 10^21) (hpow : 10^21 ≤ N*start^4) :
    let P:=v^a*w^b; let K:=sigmaPE v a*sigmaPE w b-P;
    0 < K ∧ K ≤ kBound N start ∧ P+K=sigmaPE v a*sigmaPE w b := by
  have hvpos : 0 < v := by omega
  have hwpos : 0 < w := by omega
  have hab : a+b ≤ 3 := by
    by_contra h
    have hh : start^(a+b) ≤ v^a*w^b := by rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hv a) (Nat.pow_le_pow_left hw b)
    have h2 := (Nat.pow_le_pow_right hstart (show 4 ≤ a+b by omega)).trans hh
    have h3 := Nat.mul_le_mul_left N h2
    omega
  have ha2 : a ≤ 2 := by omega
  have hb2 : b ≤ 2 := by omega
  let L := (10^21:ℕ)/N
  have hL : v^a*w^b ≤ L := (Nat.le_div_iff_mul_le hN).mpr (by simpa [mul_comm] using hsize.le)
  have h1v : v^a*w^b/start ≤ L/start := Nat.div_le_div_right hL
  have h2v : v^a*w^b/start^2 ≤ L/start^2 := Nat.div_le_div_right hL
  have hL1 : 0 < start^2 := pow_pos hstart _
  change let P:=v^a*w^b; let K:=sigmaPE v a*sigmaPE w b-P; _
  interval_cases a <;> interval_cases b
  · simp only [sigmaPE,Nat.reduceAdd,pow_one,pow_zero,Nat.add_zero]
    have heq : (1+v)*(1+w)=v*w+v+w+1 := by ring
    rw [heq]
    have hvL : v ≤ L/start := (Nat.le_div_iff_mul_le hstart).mpr ((Nat.mul_le_mul_left v hw).trans (by simpa using hL))
    have hwL : w ≤ L/start := (Nat.le_div_iff_mul_le hstart).mpr ((Nat.mul_le_mul_left w hv).trans (by simpa [mul_comm] using hL))
    unfold kBound
    dsimp [L] at *
    omega
  · simp only [sigmaPE,Nat.reduceAdd,pow_one,pow_zero,Nat.add_zero]
    have heq : (1+v)*(1+w+w^2)=v*w^2+w^2+v*w+v+w+1 := by ring
    rw [heq]
    have hww : w^2 ≤ L/start := (Nat.le_div_iff_mul_le hstart).mpr (by
      calc
        _ ≤ w^2*v := Nat.mul_le_mul_left _ hv
        _ = v*w^2 := by ring
        _ ≤ L := by simpa using hL)
    have hvw : v*w ≤ L/start := (Nat.le_div_iff_mul_le hstart).mpr (by
      calc
        _ ≤ v*w*w := Nat.mul_le_mul_left _ hw
        _ = v*w^2 := by ring
        _ ≤ L := by simpa using hL)
    have hvL : v ≤ L/start^2 := (Nat.le_div_iff_mul_le hL1).mpr (by
      calc
        _ ≤ v*w^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)
        _ ≤ L := by simpa using hL)
    have hwL : w ≤ L/start^2 := (Nat.le_div_iff_mul_le hL1).mpr (by calc
        _ = w*(start*start) := by ring
        _ ≤ w*(v*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hv hw)
        _ = v*w^2 := by ring
        _ ≤ L := by simpa using hL)
    unfold kBound
    dsimp [L] at *
    omega
  · simp only [sigmaPE,Nat.reduceAdd,pow_one,pow_zero,Nat.add_zero]
    have heq : (1+v+v^2)*(1+w)=v^2*w+v^2+v*w+v+w+1 := by ring
    rw [heq]
    have hvv : v^2 ≤ L/start := (Nat.le_div_iff_mul_le hstart).mpr (by
      calc
        _ ≤ v^2*w := Nat.mul_le_mul_left _ hw
        _ ≤ L := by simpa using hL)
    have hvw : v*w ≤ L/start := (Nat.le_div_iff_mul_le hstart).mpr (by
      calc
        _ ≤ v*w*v := Nat.mul_le_mul_left _ hv
        _ = v^2*w := by ring
        _ ≤ L := by simpa using hL)
    have hwL : w ≤ L/start^2 := (Nat.le_div_iff_mul_le hL1).mpr (by
      calc
        _ ≤ w*v^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv 2)
        _ = v^2*w := by ring
        _ ≤ L := by simpa using hL)
    have hvL : v ≤ L/start^2 := (Nat.le_div_iff_mul_le hL1).mpr (by calc
        _ = v*(start*start) := by ring
        _ ≤ v*(v*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hv hw)
        _ = v^2*w := by ring
        _ ≤ L := by simpa using hL)
    unfold kBound
    dsimp [L] at *
    omega
  · omega

private def baseT (x : ℕ) : Bool := decide (x ≤ 624 ∧ x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 310 ∧ x ≠ 311 ∧ x ≠ 312 ∧ x ≠ 313 ∧ x ≠ 314 ∧ x ≠ 317 ∧ x ≠ 622)

private lemma baseT_sound {x : ℕ} (h : baseT x=true) : ∃ T ⊆ (315:ℕ).divisors, ∑ d∈T,d=x := by
  have hnd : ds315.reverse.Nodup := by decide
  have hi : subsetSumIvs ds315.reverse=[(0,1),(3,306),(308,309),(315,316),(318,621),(623,624)] := by decide +kernel
  have hsub : ds315.reverse.toFinset ⊆ (315:ℕ).divisors := by decide
  have hv := validIvs_sub hsub (validIvs_subsetSumIvs _ hnd)
  rw [hi] at hv
  simp only [baseT,decide_eq_true_eq] at h
  by_cases h1 : x ≤ 1
  · exact hv (0,1) (by simp) x (by omega) h1
  by_cases h2 : x ≤ 306
  · exact hv (3,306) (by simp) x (by omega) h2
  by_cases h3 : x ≤ 309
  · exact hv (308,309) (by simp) x (by omega) h3
  by_cases h4 : x ≤ 316
  · exact hv (315,316) (by simp) x (by omega) h4
  by_cases h5 : x ≤ 621
  · exact hv (318,621) (by simp) x (by omega) h5
  · exact hv (623,624) (by simp) x (by omega) (by omega)

private def reachSeq : List (ℕ × ℕ) → ℕ → Bool
  | [],x => baseT x
  | p::ps,x => (List.range (x/p.1+1)).any (fun i => baseT i && reachSeq ps (x-p.1*i))

private lemma ndvd315' {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : ¬p ∣ 315 := by
  intro hd
  have h' : p ∣ 3^2*5*7 := by norm_num; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp h' with h|h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h|h
    · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by norm_num) h; omega
  · have := Nat.le_of_dvd (by norm_num) h; omega

private lemma reach_sound : ∀ (ps : List (ℕ × ℕ)) (x : ℕ),
    (∀ y∈ps, y.1.Prime ∧ 7 < y.1 ∧ 0 < y.2) →
    ps.Pairwise (fun y z=>y.1 < z.1) → reachSeq ps x=true →
    ∃ T ⊆ (315*pp ps).divisors, ∑ d∈T,d=x
  | [],x,_,_,h => by simpa [reachSeq,pp] using baseT_sound h
  | (p,e)::ps,x,hr,hpw,h => by
    obtain ⟨hp,hp7,he⟩ := hr (p,e) (by simp)
    simp only [reachSeq,List.any_eq_true,List.mem_range,Bool.and_eq_true] at h
    obtain ⟨i,hi,hT,hR⟩ := h
    change i < x/p+1 at hi
    have hp' : 0 < p := hp.pos
    have hix : p*i ≤ x := by
      have hh : i ≤ x/p := by omega
      have hm := (Nat.le_div_iff_mul_le hp').mp hh
      simpa [mul_comm] using hm
    obtain ⟨U,hU,hu⟩ := baseT_sound hT
    have hr' : ∀ y∈ps,y.1.Prime ∧ 7 < y.1 ∧ 0 < y.2 := by intro y hy; exact hr y (by simp [hy])
    have hpw' := (List.pairwise_cons.mp hpw).2
    obtain ⟨V,hV,hv⟩ := reach_sound ps (x-p*i) hr' hpw' hR
    have hcop := coprime_prod_prime_pow hp (l:=ps) (by
      intro y hy; exact ⟨(hr' y hy).1,(List.pairwise_cons.mp hpw).1 y hy⟩)
    have hnd : ¬p ∣ 315*pp ps := by
      intro hd
      rcases (Nat.Prime.dvd_mul hp).mp hd with hd|hd
      · exact ndvd315' hp hp7 hd
      · exact hp.coprime_iff_not_dvd.mp hcop hd
    have hn : 0 < 315*pp ((p,e)::ps) := Nat.mul_pos (by decide) (pp_pos _ (by intro z hz; exact (hr z hz).1.pos))
    have hdis : Disjoint V (U.image (fun z=>p*z)) := Finset.disjoint_left.mpr (by
      intro z hz hz'
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz'
      exact hnd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp (hV hz)).1))
    refine ⟨V ∪ U.image (fun z=>p*z),?_,?_⟩
    · intro z hz
      apply Nat.mem_divisors.mpr
      refine ⟨?_,hn.ne'⟩
      rcases Finset.mem_union.mp hz with hz|hz
      · have h1 : 315*pp ps ∣ 315*pp ((p,e)::ps) := ⟨p^e,by rw [pp_cons]; ring⟩
        exact dvd_trans (Nat.mem_divisors.mp (hV hz)).1 h1
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        have h1 : p*315 ∣ 315*pp ((p,e)::ps) := by
          obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
          refine ⟨p^k*pp ps,?_⟩; rw [pp_cons,pow_succ]; ring
        exact dvd_trans (Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hU hy)).1) h1
    · rw [Finset.sum_union hdis,Finset.sum_image (fun x _ y _ h=>Nat.eq_of_mul_eq_mul_left hp.pos h),← Finset.mul_sum,hu,hv]
      change x-p*i+p*i=x
      exact Nat.sub_add_cancel hix


private def ExtH (holes : List ℕ) (fs : List (ℕ × ℕ)) (start U k : ℕ) : Prop :=
  ∀ ys : List (ℕ × ℕ), (U = 0 ∨ ∀ x ∈ ys.head?, x.1 < U) →
    ys.foldr F (fun _ => True) start → ys.length = k →
    (∀ x ∈ fs ++ ys, x.1.Prime) → (fs ++ ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ ys) < 10 ^ 21 → (pp (fs ++ ys)).Weird →
    (∀ d ∈ (pp (fs ++ ys)).properDivisors, d.Deficient) →
    ∀ E, E ∈ holes → E + 2 * pp (fs ++ ys) = ps (fs ++ ys) → E < 4000 → E % 12 = 6 → False

private def SoundH (holes : List ℕ) (g : Fn) (k : ℕ) : Prop :=
  ∀ fs N S start U ws ws', g fs N S start U ws = some ws' → N = pp fs → S = ps fs →
    (∀ x ∈ fs, 0 < x.2) → start % 2 = 1 → 3 ≤ start → ExtH holes fs start U k

private lemma loopE_soundH {holes : List ℕ} {g : Fn} {k : ℕ} (hg : SoundH holes g k) {fs : List (ℕ × ℕ)} {N S p : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) (hp : p % 2 = 1) (hp3 : 3 ≤ p) :
    ∀ f e ws ws', 1 ≤ e → loopE g fs N S k p f e ws = some ws' →
    ∀ a ys, e ≤ a → ys.foldr F (fun _ => True) (p + 2) → ys.length = k →
    (∀ x ∈ fs ++ (p, a) :: ys, x.1.Prime) → (fs ++ (p, a) :: ys).Pairwise (fun x y => x.1 < y.1) →
    pp (fs ++ (p, a) :: ys) < 10 ^ 21 → (pp (fs ++ (p, a) :: ys)).Weird →
    (∀ d ∈ (pp (fs ++ (p, a) :: ys)).properDivisors, d.Deficient) →
    ∀ E, E ∈ holes → E + 2 * pp (fs ++ (p, a) :: ys) = ps (fs ++ (p, a) :: ys) → E < 4000 → E % 12 = 6 → False := by
  intro f
  induction f with
  | zero => intro e ws ws' _ h; simp [loopE] at h
  | succ f ih =>
    intro e ws ws' he h a ys hea hF hlen hpr hpw hlt hW hD E hHole hE hSmall hMod
    simp only [loopE] at h
    by_cases hbig : 10 ^ 21 ≤ N * p ^ e * (p + 2) ^ k
    · have h1 : (p + 2) ^ k ≤ pp ys := by
        have h0 := tail_size ys (fun y hy => foldr_all ys (p + 2) hF y hy)
        rwa [hlen] at h0
      have h2 : p ^ e ≤ p ^ a := Nat.pow_le_pow_right (by omega) hea
      have h3 : pp (fs ++ (p, a) :: ys) = N * (p ^ a * pp ys) := by rw [pp_append, pp_cons, hN]
      have h4 : N * p ^ e * (p + 2) ^ k ≤ N * (p ^ a * pp ys) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1)
      omega
    · rw [if_neg hbig] at h
      cases hres : g (fs ++ [(p, e)]) (N * p ^ e) (S * sigmaPE p e) (p + 2) 0 ws with
      | none => rw [hres] at h; simp at h
      | some ws'' =>
        rw [hres] at h
        simp only at h
        rcases Nat.eq_or_lt_of_le hea with rfl | hlt'
        · have hext := hg _ _ _ _ _ _ _ hres
            (by rw [pp_append, pp_cons, pp_nil, hN]; ring)
            (by rw [ps_append, ps_cons, ps_nil, hS]; ring)
            (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpos x hx
              · simp only [List.mem_singleton] at hx
                subst hx
                show 0 < e
                omega)
            (by omega) (by omega)
          have heq : fs ++ [(p, e)] ++ ys = fs ++ (p, e) :: ys := by simp
          have h5 := hext ys (Or.inl rfl) hF hlen
          rw [heq] at h5
          exact h5 hpr hpw hlt hW hD E hHole hE hSmall hMod
        · exact ih (e + 1) ws'' ws' (by omega) h a ys hlt' hF hlen hpr hpw hlt hW hD E hHole hE hSmall hMod

private lemma loopP_soundH {holes : List ℕ} {g : Fn} {k : ℕ} (hg : SoundH holes g k) {fs : List (ℕ × ℕ)} {N S U : ℕ}
    (hN : N = pp fs) (hS : S = ps fs) (hpos : ∀ x ∈ fs, 0 < x.2) :
    ∀ f p ws ws', p % 2 = 1 → 3 ≤ p → loopP g fs N S k U f p ws = some ws' → ExtH holes fs p U (k + 1) := by
  intro f
  induction f with
  | zero => intro p ws ws' _ _ h; simp [loopP] at h
  | succ f ih =>
    intro p ws ws' hp hp3 h ys hU hF hlen hpr hpw hlt hW hD E hHole hE hSmall hMod
    rcases ys with _ | ⟨⟨q, a⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k := by simpa using hlen
    have hF0 := hF
    simp only [List.foldr_cons, F] at hF0
    obtain ⟨hpq, h2q, hqp, hqodd, ha, hF'⟩ := hF0
    simp only [loopP] at h
    have hall : ∀ y ∈ (q, a) :: ys, p ≤ y.1 ∧ 0 < y.2 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hpq, ha⟩
      · have h4 := foldr_all ys (q + 2) hF' y hy
        have h5 := h4.1
        exact ⟨by omega, h4.2⟩
    have hn : pp (fs ++ (q, a) :: ys) = N * pp ((q, a) :: ys) := by rw [pp_append, hN]
    by_cases hstop : (U ≠ 0 ∧ U ≤ p) ∨ S * p ^ (k + 1) ≤ 2 * N * (p - 1) ^ (k + 1) ∨
        10 ^ 21 ≤ N * p ^ (k + 1)
    · rcases hstop with ⟨hU0, hUp⟩ | hcap | hsize
      · rcases hU with h0 | hU
        · exact hU0 h0
        · have h4 := hU (q, a) (by simp)
          simp only at h4 hpq
          omega
      · have hnpos : 0 < pp (fs ++ (q, a) :: ys) := pp_pos _ (fun x hx => (hpr x hx).pos)
        have hab := two_lt_sigma hnpos hW
        rw [sigma_pp _ hpr hpw, ps_append, ← hS, hn] at hab
        have hr := tail_ratio (p := p) (by omega) ((q, a) :: ys) (fun y hy => (hall y hy).1)
        rw [List.length_cons, hlen'] at hr
        have hpow : 0 < (p - 1) ^ (k + 1) := pow_pos (by omega) _
        have h4 : S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1) ≤
            2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by
          calc S * ps ((q, a) :: ys) * (p - 1) ^ (k + 1)
              = S * (ps ((q, a) :: ys) * (p - 1) ^ (k + 1)) := by ring
            _ ≤ S * (pp ((q, a) :: ys) * p ^ (k + 1)) := Nat.mul_le_mul_left _ hr
            _ = (S * p ^ (k + 1)) * pp ((q, a) :: ys) := by ring
            _ ≤ (2 * N * (p - 1) ^ (k + 1)) * pp ((q, a) :: ys) := Nat.mul_le_mul_right _ hcap
            _ = 2 * (N * pp ((q, a) :: ys)) * (p - 1) ^ (k + 1) := by ring
        have h5 := Nat.le_of_mul_le_mul_right h4 hpow
        omega
      · have h1 := tail_size ((q, a) :: ys) hall
        rw [List.length_cons, hlen'] at h1
        have h4 : N * p ^ (k + 1) ≤ N * pp ((q, a) :: ys) := Nat.mul_le_mul_left _ h1
        omega
    · rw [if_neg hstop] at h
      try simp only at hpq h2q hqp hqodd ha
      have hcase : q = p ∨ p + 2 ≤ q := by obtain ⟨j, hj⟩ := hqodd; omega
      have hF2 : p + 2 ≤ q → ((q, a) :: ys).foldr F (fun _ => True) (p + 2) := by
        intro h2
        simp only [List.foldr_cons, F]
        exact ⟨h2, h2q, hqp, hqodd, ha, hF'⟩
      by_cases hd : hasDiv p p 3 = true
      · rw [if_pos hd] at h
        rcases hcase with rfl | h2
        · exact hasDiv_spec hqp _ _ (by norm_num) hd
        · exact ih (p + 2) ws ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr hpw
            hlt hW hD E hHole hE hSmall hMod
      · rw [if_neg hd] at h
        cases hres : loopE g fs N S k p 64 1 ws with
        | none => rw [hres] at h; simp at h
        | some ws'' =>
          rw [hres] at h
          simp only at h
          rcases hcase with rfl | h2
          · exact loopE_soundH hg hN hS hpos hp hp3 64 1 ws ws'' le_rfl hres a ys ha hF' hlen' hpr
              hpw hlt hW hD E hHole hE hSmall hMod
          · exact ih (p + 2) ws'' ws' (by omega) (by omega) h ((q, a) :: ys) hU (hF2 h2) hlen hpr
              hpw hlt hW hD E hHole hE hSmall hMod



private def prefixOK (fs : List (ℕ × ℕ)) (N : ℕ) : Bool :=
  (fs.drop 3).all (fun x=>decide (7 < x.1)) && decide (315*pp (fs.drop 3) ∣ N)
private def quickOK (holes : List ℕ) (fs : List (ℕ × ℕ)) (N : ℕ) : Bool :=
  holes.all (fun x=>reachSeq (fs.drop 3) x) && prefixOK fs N

private lemma reachPrefix {fs ys : List (ℕ × ℕ)} {N E : ℕ}
    (hN : N=pp fs) (hpos : ∀ x∈fs,0 < x.2)
    (hpr : ∀ x∈fs++ys,x.1.Prime) (hpw : (fs++ys).Pairwise (fun x y=>x.1 < y.1))
    (hy : ∀ x∈ys,0 < x.2) (hne : ys ≠[]) (hvalid : prefixOK fs N=true)
    (hr : reachSeq (fs.drop 3) E=true) : ∃ T⊆(pp (fs++ys)).properDivisors, ∑ d∈T,d=E := by
  simp only [prefixOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hvalid
  obtain ⟨T,hT,hTs⟩ := reach_sound (fs.drop 3) E (by
    intro x hx
    have hx' := List.mem_of_mem_drop hx
    exact ⟨hpr x (by simp [hx']),hvalid.1 x hx,hpos x hx'⟩)
    ((List.pairwise_append.mp hpw).1.drop) hr
  have htail := tail_gt_one hne (by intro x hx; exact ⟨hpr x (by simp [hx]),hy x hx⟩)
  have hnpos : 0 < N := by rw [hN]; exact pp_pos _ (by intro x hx; exact (hpr x (by simp [hx])).pos)
  have hn : pp (fs++ys)=N*pp ys := by rw [pp_append,hN]
  have hlt : N < pp (fs++ys) := by rw [hn]; exact lt_mul_of_one_lt_right hnpos htail
  refine ⟨T,?_,hTs⟩
  intro d hd
  have hd' := dvd_trans (Nat.mem_divisors.mp (hT hd)).1 hvalid.2
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd' (hn ▸ dvd_mul_right N _),lt_of_le_of_lt (Nat.le_of_dvd hnpos hd') hlt⟩

private lemma quickOK_sound {holes : List ℕ} {fs : List (ℕ × ℕ)} {N start U k : ℕ}
    (hk : 0 < k) (hN : N=pp fs) (hpos : ∀ x∈fs,0 < x.2) (hok : quickOK holes fs N=true) : ExtH holes fs start U k := by
  intro ys _ hF hlen hpr hpw hlt hW hDef E hHole hE hSmall hMod
  have hne : ys ≠[] := by intro h; rw [h] at hlen; simp at hlen; omega
  simp only [quickOK,Bool.and_eq_true,List.all_eq_true] at hok
  obtain ⟨T,hT,hTs⟩ := reachPrefix hN hpos hpr hpw (by intro x hx; exact (foldr_all ys start hF x hx).2) hne hok.2 (hok.1 E hHole)
  have hnpos := pp_pos _ (by intro x hx; exact (hpr x hx).pos)
  apply hW.2 (pseudoperfect_of_complement hnpos (two_lt_sigma hnpos hW) hT ?_)
  rw [sigma_pp _ hpr hpw,hTs]; omega

private def lastHOK (holes : List ℕ) (fs : List (ℕ × ℕ)) (N S start : ℕ) : Bool :=
  if 2*N ≤ S then true else
  decide (0 < N ∧ 0 < start ∧ 10^21 ≤ N*start^4) && prefixOK fs N &&
    holes.all (fun E => modReject N S start E || reachSeq (fs.drop 3) E)

private lemma lastH_sound {holes : List ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ}
    (hN : N=pp fs) (hS : S=ps fs) (hpos : ∀ x∈fs,0 < x.2)
    (hok : lastHOK holes fs N S start=true) : ExtH holes fs start U 2 := by
  intro ys hU hF hlen hpr hpw hlt hW hDef E hHole hE hSmall hMod
  rcases ys with _|⟨⟨v,a⟩,ys⟩
  · simp at hlen
  rcases ys with _|⟨⟨w,b⟩,ys⟩
  · simp at hlen
  have heq : ys=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hlen; omega)
  subst ys
  have hF' := hF
  simp only [List.foldr_cons,List.foldr_nil,F] at hF
  obtain ⟨hv,_,hpv,_,ha,hw,_,hpw',_,hb,_⟩ := hF
  have hdef := prefix_deficient hpr hpw (by simp [ha,hb]) (by simp) hDef
  rw [← hN,← hS] at hdef
  simp only [lastHOK,if_neg (show ¬2*N ≤ S by omega),Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hok
  obtain ⟨⟨⟨hNp,hstart,hpow⟩,hvalid⟩,hcov⟩ := hok
  let P := v^a*w^b
  let K := sigmaPE v a*sigmaPE w b-P
  have hn : pp (fs++[(v,a),(w,b)])=N*P := by simp [pp_append,pp_cons,pp_nil,hN,P]
  have hs : ps (fs++[(v,a),(w,b)])=S*(sigmaPE v a*sigmaPE w b) := by simp [ps_append,ps_cons,ps_nil,hS]
  have hsz : N*P < 10^21 := by rwa [hn] at hlt
  obtain ⟨hK,hKb,hPK⟩ := rem2_bound hNp hstart hv (by omega : start ≤ w) ha hb hsz hpow
  change 0 < K at hK; change K ≤ kBound N start at hKb; change P+K=sigmaPE v a*sigmaPE w b at hPK
  have hEq : E+(2*N-S)*P=S*K := by
    have hE2 : E+2*N*P=S*(P+K) := by rw [hPK]; rw [hn,hs] at hE; simpa [mul_assoc] using hE
    have he : (2*N-S+S)*P=2*N*P := by rw [Nat.sub_add_cancel hdef.le]
    rw [Nat.add_mul] at he
    rw [Nat.mul_add] at hE2
    omega
  have hEknown := hcov E hHole
  simp only [Bool.or_eq_true] at hEknown
  rcases hEknown with hM|hR
  · exact modReject_sound hdef hK hKb hEq hM
  · obtain ⟨T,hT,hTs⟩ := reachPrefix hN hpos hpr hpw (by simp [ha,hb]) (by simp) hvalid hR
    have hnpos := pp_pos _ (by intro x hx; exact (hpr x hx).pos)
    apply hW.2 (pseudoperfect_of_complement hnpos (two_lt_sigma hnpos hW) hT ?_)
    rw [sigma_pp _ hpr hpw,hTs]; omega

private def keepHoles (holes : List ℕ) (fs : List (ℕ × ℕ)) : List ℕ :=
  if fs.length ≤ 4 then holes else holes.filter (fun E=> !(reachSeq (fs.drop 3) E))

private def goAux : ℕ → List ℕ → Fn
  | 0,_ => fun _ _ _ _ _ _ => none
  | 1,_ => fun _ _ _ _ _ _ => none
  | 2,holes => fun fs N S start _ ws => if lastHOK holes fs N S start then some ws else none
  | k+3,holes => fun fs N S start U ws =>
    if 2*N ≤ S then some ws else
    if prefixOK fs N then
      let kept:=keepHoles holes fs
      if kept.isEmpty then some ws else loopP (goAux (k+2) kept) fs N S (k+2) U 100000 start ws
    else none

private def goH (holes : List ℕ) (k : ℕ) : Fn := goAux k holes

private lemma goAux_sound : ∀ k holes, SoundH holes (goAux k holes) k
  | 0,_ => by intro fs N S start U ws ws' h; simp [goAux] at h
  | 1,_ => by intro fs N S start U ws ws' h; simp [goAux] at h
  | 2,holes => by
    intro fs N S start U ws ws' h hN hS hpos hodd h3
    have hlast : lastHOK holes fs N S start=true := by by_contra hh; simp [goAux,hh] at h
    exact lastH_sound hN hS hpos hlast
  | k+3,holes => by
    intro fs N S start U ws ws' h hN hS hpos hodd h3
    by_cases hbad : 2*N ≤ S
    · intro ys hU hF hlen hpr hpw hlt hW hD E hHole hE hSmall hMod
      have hpre := prefix_deficient hpr hpw (by intro x hx; exact (foldr_all ys start hF x hx).2) (by intro h0; simp [h0] at hlen) hD
      rw [← hN,← hS] at hpre; omega
    have hv : prefixOK fs N=true := by by_contra hh; simp [goAux,hbad,hh] at h
    intro ys hU hF hlen hpr hpw hlt hW hD E hHole hE hSmall hMod
    by_cases hr : reachSeq (fs.drop 3) E=true
    · obtain ⟨T,hT,hTs⟩ := reachPrefix hN hpos hpr hpw (by intro x hx; exact (foldr_all ys start hF x hx).2)
        (by intro hnil; simp [hnil] at hlen) hv hr
      have hnpos := pp_pos _ (by intro x hx; exact (hpr x hx).pos)
      apply hW.2 (pseudoperfect_of_complement hnpos (two_lt_sigma hnpos hW) hT ?_)
      rw [sigma_pp _ hpr hpw,hTs]; omega
    · let kept := keepHoles holes fs
      have hm : E∈kept := by
        by_cases hs : fs.length ≤ 4
        · simpa [kept,keepHoles,hs] using hHole
        · simp only [kept,keepHoles,if_neg hs,List.mem_filter,Bool.not_eq_true']
          exact ⟨hHole,by simpa using hr⟩
      have hn : kept.isEmpty=false := by
        cases hL:kept with
        | nil => simp [hL] at hm
        | cons x xs => rfl
      have h' : loopP (goAux (k+2) kept) fs N S (k+2) U 100000 start ws=some ws' := by
        simpa [goAux,hbad,hv,← show kept=keepHoles holes fs by rfl,hn] using h
      exact (loopP_soundH (goAux_sound (k+2) kept) hN hS hpos 100000 start ws ws' hodd h3 h') ys hU hF hlen hpr hpw hlt hW hD E hm hE hSmall hMod

private lemma goH_sound (holes : List ℕ) (k : ℕ) : SoundH holes (goH holes k) k := goAux_sound k holes

private lemma runH {holes : List ℕ} {k : ℕ} {fs : List (ℕ × ℕ)} {N S start U : ℕ}
    (h : (goH holes k fs N S start U []).isSome=true) (hN : N=pp fs) (hS : S=ps fs)
    (hpos : ∀ x∈fs,0 < x.2) (hodd : start%2=1) (h3 : 3 ≤ start) : ExtH holes fs start U k := by
  obtain ⟨ws',h'⟩ := Option.isSome_iff_exists.mp h
  exact goH_sound holes k fs N S start U [] ws' h' hN hS hpos hodd h3

private def firstReach (p x : ℕ) : Bool :=
  (baseT (x/p) && baseT (x%p)) || (decide (0 < x/p) && baseT (x/p-1) && baseT (x%p+p))
private def firstHoles (p : ℕ) : List ℕ :=
  ((List.range 333).map (fun i=>6+12*i)).filter (fun x=> !(firstReach p x))

private lemma firstReach_sound {p x : ℕ} (hp : 0 < p) (h : firstReach p x=true) : reachSeq [(p,1)] x=true := by
  simp only [firstReach,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [reachSeq,List.any_eq_true,List.mem_range,Bool.and_eq_true,Prod.fst]
  have hdm := Nat.div_add_mod x p
  rcases h with ⟨h1,h2⟩|⟨⟨hpos,h1⟩,h2⟩
  · refine ⟨x/p,by omega,h1,?_⟩
    rw [show x-p*(x/p)=x%p by omega]; exact h2
  · refine ⟨x/p-1,by omega,h1,?_⟩
    have hh : p*(x/p-1)=p*(x/p)-p := by rw [Nat.mul_sub,mul_one]
    rw [hh,show x-(p*(x/p)-p)=x%p+p by
      have h3 := Nat.mul_le_mul_left p hpos; simp at h3; omega]
    exact h2

private lemma firstHoles_spec {p E : ℕ} (hp : 0 < p) (hE : E < 4000) (hM : E%12=6) :
    E∈firstHoles p ∨ reachSeq [(p,1)] E=true := by
  by_cases hr : firstReach p E=true
  · exact Or.inr (firstReach_sound hp hr)
  · left
    simp only [firstHoles,List.mem_filter,List.mem_map,List.mem_range,Bool.not_eq_true']
    exact ⟨⟨E/12,by omega,by omega⟩,by simpa using hr⟩

private theorem smallPeel {p : ℕ} {holes : List ℕ}
    (hlo : 313 ≤ p) (hhi : p < 541) (hpodd : p%2=1) (hholes : holes=firstHoles p)
    (h1 : ∀ e, 0 < e → e ≤ 2 → ExtH holes ([(3,2),(5,1),(7,1),(p,e)]) (p+2) 0 5) :
    Ext [(3,2),(5,1),(7,1)] p (p+2) 6 := by
  intro ys hU hF hlen hpr hpw hsz hW hDef E hE hSmall hMod
  rcases ys with _|⟨⟨q,a⟩,ys⟩
  · simp at hlen
  simp only [List.foldr_cons,F] at hF
  obtain ⟨hqlo,_,hq,hqo,ha,hF⟩ := hF
  have hqhi : q < p+2 := by rcases hU with h|h; omega; exact h (q,a) (by simp)
  have heq : q=p := by obtain ⟨k,hk⟩ := hqo; omega
  subst q
  have hlen' : ys.length=5 := by simpa using hlen
  have hlim : a ≤ 2 := by
    by_contra hh
    have ha3 := Nat.pow_le_pow_right hq.pos (show 3 ≤ a by omega)
    have htail := tail_size ys (foldr_all ys (p+2) hF)
    rw [hlen'] at htail
    have hpow : (313:ℕ)^8 ≤ p^a*pp ys := by
      rw [show (8:ℕ)=3+5 by decide,pow_add]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left hlo 3).trans ha3) ((Nat.pow_le_pow_left (by omega : 313 ≤ p+2) 5).trans htail)
    have hhbig : 315*313^8 ≤ pp ([(3,2),(5,1),(7,1)]++(p,a)::ys) := by
      rw [pp_append,pp_cons]
      exact Nat.mul_le_mul_left 315 hpow
    exact (not_lt_of_ge ((show (10:ℕ)^21 ≤ 315*313^8 by norm_num).trans hhbig)) hsz
  have hsimp : [(3,2),(5,1),(7,1)]++(p,a)::ys=[(3,2),(5,1),(7,1),(p,a)]++ys := by rfl
  rw [hsimp] at hpr hpw hsz hW hDef hE
  rcases firstHoles_spec (p:=p) (E:=E) hq.pos hSmall hMod with hHole|hReach
  · rw [← hholes] at hHole
    exact h1 a ha hlim ys (Or.inl rfl) hF hlen' hpr hpw hsz hW hDef E hHole hE hSmall hMod
  · have hN : 315*p^a=pp [(3,2),(5,1),(7,1),(p,a)] := by simp [pp]; ring
    have hValid : prefixOK [(3,2),(5,1),(7,1),(p,a)] (315*p^a)=true := by
      simp [prefixOK,pp,show 7 < p by omega]
    have hReach' : reachSeq ([(3,2),(5,1),(7,1),(p,a)].drop 3) E=true := by
      simpa [reachSeq] using hReach
    have hpos : ∀ x∈([(3,2),(5,1),(7,1),(p,a)] : List (ℕ×ℕ)),0 < x.2 := by simp [ha]
    obtain ⟨T,hT,hTs⟩ := reachPrefix hN hpos hpr hpw (by intro x hx; exact (foldr_all ys (p+2) hF x hx).2)
      (by intro hnil; simp [hnil] at hlen') hValid hReach'
    have hnpos := pp_pos _ (by intro x hx; exact (hpr x hx).pos)
    apply hW.2 (pseudoperfect_of_complement hnpos (two_lt_sigma hnpos hW) hT ?_)
    rw [sigma_pp _ hpr hpw,hTs]; omega


private theorem ext_splitH {holes : List ℕ} {fs : List (ℕ × ℕ)} {s m U k : ℕ}
    (h1 : ExtH holes fs s m k) (h2 : ExtH holes fs m U k) : ExtH holes fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _|⟨y,ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y::ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y::ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons,F] at hF ⊢
      exact ⟨by omega,hF.2⟩

private lemma peelH {holes : List ℕ} {fs : List (ℕ × ℕ)} {p k : ℕ}
    (hpodd : p%2=1) (hsize : 10^21 ≤ pp fs*p^3*(p+2)^k)
    (h3 : ∀ e, 0 < e→e ≤ 2→ExtH holes (fs++[(p,e)]) (p+2) 0 k) : ExtH holes fs p (p+2) (k+1) := by
  intro ys hU hF hlen hpr hpw hlt hW hDef E hHole hE hSmall hMod
  rcases ys with _|⟨⟨q,a⟩,ys⟩
  · simp at hlen
  simp only [List.foldr_cons,F] at hF
  obtain ⟨hlo,_,hq,hodd,ha,hF⟩ := hF
  have hhi : q < p+2 := by rcases hU with h|h; omega; exact h (q,a) (by simp)
  have heq : q=p := by obtain ⟨i,hi⟩ := hodd; omega
  subst q
  have hlen' : ys.length=k := by simpa using hlen
  have hlim : a ≤ 2 := by
    by_contra hh
    have h1 := Nat.pow_le_pow_right hq.pos (show 3 ≤ a by omega)
    have h2 := tail_size ys (foldr_all ys (p+2) hF)
    rw [hlen'] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left (pp fs) h1) h2
    rw [pp_append,pp_cons] at hlt
    rw [← Nat.mul_assoc] at hlt
    omega
  have hsimp : fs++(p,a)::ys=(fs++[(p,a)])++ys := by simp
  rw [hsimp] at hpr hpw hlt hW hDef hE
  exact h3 a ha hlim ys (Or.inl rfl) hF hlen' hpr hpw hlt hW hDef E hHole hE hSmall hMod

private def fitsInterval : List ℕ → ℕ → Bool
  | [], _ => true
  | x::xs, len => decide (x ≤ len+xs.sum) && fitsInterval xs len

private lemma growInterval {S : Finset ℕ} {rest : List ℕ} {lo hi : ℕ}
    (hbase : ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ S, ∑ d ∈ T, d=t)
    (hrest : rest.Nodup) (hdis : ∀ x ∈ rest, x ∉ S)
    (hlo : lo ≤ hi) (hfit : fitsInterval rest (hi+1-lo) = true) :
    ∀ t, lo ≤ t → t ≤ hi+rest.sum → ∃ T ⊆ (S ∪ rest.toFinset), ∑ d ∈ T, d=t := by
  induction rest with
  | nil =>
    intro t h1 h2
    obtain ⟨T,hT,hTs⟩ := hbase t h1 (by simpa using h2)
    exact ⟨T,hT.trans (Finset.subset_union_left),hTs⟩
  | cons x xs ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hrest
    simp only [fitsInterval,Bool.and_eq_true,decide_eq_true_eq] at hfit
    intro t h1 h2
    have ht : ∀ u, lo ≤ u → u ≤ hi+xs.sum → ∃ T ⊆ (S ∪ xs.toFinset), ∑ d ∈ T, d=u :=
      ih hnd (by intro y hy; exact hdis y (by simp [hy])) hfit.2
    have hsub : S ∪ xs.toFinset ⊆ S ∪ (x::xs).toFinset := by simp
    by_cases hu : t ≤ hi+xs.sum
    · obtain ⟨T,hT,hTs⟩ := ht t h1 hu
      exact ⟨T,hT.trans hsub,hTs⟩
    · obtain ⟨T,hT,hTs⟩ := ht (t-x) (by omega) (by simp at h2; omega)
      have hnot : x ∉ T := by
        intro hx
        rcases Finset.mem_union.mp (hT hx) with hx|hx
        · exact hdis x (by simp) hx
        · exact hn (List.mem_toFinset.mp hx)
      refine ⟨insert x T,Finset.insert_subset_iff.mpr ⟨by simp,hT.trans hsub⟩,?_⟩
      rw [Finset.sum_insert hnot,hTs]; omega


private def badR (r : ℕ) : Prop := r=307 ∨ r=310 ∨ r=311 ∨ r=312 ∨ r=313 ∨ r=314 ∨ r=317
private abbrev goodZ (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ 624 ∧ x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 310 ∧ x ≠ 311 ∧ x ≠ 312 ∧ x ≠ 313 ∧ x ≠ 314 ∧ x ≠ 317 ∧ x ≠ 622
private abbrev goodK (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ 306 ∧ x ≠ 2

private lemma goodZ_nat {x : ℤ} (h : goodZ x) : baseT x.toNat=true := by
  simp only [goodZ] at h
  simp only [baseT,decide_eq_true_eq]
  omega
private lemma goodK_nat {x : ℤ} (h : goodK x) : x.toNat ≤ 306 ∧ baseT x.toNat=true := by
  simp only [goodK] at h
  simp only [baseT,decide_eq_true_eq]
  omega

private lemma coeff_easy {p k r : ℕ} (hp : p.Prime) (hplo : 313 ≤ p) (hphi : p < 541)
    (hk1 : 4 ≤ k) (hk2 : k ≤ 306) (hr : r < p) (hbad : ¬badR r) :
    ∃ a c, k*p+r=a*p+c ∧ a ≤ 306 ∧ baseT a=true ∧ baseT c=true := by
  simp only [badR] at hbad
  by_cases h2 : r=2
  · have hp315 : p ≠ 315 := by intro h; rw [h] at hp; have hh:=hp.eq_one_or_self_of_dvd 3 (by decide); omega
    refine ⟨k-1,p+2,?_,by omega,?_,?_⟩
    · rw [h2,Nat.sub_mul,one_mul]; have hh := Nat.mul_le_mul_right p (show 1 ≤ k by omega); simp at hh; omega
    · simp only [baseT,decide_eq_true_eq]; omega
    · simp only [baseT,decide_eq_true_eq]; omega
  · exact ⟨k,r,rfl,hk2,by simp only [baseT,decide_eq_true_eq]; omega,by simp only [baseT,decide_eq_true_eq]; omega⟩

set_option maxHeartbeats 1000000 in
private lemma nearOne {r δ k : ℤ} (hr : r=307 ∨ r=310 ∨ r=311 ∨ r=312 ∨ r=313 ∨ r=314 ∨ r=317)
    (hr' : r-δ=307 ∨ r-δ=310 ∨ r-δ=311 ∨ r-δ=312 ∨ r-δ=313 ∨ r-δ=314 ∨ r-δ=317)
    (hδ : δ=2 ∨ δ=4 ∨ δ=6 ∨ δ=8 ∨ δ=10) (hk : 7 ≤ k) (hku : k ≤ 306) :
    (goodK (k-3) ∧ goodZ (r-3*δ)) ∨ (goodK (k-4) ∧ goodZ (r-4*δ)) := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hδ with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases hδ with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases hδ with rfl | rfl | rfl | rfl | rfl
    · omega
    · exact Or.inl ⟨by unfold goodK; omega, by decide⟩
    · omega
    · omega
    · omega
  · rcases hδ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by unfold goodK; omega, by decide⟩
    · omega
    · omega
    · omega
    · omega
  · rcases hδ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by unfold goodK; omega, by decide⟩
    · omega
    · exact Or.inl ⟨by unfold goodK; omega, by decide⟩
    · omega
    · omega
  · rcases hδ with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by unfold goodK; omega, by decide⟩
    · exact Or.inl ⟨by unfold goodK; omega, by decide⟩
    · omega
    · omega
    · omega
  · rcases hδ with rfl | rfl | rfl | rfl | rfl
    · omega
    · exact Or.inl ⟨by unfold goodK; omega, by decide⟩
    · exact Or.inl ⟨by unfold goodK; omega, by decide⟩
    · omega
    · exact Or.inl ⟨by unfold goodK; omega, by decide⟩

set_option maxHeartbeats 1000000 in
private lemma nearTwo {r δ k : ℤ} (hr : r=307 ∨ r=310 ∨ r=311 ∨ r=312 ∨ r=313 ∨ r=314 ∨ r=317)
    (hr' : r-δ=307 ∨ r-δ=310 ∨ r-δ=311 ∨ r-δ=312 ∨ r-δ=313 ∨ r-δ=314 ∨ r-δ=317)
    (hδ : δ%2=1) (hk : 10 ≤ k) (hku : k ≤ 306) :
    (goodK (k-6) ∧ goodZ (r-3*δ)) ∨ (goodK (k-8) ∧ goodZ (r-4*δ)) ∨
    (goodK (k-10) ∧ goodZ (r-5*δ)) ∨ (goodK (k-12) ∧ goodZ (r-6*δ)) := by
  have hb : 307 ≤ r ∧ r ≤ 317 := by omega
  have hb' : 307 ≤ r-δ ∧ r-δ ≤ 317 := by omega
  have hc : δ=-9 ∨ δ=-7 ∨ δ=-5 ∨ δ=-3 ∨ δ=-1 ∨ δ=1 ∨ δ=3 ∨ δ=5 ∨ δ=7 ∨ δ=9 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · have hg3 :  goodZ (307- 3*(-7:ℤ)) := by decide
      have hg4 :  goodZ (307- 4*(-7:ℤ)) := by decide
      have hg5 :  goodZ (307- 5*(-7:ℤ)) := by decide
      have hg6 :  goodZ (307- 6*(-7:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 :  goodZ (307- 3*(-5:ℤ)) := by decide
      have hg4 :  goodZ (307- 4*(-5:ℤ)) := by decide
      have hg5 :  goodZ (307- 5*(-5:ℤ)) := by decide
      have hg6 :  goodZ (307- 6*(-5:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 :  goodZ (307- 3*(-3:ℤ)) := by decide
      have hg4 :  goodZ (307- 4*(-3:ℤ)) := by decide
      have hg5 :  goodZ (307- 5*(-3:ℤ)) := by decide
      have hg6 :  goodZ (307- 6*(-3:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · have hg3 :  goodZ (310- 3*(-7:ℤ)) := by decide
      have hg4 :  goodZ (310- 4*(-7:ℤ)) := by decide
      have hg5 :  goodZ (310- 5*(-7:ℤ)) := by decide
      have hg6 :  goodZ (310- 6*(-7:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · have hg3 :  goodZ (310- 3*(-3:ℤ)) := by decide
      have hg4 :  goodZ (310- 4*(-3:ℤ)) := by decide
      have hg5 :  goodZ (310- 5*(-3:ℤ)) := by decide
      have hg6 :  goodZ (310- 6*(-3:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 : ¬ goodZ (310- 3*(-1:ℤ)) := by decide
      have hg4 : ¬ goodZ (310- 4*(-1:ℤ)) := by decide
      have hg5 :  goodZ (310- 5*(-1:ℤ)) := by decide
      have hg6 :  goodZ (310- 6*(-1:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · have hg3 :  goodZ (310- 3*(3:ℤ)) := by decide
      have hg4 :  goodZ (310- 4*(3:ℤ)) := by decide
      have hg5 :  goodZ (310- 5*(3:ℤ)) := by decide
      have hg6 :  goodZ (310- 6*(3:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · omega
    · omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have hg3 :  goodZ (311- 3*(-3:ℤ)) := by decide
      have hg4 :  goodZ (311- 4*(-3:ℤ)) := by decide
      have hg5 :  goodZ (311- 5*(-3:ℤ)) := by decide
      have hg6 :  goodZ (311- 6*(-3:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 : ¬ goodZ (311- 3*(-1:ℤ)) := by decide
      have hg4 :  goodZ (311- 4*(-1:ℤ)) := by decide
      have hg5 :  goodZ (311- 5*(-1:ℤ)) := by decide
      have hg6 : ¬ goodZ (311- 6*(-1:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 :  goodZ (311- 3*(1:ℤ)) := by decide
      have hg4 : ¬ goodZ (311- 4*(1:ℤ)) := by decide
      have hg5 :  goodZ (311- 5*(1:ℤ)) := by decide
      have hg6 :  goodZ (311- 6*(1:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · omega
    · omega
    · omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · have hg3 :  goodZ (312- 3*(-5:ℤ)) := by decide
      have hg4 :  goodZ (312- 4*(-5:ℤ)) := by decide
      have hg5 :  goodZ (312- 5*(-5:ℤ)) := by decide
      have hg6 :  goodZ (312- 6*(-5:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · have hg3 :  goodZ (312- 3*(-1:ℤ)) := by decide
      have hg4 :  goodZ (312- 4*(-1:ℤ)) := by decide
      have hg5 : ¬ goodZ (312- 5*(-1:ℤ)) := by decide
      have hg6 :  goodZ (312- 6*(-1:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 :  goodZ (312- 3*(1:ℤ)) := by decide
      have hg4 :  goodZ (312- 4*(1:ℤ)) := by decide
      have hg5 : ¬ goodZ (312- 5*(1:ℤ)) := by decide
      have hg6 :  goodZ (312- 6*(1:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · have hg3 :  goodZ (312- 3*(5:ℤ)) := by decide
      have hg4 :  goodZ (312- 4*(5:ℤ)) := by decide
      have hg5 :  goodZ (312- 5*(5:ℤ)) := by decide
      have hg6 :  goodZ (312- 6*(5:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · have hg3 :  goodZ (313- 3*(-1:ℤ)) := by decide
      have hg4 : ¬ goodZ (313- 4*(-1:ℤ)) := by decide
      have hg5 :  goodZ (313- 5*(-1:ℤ)) := by decide
      have hg6 :  goodZ (313- 6*(-1:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 : ¬ goodZ (313- 3*(1:ℤ)) := by decide
      have hg4 :  goodZ (313- 4*(1:ℤ)) := by decide
      have hg5 :  goodZ (313- 5*(1:ℤ)) := by decide
      have hg6 : ¬ goodZ (313- 6*(1:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 :  goodZ (313- 3*(3:ℤ)) := by decide
      have hg4 :  goodZ (313- 4*(3:ℤ)) := by decide
      have hg5 :  goodZ (313- 5*(3:ℤ)) := by decide
      have hg6 :  goodZ (313- 6*(3:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · omega
    · omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have hg3 :  goodZ (314- 3*(-3:ℤ)) := by decide
      have hg4 :  goodZ (314- 4*(-3:ℤ)) := by decide
      have hg5 :  goodZ (314- 5*(-3:ℤ)) := by decide
      have hg6 :  goodZ (314- 6*(-3:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · have hg3 : ¬ goodZ (314- 3*(1:ℤ)) := by decide
      have hg4 : ¬ goodZ (314- 4*(1:ℤ)) := by decide
      have hg5 :  goodZ (314- 5*(1:ℤ)) := by decide
      have hg6 :  goodZ (314- 6*(1:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 :  goodZ (314- 3*(3:ℤ)) := by decide
      have hg4 :  goodZ (314- 4*(3:ℤ)) := by decide
      have hg5 :  goodZ (314- 5*(3:ℤ)) := by decide
      have hg6 :  goodZ (314- 6*(3:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
    · have hg3 :  goodZ (314- 3*(7:ℤ)) := by decide
      have hg4 :  goodZ (314- 4*(7:ℤ)) := by decide
      have hg5 :  goodZ (314- 5*(7:ℤ)) := by decide
      have hg6 :  goodZ (314- 6*(7:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega
  · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hg3 :  goodZ (317- 3*(3:ℤ)) := by decide
      have hg4 :  goodZ (317- 4*(3:ℤ)) := by decide
      have hg5 :  goodZ (317- 5*(3:ℤ)) := by decide
      have hg6 :  goodZ (317- 6*(3:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 :  goodZ (317- 3*(5:ℤ)) := by decide
      have hg4 :  goodZ (317- 4*(5:ℤ)) := by decide
      have hg5 :  goodZ (317- 5*(5:ℤ)) := by decide
      have hg6 :  goodZ (317- 6*(5:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · have hg3 :  goodZ (317- 3*(7:ℤ)) := by decide
      have hg4 :  goodZ (317- 4*(7:ℤ)) := by decide
      have hg5 :  goodZ (317- 5*(7:ℤ)) := by decide
      have hg6 :  goodZ (317- 6*(7:ℤ)) := by decide
      simp only [hg3, hg4, hg5, hg6, and_true, and_false, true_and, false_and, or_false, false_or, goodK]
      omega
    · omega

private lemma coeff_near {x p q k r k2 r2 : ℕ} (hp : Odd p) (hq : Odd q)
    (hplo : 313 ≤ p) (hphi : p < 541) (hpq : p < q) (hqu : q < 786)
    (hx : x=k*p+r) (hx2 : x=q+k2*p+r2) (hxl : 4000 ≤ x)
    (hku : k ≤ 306) (hk1 : 7 ≤ k) (hr : badR r) (hr2 : badR r2) :
    ∃ a b c, x=a*p+b*q+c ∧ a ≤ 306 ∧ baseT a=true ∧ (b=0∨b=1∨b=3∨b=4∨b=5∨b=6) ∧ baseT c=true := by
  simp only [badR] at hr hr2
  have hk2k : k2 < k := by
    by_contra hn
    have hh := Nat.mul_le_mul_right p (show k ≤ k2 by omega)
    omega
  let t := k-k2
  let δ : ℤ := (r:ℤ)-r2
  have ht : 0 < t := by dsimp [t]; omega
  have hsub : t*p=k*p-k2*p := by dsimp [t]; rw [Nat.sub_mul]
  have hqEq : (q:ℤ)=(t:ℤ)*p+δ := by
    have : t*p+k2*p=k*p := by rw [hsub]; have hh:=Nat.mul_le_mul_right p hk2k.le; omega
    dsimp [δ]
    exact_mod_cast (show (q:ℤ)=(t:ℤ)*p+((r:ℤ)-r2) by omega)
  have ht2 : t ≤ 2 := by
    by_contra hh
    have ht' := Nat.mul_le_mul_right p (show 3 ≤ t by omega)
    dsimp [δ] at hqEq
    omega
  obtain ⟨kp,hkp⟩ := hp
  obtain ⟨kq,hkq⟩ := hq
  have hR : (r:ℤ)=307 ∨ (r:ℤ)=310 ∨ (r:ℤ)=311 ∨ (r:ℤ)=312 ∨ (r:ℤ)=313 ∨ (r:ℤ)=314 ∨ (r:ℤ)=317 := by omega
  have hR' : (r:ℤ)-δ=307 ∨ (r:ℤ)-δ=310 ∨ (r:ℤ)-δ=311 ∨ (r:ℤ)-δ=312 ∨ (r:ℤ)-δ=313 ∨ (r:ℤ)-δ=314 ∨ (r:ℤ)-δ=317 := by dsimp [δ]; omega
  -- 任意の許された係数ℓについて、整数での差を自然数の部分和に変換する。
  have convertCoeff (l : ℕ) (hl : l=0∨l=1∨l=3∨l=4∨l=5∨l=6)
      (hK : goodK ((k:ℤ)-(t:ℤ)*l)) (hC : goodZ ((r:ℤ)-δ*l)) :
      ∃ a b c, x=a*p+b*q+c ∧ a ≤ 306 ∧ baseT a=true ∧ (b=0∨b=1∨b=3∨b=4∨b=5∨b=6) ∧ baseT c=true := by
    let a := ((k:ℤ)-(t:ℤ)*l).toNat
    let c := ((r:ℤ)-δ*l).toNat
    obtain ⟨ha1,ha2⟩ := goodK_nat hK
    have hc := goodZ_nat hC
    refine ⟨a,l,c,?_,ha1,ha2,hl,hc⟩
    have ha : (a:ℤ)=(k:ℤ)-(t:ℤ)*l := Int.toNat_of_nonneg hK.1
    have hc' : (c:ℤ)=(r:ℤ)-δ*l := Int.toNat_of_nonneg hC.1
    have hx' : (x:ℤ)=(k:ℤ)*p+r := by exact_mod_cast hx
    have heq' : (x:ℤ)=(a:ℤ)*p+(l:ℤ)*q+c := by rw [ha,hc',hqEq,hx']; ring
    exact_mod_cast heq'
  rcases (show t=1∨t=2 by omega) with ht'|ht'
  · rw [ht'] at hqEq
    simp at hqEq
    have hd : δ=2∨δ=4∨δ=6∨δ=8∨δ=10 := by omega
    rcases nearOne (k:=(k:ℤ)) hR hR' hd (by exact_mod_cast hk1) (by exact_mod_cast hku) with h|h
    · exact convertCoeff 3 (by decide) (by simpa [ht'] using h.1) (by simpa [mul_comm] using h.2)
    · exact convertCoeff 4 (by decide) (by simpa [ht'] using h.1) (by simpa [mul_comm] using h.2)
  · rw [ht'] at hqEq
    have hd : δ%2=1 := by omega
    have hpb : p ≤ 397 := by omega
    have hk10 : 10 ≤ k := by
      by_contra hh
      have h1 := Nat.mul_le_mul (show k ≤ 9 by omega) hpb
      omega
    rcases nearTwo (k:=(k:ℤ)) hR hR' hd (by exact_mod_cast hk10) (by exact_mod_cast hku) with h|h|h|h
    · exact convertCoeff 3 (by decide) (by simpa [ht'] using h.1) (by simpa [mul_comm] using h.2)
    · exact convertCoeff 4 (by decide) (by simpa [ht'] using h.1) (by simpa [mul_comm] using h.2)
    · exact convertCoeff 5 (by decide) (by simpa [ht'] using h.1) (by simpa [mul_comm] using h.2)
    · exact convertCoeff 6 (by decide) (by simpa [ht'] using h.1) (by simpa [mul_comm] using h.2)

private lemma chooseCoeffs {p q x : ℕ} (hp : p.Prime) (hq : q.Prime) (hplo : 313 ≤ p) (hphi : p < 541)
    (hpq : p < q) (hqu : q < 786) (hx1 : 4000 ≤ x) (hx2 : x < 307*p) :
    ∃ a b c, x=a*p+b*q+c ∧ a ≤ 306 ∧ baseT a=true ∧ (b=0∨b=1∨b=3∨b=4∨b=5∨b=6) ∧ baseT c=true := by
  let k:=x/p; let r:=x%p
  have hk : 7 ≤ k := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
  have hku : k ≤ 306 := by have h := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [mul_comm] using hx2); omega
  have hxr := Nat.div_add_mod x p
  have hxeq : x=k*p+r := by dsimp [k,r]; rw [mul_comm]; exact hxr.symm
  have hrl : r < p := Nat.mod_lt _ hp.pos
  by_cases hr : badR r
  · let k2:=(x-q)/p; let r2:=(x-q)%p
    have hk2 : 4 ≤ k2 := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have hk2u : k2 ≤ 306 := by have h : (x-q)/p ≤ x/p := Nat.div_le_div_right (show x-q ≤ x by omega); change k2 ≤ k at h; omega
    have hr2l : r2 < p := Nat.mod_lt _ hp.pos
    have hdm := Nat.div_add_mod (x-q) p
    have hxeq2 : x=q+k2*p+r2 := by dsimp [k2,r2]; rw [mul_comm ((x-q)/p) p]; omega
    by_cases hr2 : badR r2
    · exact coeff_near (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega)) hplo hphi hpq hqu hxeq hxeq2 hx1 hku hk hr hr2
    · obtain ⟨a,c,he,ha,hA,hC⟩ := coeff_easy hp hplo hphi hk2 hk2u hr2l hr2
      exact ⟨a,1,c,by omega,ha,hA,by decide,hC⟩
  · obtain ⟨a,c,he,ha,hA,hC⟩ := coeff_easy hp hplo hphi (by omega : 4 ≤ k) hku hrl hr
    exact ⟨a,0,c,by omega,ha,hA,by decide,hC⟩


private abbrev Code := ℕ × ℕ × ℕ
private def blk (i j : ℕ) (ds : List ℕ) : List Code := ds.map (fun d=>(i,j,d))
private def valCode (p q : ℕ) (z : Code) : ℕ := p^z.1*q^z.2.1*z.2.2
private def dsProper : List ℕ := ds315.dropLast
private def seedCodes : List Code := blk 0 0 ds315 ++ blk 1 0 dsProper ++ blk 0 1 [1,3,5]
private def restBase : List Code := blk 0 1 [7,9,15,21,35,45,63,105] ++ [(1,0,315),(0,1,315)] ++ blk 1 1 dsProper
private def extraCodes (e f : ℕ) : List Code :=
  if e=2 then blk 2 0 ds315 ++ [(1,1,315)] ++ blk 2 1 dsProper
  else if f=2 then blk 0 2 ds315 ++ [(1,1,315)] ++ blk 1 2 dsProper else []
private def restCodes (e f : ℕ) : List Code := (restBase ++ extraCodes e f).reverse

private lemma val_factor_p {p q i j d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp7 : 7 < p) (hd : d ∣ 315) : (p^i*q^j*d).factorization p=i := by
  have hdp : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hnd : ¬p ∣ d := fun h=>ndvd315' hp hp7 (dvd_trans h hd)
  have hnq : ¬p ∣ q^j := fun h=>hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))
  rw [Nat.factorization_mul (Nat.mul_pos (pow_pos hp.pos i) (pow_pos hq.pos j)).ne' hdp.ne',Finsupp.add_apply,
      Nat.factorization_mul (pow_pos hp.pos i).ne' (pow_pos hq.pos j).ne',Finsupp.add_apply,
      Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hnd, Nat.factorization_eq_zero_of_not_dvd hnq]
  simp

private lemma val_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp7 : 7 < p)
    {z w : Code} (hz : z.2.2 ∣ 315) (hw : w.2.2 ∣ 315) (heq : valCode p q z=valCode p q w) : z=w := by
  rcases z with ⟨i,j,d⟩; rcases w with ⟨i',j',d'⟩
  change p^i*q^j*d=p^i'*q^j'*d' at heq
  have hfi := congrArg (fun x:ℕ=>x.factorization p) heq
  rw [val_factor_p hp hq hpq.ne hp7 hz,val_factor_p hp hq hpq.ne hp7 hw] at hfi
  have heq2 : q^j*p^i*d=q^j'*p^i'*d' := by calc
    _ = p^i*q^j*d := by ring
    _ = p^i'*q^j'*d' := heq
    _ = _ := by ring
  have hfj := congrArg (fun x:ℕ=>x.factorization q) heq2
  rw [val_factor_p hq hp hpq.ne.symm (by omega) hz,val_factor_p hq hp hpq.ne.symm (by omega) hw] at hfj
  subst i'; subst j'
  have hfd := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) heq
  subst d'; rfl

set_option maxRecDepth 8000 in
private lemma codes_valid {e f : ℕ} (he : 0 < e) (hf : 0 < f) (hef : e+f ≤ 3) :
    (seedCodes++restCodes e f).Nodup ∧
    ∀ z∈seedCodes++restCodes e f, z.2.2 ∣ 315 ∧ z.1 ≤ e ∧ z.2.1 ≤ f ∧ (z.1 < e∨z.2.1 < f∨z.2.2 < 315) := by
  have he' : e ≤ 2 := by omega
  have hf' : f ≤ 2 := by omega
  interval_cases e <;> interval_cases f
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · omega

private lemma valProper {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) {z : Code}
    (h : z.2.2 ∣ 315 ∧ z.1 ≤ e ∧ z.2.1 ≤ f ∧ (z.1 < e∨z.2.1 < f∨z.2.2 < 315)) :
    valCode p q z∈(315*(p^e*q^f)).properDivisors := by
  obtain ⟨hd,hi,hj,hlt⟩ := h
  have hdp : 0 < z.2.2 := Nat.pos_of_dvd_of_pos hd (by decide)
  have hp1 := Nat.pow_le_pow_right hp.pos hi
  have hq1 := Nat.pow_le_pow_right hq.pos hj
  have hd1 := Nat.le_of_dvd (by decide : 0 < 315) hd
  apply Nat.mem_properDivisors.mpr
  refine ⟨?_,?_⟩
  · have hpow : p^z.1*q^z.2.1*z.2.2 ∣ p^e*q^f*315 := Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow _ hi) (pow_dvd_pow _ hj)) hd
    simpa [valCode,Nat.mul_comm] using hpow
  · dsimp [valCode]
    rw [show 315*(p^e*q^f)=p^e*q^f*315 by ring]
    rcases hlt with h|h|h
    · exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt h) (pow_pos hq.pos _)) hdp |>.trans_le (Nat.mul_le_mul (Nat.mul_le_mul (by rfl) hq1) hd1)
    · have hh := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt h) (pow_pos hp.pos z.1)
      exact (Nat.mul_lt_mul_of_pos_right hh hdp).trans_le (Nat.mul_le_mul (Nat.mul_le_mul hp1 le_rfl) hd1)
    · exact (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos (pow_pos hp.pos z.1) (pow_pos hq.pos z.2.1))).trans_le (Nat.mul_le_mul (Nat.mul_le_mul hp1 hq1) le_rfl)

private lemma baseCoeffs {b : ℕ} (h : b=0∨b=1∨b=3∨b=4∨b=5∨b=6) :
    ∃ T ⊆ ({1,3,5}:Finset ℕ), ∑ d∈T,d=b := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨∅,by decide,by decide⟩
  · exact ⟨{1},by decide,by decide⟩
  · exact ⟨{3},by decide,by decide⟩
  · exact ⟨{1,3},by decide,by decide⟩
  · exact ⟨{5},by decide,by decide⟩
  · exact ⟨{1,5},by decide,by decide⟩

private lemma initialSpan {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hplo : 313 ≤ p) (hphi : p < 541)
    (hpq : p < q) (hqu : q < 786) : ∀ x, 4000 ≤ x → x ≤ 307*p-1 →
      ∃ T ⊆ (seedCodes.map (valCode p q)).toFinset, ∑ d∈T,d=x := by
  intro x hx hx'
  obtain ⟨a,b,c,he,ha,hA,hb,hC⟩ := chooseCoeffs hp hq hplo hphi hpq hqu hx (by omega)
  obtain ⟨A,hAs,hAsum⟩ := baseT_sound hA
  obtain ⟨B,hBs,hBsum⟩ := baseCoeffs hb
  obtain ⟨C,hCs,hCsum⟩ := baseT_sound hC
  have hAd : A⊆(315:ℕ).properDivisors := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp (hAs hd)).1
    have hle := Finset.single_le_sum (f:=fun z:ℕ=>z) (fun _ _=>Nat.zero_le _) hd
    exact Nat.mem_properDivisors.mpr ⟨hd',by omega⟩
  have hBdiv : B⊆(315:ℕ).divisors := hBs.trans (by decide)
  have hp7 : 7 < p := by omega
  have hq7 : 7 < q := by omega
  have hdis1 : Disjoint C (A.image (fun d=>p*d)) := Finset.disjoint_left.mpr (by
    intro z hz hz'; obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz'
    exact ndvd315' hp hp7 (dvd_trans (dvd_mul_right p d) (Nat.mem_divisors.mp (hCs hz)).1))
  have hdis2 : Disjoint (C∪A.image (fun d=>p*d)) (B.image (fun d=>q*d)) := Finset.disjoint_left.mpr (by
    intro z hz hz'; obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz'
    rcases Finset.mem_union.mp hz with hz|hz
    · exact ndvd315' hq hq7 (dvd_trans (dvd_mul_right q d) (Nat.mem_divisors.mp (hCs hz)).1)
    · obtain ⟨y,hy,heq⟩ := Finset.mem_image.mp hz
      have hqpy : q ∣ p*y := ⟨d,heq⟩
      rcases (Nat.Prime.dvd_mul hq).mp hqpy with hh|hh
      · exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hh).symm
      · exact ndvd315' hq hq7 (dvd_trans hh (Nat.mem_divisors.mp (hAs hy)).1))
  have h315 : ds315.toFinset=(315:ℕ).divisors := by decide
  have hProper : dsProper.toFinset=(315:ℕ).properDivisors := by decide
  refine ⟨(C∪A.image (fun d=>p*d))∪B.image (fun d=>q*d),?_,?_⟩
  · intro z hz
    rw [List.mem_toFinset,List.mem_map]
    rcases Finset.mem_union.mp hz with hz|hz
    · rcases Finset.mem_union.mp hz with hz|hz
      · refine ⟨(0,0,z),?_,by simp [valCode]⟩
        have h : z∈ds315 := List.mem_toFinset.mp (h315 ▸ hCs hz)
        simp [seedCodes,blk,h]
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
        refine ⟨(1,0,d),?_,by simp [valCode]⟩
        have h : d∈dsProper := List.mem_toFinset.mp (hProper ▸ hAd hd)
        simp [seedCodes,blk,h]
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
      refine ⟨(0,1,d),?_,by simp [valCode]⟩
      have h : d=1∨d=3∨d=5 := by simpa using hBs hd
      simp [seedCodes,blk,h]
  · rw [Finset.sum_union hdis2,Finset.sum_union hdis1,
      Finset.sum_image (fun x _ y _ h=>Nat.eq_of_mul_eq_mul_left hp.pos h),← Finset.mul_sum,hAsum,hCsum,
      Finset.sum_image (fun x _ y _ h=>Nat.eq_of_mul_eq_mul_left hq.pos h),← Finset.mul_sum,hBsum]
    calc
      _ = a*p+b*q+c := by ring
      _ = x := he.symm

private lemma fits_append {xs ys : List ℕ} {L : ℕ} (hx : fitsInterval xs (L+ys.sum)=true)
    (hy : fitsInterval ys L=true) : fitsInterval (xs++ys) L=true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [fitsInterval,Bool.and_eq_true,decide_eq_true_eq] at hx
    simp only [List.cons_append,fitsInterval,Bool.and_eq_true,decide_eq_true_eq,List.sum_append]
    exact ⟨by omega,ih hx.2⟩

private lemma list_map_mul_sum (c : ℕ) : ∀ l : List ℕ, (l.map (fun d=>c*d)).sum=c*l.sum
  | [] => by simp
  | x::xs => by rw [List.map_cons,List.sum_cons,list_map_mul_sum,List.sum_cons,Nat.mul_add]

private lemma sumBlk (p q i j : ℕ) (ds : List ℕ) : ((blk i j ds).map (valCode p q)).sum=p^i*q^j*ds.sum := by
  simp only [blk,List.map_map,Function.comp_def,valCode]
  exact list_map_mul_sum _ _

private lemma fitsProper (c L : ℕ) (h : 2*c ≤ L) : fitsInterval ((dsProper.map (fun d=>c*d)).reverse) L=true := by
  simp [dsProper,ds315,fitsInterval]
  omega
private lemma fitsFull (c L : ℕ) (h : 6*c ≤ L) : fitsInterval ((ds315.map (fun d=>c*d)).reverse) L=true := by
  simp [ds315,fitsInterval]
  omega

private def earlyCodes : List Code := blk 0 1 [7,9,15,21,35,45,63,105] ++ [(1,0,315),(0,1,315)]
private def width1 (p q : ℕ) := 307*p-4000 + 315*p + 615*q
private def width2 (p q : ℕ) := width1 p q + 309*p*q

private lemma early_fits {p q : ℕ} (hp : 313 ≤ p) (hq : q ≤ 785) (hpq : p ≤ q) :
    fitsInterval ((earlyCodes.map (valCode p q)).reverse) (307*p-4000)=true := by
  simp [earlyCodes,blk,valCode,fitsInterval]
  omega
private lemma early_sum (p q : ℕ) : (earlyCodes.map (valCode p q)).sum=315*p+615*q := by
  simp [earlyCodes,blk,valCode]; ring

private lemma fitBase {p q : ℕ} (hp : 313 ≤ p) (hq : q ≤ 785) (hpq : p ≤ q)
    (hwidth : 2*p*q ≤ width1 p q) : fitsInterval ((restBase.map (valCode p q)).reverse) (307*p-4000)=true := by
  have hbase : restBase = earlyCodes ++ blk 1 1 dsProper := by rfl
  rw [hbase,List.map_append,List.reverse_append]
  apply fits_append
  · have hs : ((earlyCodes.map (valCode p q)).reverse).sum=315*p+615*q := by rw [List.sum_reverse,early_sum]
    rw [hs]
    have h := fitsProper (p*q) (width1 p q) (by simpa [mul_assoc] using hwidth)
    simpa [blk,valCode,List.map_map,Function.comp_def,width1,add_assoc] using h
  · exact early_fits hp hq hpq

private lemma restBase_sum (p q : ℕ) : (restBase.map (valCode p q)).sum=315*p+615*q+309*p*q := by
  have hbase : restBase = earlyCodes ++ blk 1 1 dsProper := by rfl
  rw [hbase,List.map_append,List.sum_append,early_sum,sumBlk]
  simp [dsProper,ds315]; ring

private lemma fitExtraP {p q : ℕ} (hp : 313 ≤ p) (hq : q ≤ 785) (hpq : p ≤ q)
    (hwidth : 2*p^2*q ≤ 309*p*q+624*p^2) :
    fitsInterval (((blk 2 0 ds315 ++ [(1,1,315)] ++ blk 2 1 dsProper).map (valCode p q)).reverse) (width2 p q)=true := by
  rw [List.map_append,List.reverse_append,List.map_append,List.reverse_append]
  apply fits_append
  · simp only [List.sum_append,List.sum_reverse,sumBlk]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,valCode,pow_one,pow_zero,mul_one,mul_zero,add_zero]
    norm_num [ds315]
    have hL : 2*(p^2*q) ≤ width2 p q+315*(p*q)+624*p^2 := by
      unfold width2 width1
      nlinarith
    have h := fitsProper (p^2*q) _ hL
    simpa [blk,valCode,List.map_map,Function.comp_def,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using h
  · apply fits_append
    · simp only [List.sum_reverse,sumBlk]
      simp [ds315,fitsInterval,valCode]
      unfold width2 width1
      have h : 6*p*q ≤ 624*p^2 := by nlinarith [Nat.mul_le_mul_left p hq, Nat.mul_le_mul_left p hp]
      nlinarith
    · have hL : 6*p^2 ≤ width2 p q := by
        unfold width2 width1
        nlinarith [Nat.mul_le_mul_left p hpq]
      simpa [blk,valCode,List.map_map,Function.comp_def] using fitsFull (p^2) _ hL

private lemma fitExtraQ {p q : ℕ} (hp : 313 ≤ p) (hq : q ≤ 785) (hpq : p ≤ q)
    (hwidth : 2*p*q^2 ≤ 309*p*q+624*q^2) :
    fitsInterval (((blk 0 2 ds315 ++ [(1,1,315)] ++ blk 1 2 dsProper).map (valCode p q)).reverse) (width2 p q)=true := by
  rw [List.map_append,List.reverse_append,List.map_append,List.reverse_append]
  apply fits_append
  · simp only [List.sum_append,List.sum_reverse,sumBlk]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,valCode,pow_one,pow_zero,mul_one,one_mul,add_zero]
    norm_num [ds315]
    have hL : 2*(p*q^2) ≤ width2 p q+315*(p*q)+624*q^2 := by unfold width2 width1; nlinarith
    have h := fitsProper (p*q^2) _ hL
    simpa [blk,valCode,List.map_map,Function.comp_def,add_comm,add_left_comm,add_assoc,mul_comm,mul_left_comm,mul_assoc] using h
  · apply fits_append
    · simp only [List.sum_reverse,sumBlk]
      simp [ds315,fitsInterval,valCode]
      unfold width2 width1
      have h : 6*p*q ≤ 624*q^2 := by nlinarith [Nat.mul_le_mul_right q hpq]
      nlinarith
    · have hL : 6*q^2 ≤ width2 p q := by
        unfold width2 width1
        nlinarith [Nat.mul_le_mul_right q hq, Nat.mul_le_mul_right q hp]
      simpa [blk,valCode,List.map_map,Function.comp_def] using fitsFull (q^2) _ hL

set_option maxRecDepth 8000 in
private lemma seed_analytic {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hplo : 313 ≤ p) (hphi : p < 541)
    (hpq : p < q) (hqu : q < 786) (he : 0 < e) (hf : 0 < f) (hef : e+f ≤ 3)
    (hwidth : 2*p*q ≤ width1 p q) (hP : e=2→2*p^2*q ≤ 309*p*q+624*p^2)
    (hQ : f=2→2*p*q^2 ≤ 309*p*q+624*q^2) : PP (p^e*q^f) := by
  let S := (seedCodes.map (valCode p q)).toFinset
  let R := (restCodes e f).map (valCode p q)
  obtain ⟨hnd,hvalid⟩ := codes_valid he hf hef
  have hn : ((seedCodes++restCodes e f).map (valCode p q)).Nodup :=
    hnd.map_on (by intro z hz w hw hEq; exact val_inj hp hq hpq (by omega) (hvalid z hz).1 (hvalid w hw).1 hEq)
  rw [List.map_append] at hn
  have hRn : R.Nodup := (List.nodup_append.mp hn).2.1
  have hdis : ∀ x∈R,x∉S := by
    intro x hx hx'
    exact (List.nodup_append.mp hn).2.2 _ (List.mem_toFinset.mp hx') _ hx rfl
  have hfit : fitsInterval R (307*p-4000)=true := by
    dsimp [R,restCodes]
    rw [List.map_reverse,List.map_append,List.reverse_append]
    apply fits_append
    · rw [List.sum_reverse,restBase_sum]
      have h : 307*p-4000+(315*p+615*q+309*p*q)=width2 p q := by unfold width2 width1; omega
      rw [h]
      have he' : e ≤ 2 := by omega
      have hf' : f ≤ 2 := by omega
      interval_cases e <;> interval_cases f
      · simp [extraCodes,fitsInterval]
      · simpa [extraCodes,List.map_append] using fitExtraQ hplo (by omega) hpq.le (hQ rfl)
      · simpa [extraCodes,List.map_append] using fitExtraP hplo (by omega) hpq.le (hP rfl)
      · omega
    · exact fitBase hplo (by omega) hpq.le hwidth
  have hfit' : fitsInterval R ((307*p-1)+1-4000)=true := by
    have hh : (307*p-1)+1-4000=307*p-4000 := by omega
    exact Eq.mp (congrArg (fun z=>fitsInterval R z=true) hh).symm hfit
  have hbase : ∀ x, 4000 ≤ x → x ≤ 307*p-1 → ∃ T⊆S, ∑ d∈T,d=x := initialSpan hp hq hplo hphi hpq hqu
  have hlo : 4000 ≤ 307*p-1 := by omega
  have hSpan := growInterval (S:=S) (rest:=R) (lo:=4000) (hi:=307*p-1) hbase hRn hdis hlo hfit'
  intro x hx1 hx2
  have hRsum : 250*p^e*q^f ≤ 307*p-1+R.sum := by
    dsimp [R,restCodes]
    rw [List.map_reverse,List.sum_reverse,List.map_append,List.sum_append,restBase_sum]
    have he' : e ≤ 2 := by omega
    have hf' : f ≤ 2 := by omega
    interval_cases e <;> interval_cases f
    · simp [extraCodes]; nlinarith
    · simp [extraCodes,List.map_append,List.sum_append,sumBlk,ds315,dsProper,valCode]; nlinarith
    · simp [extraCodes,List.map_append,List.sum_append,sumBlk,ds315,dsProper,valCode]; nlinarith
    · omega
  obtain ⟨T,hT,hTs⟩ := hSpan x hx1 (hx2.trans (by simpa [mul_assoc] using hRsum))
  refine ⟨T,?_,hTs⟩
  intro d hd
  have hmem : d∈(seedCodes++restCodes e f).map (valCode p q) := by
    rw [List.map_append,List.mem_append]
    rcases Finset.mem_union.mp (hT hd) with h|h
    · exact Or.inl (List.mem_toFinset.mp h)
    · exact Or.inr (List.mem_toFinset.mp h)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hmem
  exact valProper hp hq (hvalid z hz)


private lemma width_bound {p q : ℕ} (hplo : 313 ≤ p) (hphi : p < 541) (hqu : q < 786)
    (hstrong : 480 ≤ p → q < 681) : 2*p*q ≤ width1 p q := by
  have hterm : 2*p-615+615=2*p := Nat.sub_add_cancel (by omega)
  have heq : (2*p-615)*q+615*q=2*p*q := by rw [← Nat.add_mul,hterm]
  by_cases hp : p ≤ 479
  · have h1 := Nat.mul_le_mul_left (2*p-615) (show q ≤ 785 by omega)
    have h2 : (2*p-615)*785+615*785=2*p*785 := by rw [← Nat.add_mul,hterm]
    unfold width1
    omega
  · have hq := hstrong (by omega)
    have h1 := Nat.mul_le_mul_left (2*p-615) (show q ≤ 680 by omega)
    have h2 : (2*p-615)*680+615*680=2*p*680 := by rw [← Nat.add_mul,hterm]
    unfold width1
    omega

private lemma square_width {p q e f : ℕ} (hplo : 313 ≤ p) (hpq : p ≤ q) (hp : 0 < p) (hq : 0 < q)
    (he : 0 < e) (hf : 0 < f) (hef : e+f=3) (hsize : 315*p^e*q^(f+4) < 10^21) :
    2*p^2*q ≤ 309*p*q+624*p^2 ∧ 2*p*q^2 ≤ 309*p*q+624*q^2 := by
  have hp439 : p ≤ 439 := by
    by_contra h
    have heq : e+(f+4)=7 := by omega
    have h1 := Nat.pow_le_pow_left (show 440 ≤ p by omega) e
    have h2 := Nat.pow_le_pow_left (show 440 ≤ q by omega) (f+4)
    have hm := Nat.mul_le_mul_left 315 (Nat.mul_le_mul h1 h2)
    have h3 : 315*(440^e*440^(f+4))=315*440^7 := by rw [← pow_add,heq]
    rw [h3] at hm; norm_num at hm
    rw [Nat.mul_assoc] at hsize; omega
  have hcases : (e=2∧f=1)∨(e=1∧f=2) := by omega
  have hq503 : q ≤ 503 := by
    by_contra h
    rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_left hplo 2)) (Nat.pow_le_pow_left (show 504 ≤ q by omega) 5)
      norm_num at hm hsize; omega
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 315 hplo) (Nat.pow_le_pow_left (show 504 ≤ q by omega) 6)
      norm_num at hm hsize; omega
  have hq464 (hp384 : 384 ≤ p) : q ≤ 464 := by
    by_contra h
    rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_left hp384 2)) (Nat.pow_le_pow_left (show 465 ≤ q by omega) 5)
      norm_num at hm hsize; omega
    · have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 315 hp384) (Nat.pow_le_pow_left (show 465 ≤ q by omega) 6)
      norm_num at hm hsize; omega
  have hlin : 2*p*q ≤ 309*q+624*p := by
    by_cases h : p ≤ 383
    · have h1 := Nat.mul_le_mul_right q h
      have h2 := Nat.mul_le_mul_left p hq503
      nlinarith
    · have h1 := Nat.mul_le_mul_right q hp439
      have h2 := Nat.mul_le_mul_left p (hq464 (by omega))
      nlinarith
  have hlin' : 2*p*q ≤ 309*p+624*q := by omega
  constructor
  · have hh := Nat.mul_le_mul_left p hlin
    simpa [mul_add,mul_assoc,mul_comm,mul_left_comm,pow_two] using hh
  · have hh := Nat.mul_le_mul_right q hlin'
    nlinarith [hh]

private lemma second_upper_strong {p q e f : ℕ} {ys : List (ℕ × ℕ)}
    (hp : 480 ≤ p) (hrest : ∀ x ∈ (q,f)::ys, q ≤ x.1)
    (hlen : ys.length = 4) (hab : 630*pp ((p,e)::(q,f)::ys) < 624*ps ((p,e)::(q,f)::ys)) : q < 681 := by
  by_contra hc
  have hq : 681 ≤ q := by omega
  have h1 := sigmaPE_mul_sub_lt_of_le (p:=p) (b:=480) (by decide) hp e
  have h2 := tail_ratio (p:=681) (by decide) ((q,f)::ys) (by intro x hx; exact hq.trans (hrest x hx))
  rw [List.length_cons,hlen] at h2
  have h3 : 624*480*681^5 ≤ (630:ℕ)*479*680^5 := by norm_num
  have hm := Nat.mul_le_mul h1.le h2
  have ht : 624*ps ((p,e)::(q,f)::ys)*(479*680^5) ≤ 630*pp ((p,e)::(q,f)::ys)*(479*680^5) := by
    rw [pp_cons,ps_cons]
    calc
      _ = 624*((sigmaPE p e*479)*(ps ((q,f)::ys)*680^5)) := by ring
      _ ≤ 624*((p^e*480)*(pp ((q,f)::ys)*681^5)) := Nat.mul_le_mul_left _ hm
      _ = (624*480*681^5)*(p^e*pp ((q,f)::ys)) := by ring
      _ ≤ (630*479*680^5)*(p^e*pp ((q,f)::ys)) := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right ht (by norm_num)
  omega

private lemma chainPP : ∀ (ys : List (ℕ × ℕ)) (m : ℕ),
    ys.length ≤ 4 → 313^(6-ys.length) ≤ m →
    (∀ x ∈ ys, x.1.Prime ∧ 313 ≤ x.1 ∧ 0 < x.2 ∧ ¬ x.1 ∣ 315*m) →
    ys.Pairwise (fun x y => x.1 < y.1) →
    315*m*pp ys < 10^21 → PP m → PP (m*pp ys)
  | [], m, _, _, _, _, _, h => by simpa [pp] using h
  | (q,e)::ys, m, hk, hM, hr, hpw, hsz, hA => by
    obtain ⟨hq,hqlo,he,hqA⟩ := hr (q,e) (by simp)
    have hm : 0 < m := lt_of_lt_of_le (pow_pos (by decide) _) hM
    have hqp : 313 ≤ q^e := hqlo.trans (Nat.le_self_pow he.ne' q)
    have htail := tail_size ((q,e)::ys) (p:=q) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨le_rfl,he⟩
      · exact ⟨(List.pairwise_cons.mp hpw).1 x hx |>.le, (hr x (by simp [hx])).2.2.1⟩)
    have hszq : 315*m*q^((q,e)::ys).length < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ htail) hsz
    have hcond := size_ok (k:=((q,e)::ys).length) (by simp) hk hM hszq
    have hnew := growPP hm hq hqA hA hcond e
    have hM' : 313^(6-ys.length) ≤ m*q^e := by
      have hEq : 6-ys.length = (6-((q,e)::ys).length)+1 := by simp only [List.length_cons] at hk ⊢; omega
      rw [hEq,pow_succ]
      exact Nat.mul_le_mul hM hqp
    have hr' : ∀ x ∈ ys, x.1.Prime ∧ 313 ≤ x.1 ∧ 0 < x.2 ∧ ¬ x.1 ∣ 315*(m*q^e) := by
      intro x hx
      obtain ⟨hp,hxp,hex,hnd⟩ := hr x (by simp [hx])
      refine ⟨hp,hxp,hex,?_⟩
      rw [← mul_assoc]
      intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h|h
      · exact hnd h
      · have hd := hp.dvd_of_dvd_pow h
        have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd
        have hlt := (List.pairwise_cons.mp hpw).1 x hx
        simp only at hlt
        omega
    have hsz' : 315*(m*q^e)*pp ys < 10^21 := by
      rw [pp_cons] at hsz
      simpa [mul_assoc] using hsz
    have hret := chainPP ys (m*q^e) (by simp at hk; omega) hM' hr' (List.pairwise_cons.mp hpw).2 hsz' hnew
    rwa [pp_cons, ← mul_assoc]

private lemma second_upper {p q e f : ℕ} {ys : List (ℕ × ℕ)}
    (hp : 313 ≤ p) (hrest : ∀ x ∈ (q,f)::ys, q ≤ x.1)
    (hlen : ys.length = 4) (hab : 630*pp ((p,e)::(q,f)::ys) < 624*ps ((p,e)::(q,f)::ys)) : q < 786 := by
  by_contra hc
  have hq : 786 ≤ q := by omega
  have h1 := sigmaPE_mul_sub_lt_of_le (p:=p) (b:=313) (by decide) hp e
  have h2 := tail_ratio (p:=786) (by decide) ((q,f)::ys) (by intro x hx; exact hq.trans (hrest x hx))
  rw [List.length_cons,hlen] at h2
  have h3 : 624*313*786^5 ≤ (630:ℕ)*312*785^5 := by norm_num
  have hm := Nat.mul_le_mul h1.le h2
  have ht : 624*ps ((p,e)::(q,f)::ys)*(312*785^5) ≤ 630*pp ((p,e)::(q,f)::ys)*(312*785^5) := by
    rw [pp_cons,ps_cons]
    calc
      _ = 624*((sigmaPE p e*312)*(ps ((q,f)::ys)*785^5)) := by ring
      _ ≤ 624*((p^e*313)*(pp ((q,f)::ys)*786^5)) := Nat.mul_le_mul_left _ hm
      _ = (624*313*786^5)*(p^e*pp ((q,f)::ys)) := by ring
      _ ≤ (630*312*785^5)*(p^e*pp ((q,f)::ys)) := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right ht (by norm_num)
  omega

private lemma bigSolve {p q e f : ℕ} {ys : List (ℕ × ℕ)} {E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hplo : 313 ≤ p) (hphi : p < 541)
    (he : 0 < e) (hf : 0 < f) (hpq : p < q)
    (hy : ∀ x ∈ ys, x.1.Prime ∧ 0 < x.2 ∧ q < x.1)
    (hpw : ys.Pairwise (fun x y => x.1 < y.1)) (hlen : ys.length = 4)
    (hsz : 315*pp ((p,e)::(q,f)::ys) < 10^21)
    (hE : E+630*pp ((p,e)::(q,f)::ys) = 624*ps ((p,e)::(q,f)::ys))
    (hElo : 4000 ≤ E) : ∃ T ⊆ (315*pp ((p,e)::(q,f)::ys)).properDivisors, ∑ d ∈ T, d = E := by
  have hylo : ∀ x ∈ ys, 313 ≤ x.1 ∧ 0 < x.2 := by
    intro x hx
    have h := hy x hx
    exact ⟨by omega,h.2.1⟩
  have hpp := tail_size (p:=313) ys hylo
  rw [hlen] at hpp
  have heq : e+f ≤ 3 := by
    by_contra hc
    have h1 := Nat.pow_le_pow_left hplo e
    have h2 := Nat.pow_le_pow_left (show 313 ≤ q by omega) f
    have h3 : 313^4 ≤ p^e*q^f := by
      have hh := Nat.mul_le_mul h1 h2
      rw [← pow_add] at hh
      exact (Nat.pow_le_pow_right (by decide) (show 4 ≤ e+f by omega)).trans hh
    have h4 : (315:ℕ)*313^8 ≤ 315*pp ((p,e)::(q,f)::ys) := by
      rw [pp_cons,pp_cons]
      have heq : (313:ℕ)^8 = 313^4*313^4 := by norm_num
      rw [heq, ← mul_assoc]
      have hh := Nat.mul_le_mul h3 hpp
      calc
        _ = 315*(313^4*313^4) := by ring
        _ ≤ 315*((p^e*q^f)*pp ys) := Nat.mul_le_mul_left _ hh
        _ = _ := by ring
    norm_num at h4
    omega
  have hqu := second_upper (p:=p) (q:=q) (e:=e) (f:=f) (ys:=ys) hplo (by
    intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · exact le_rfl
    · have := (hy x hx).2.2; omega) hlen (by omega : _)
  have hrestq : ∀ x∈(q,f)::ys, q ≤ x.1 := by
    intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · exact le_rfl
    · have := (hy x hx).2.2; omega
  have hab : 630*pp ((p,e)::(q,f)::ys) < 624*ps ((p,e)::(q,f)::ys) := by omega
  have hqu' : 480 ≤ p→q < 681 := fun hh=>second_upper_strong hh hrestq hlen hab
  have hwidth := width_bound hplo hphi hqu hqu'
  have hszSeed : 315*p^e*q^(f+4) < 10^21 := by
    have hh := tail_size (p:=q) ys (by intro x hx; have h:=hy x hx; exact ⟨by omega,h.2.1⟩)
    rw [hlen] at hh
    have hh' := Nat.mul_le_mul_left (315*p^e*q^f) hh
    rw [pp_cons,pp_cons] at hsz
    have hh'' : 315*p^e*q^(f+4)=315*p^e*q^f*q^4 := by rw [pow_add]; ring
    rw [hh'']; exact lt_of_le_of_lt hh' (by simpa [mul_assoc] using hsz)
  have hP (he2 : e=2) : 2*p^2*q ≤ 309*p*q+624*p^2 :=
    (square_width hplo hpq.le hp.pos hq.pos he hf (by omega) hszSeed).1
  have hQ (hf2 : f=2) : 2*p*q^2 ≤ 309*p*q+624*q^2 :=
    (square_width hplo hpq.le hp.pos hq.pos he hf (by omega) hszSeed).2
  have hPP := seed_analytic hp hq hplo hphi hpq hqu he hf heq hwidth hP hQ
  have hM : 313^(6-ys.length) ≤ p^e*q^f := by
    rw [hlen]; norm_num
    exact Nat.mul_le_mul (hplo.trans (Nat.le_self_pow he.ne' p)) ((show 313 ≤ q by omega).trans (Nat.le_self_pow hf.ne' q))
  have hall : ∀ x ∈ ys, x.1.Prime ∧ 313 ≤ x.1 ∧ 0 < x.2 ∧ ¬ x.1 ∣ 315*(p^e*q^f) := by
    intro x hx
    obtain ⟨hxp,hxe,hxq⟩ := hy x hx
    refine ⟨hxp,by omega,hxe,?_⟩
    intro hd
    rcases (Nat.Prime.dvd_mul hxp).mp hd with hd|hd
    · have h1 := Nat.le_of_dvd (by decide : 0 < 315) hd
      have hlo' : 315 ≤ x.1 := by omega
      have heq : x.1 = 315 := by omega
      rw [heq] at hxp; norm_num at hxp
    · rcases (Nat.Prime.dvd_mul hxp).mp hd with hd|hd
      · have := (Nat.prime_dvd_prime_iff_eq hxp hp).mp (hxp.dvd_of_dvd_pow hd); omega
      · have := (Nat.prime_dvd_prime_iff_eq hxp hq).mp (hxp.dvd_of_dvd_pow hd); omega
  have hsz' : 315*(p^e*q^f)*pp ys < 10^21 := by
    rw [pp_cons,pp_cons] at hsz
    simpa [Nat.mul_assoc] using hsz
  have hfinal := chainPP ys (p^e*q^f) (by omega) hM hall hpw hsz' hPP
  have hratio := sigma_pp_bound (xs:=((p,e)::(q,f)::ys)) (by simp [hlen]) (by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · exact hplo
    · omega
    · exact (hylo x hx).1)
  have hEu : E ≤ 250*pp ((p,e)::(q,f)::ys) := by omega
  rw [pp_cons,pp_cons] at hEu ⊢
  simpa [mul_assoc] using hfinal E hElo (by simpa [mul_assoc] using hEu)



private lemma pp_odd : ∀ (ys : List (ℕ × ℕ)), (∀ x ∈ ys, Odd x.1) → Odd (pp ys)
  | [], _ => by simp [pp]
  | x::xs,h => by
    rw [pp_cons]
    exact (h x (by simp)).pow.mul (pp_odd xs (by intro y hy; exact h y (by simp [hy])))

private lemma foldr_odd : ∀ (ys : List (ℕ × ℕ)) (start : ℕ), ys.foldr F (fun _=>True) start →
    ∀ x ∈ ys, Odd x.1
  | [],_,_,x,hx => by simp at hx
  | y::ys,start,h,x,hx => by
    simp only [List.foldr_cons,F] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.2.2.2.1
    · exact foldr_odd ys (y.1+2) h.2.2.2.2.2 x hx

private lemma fixedPrefix : pp [(3,2),(5,1),(7,1)] = 315 := by decide
private lemma fixedSigma : ps [(3,2),(5,1),(7,1)] = 624 := by decide

private theorem ext_split {fs : List (ℕ × ℕ)} {s m U k : ℕ} (h1 : Ext fs s m k) (h2 : Ext fs m U k) :
    Ext fs s U k := by
  intro ys hU hF hlen hpr hpw hlt hW hD
  rcases ys with _ | ⟨y, ys⟩
  · exact h1 [] (Or.inr (by simp)) hF hlen hpr hpw hlt hW hD
  · by_cases hy : y.1 < m
    · exact h1 (y :: ys) (Or.inr (by simpa using hy)) hF hlen hpr hpw hlt hW hD
    · refine h2 (y :: ys) hU ?_ hlen hpr hpw hlt hW hD
      simp only [List.foldr_cons, F] at hF ⊢
      exact ⟨by omega, hF.2⟩

private lemma complete (small : Ext [(3,2),(5,1),(7,1)] 313 541 6)
    (ys : List (ℕ × ℕ)) (hU : 541=0 ∨ ∀ x∈ys.head?, x.1 < 541)
    (hF : ys.foldr F (fun _=>True) 313) (hlen : ys.length=6)
    (hpr : ∀ x∈ [(3,2),(5,1),(7,1)]++ys, x.1.Prime)
    (hpw : ([(3,2),(5,1),(7,1)]++ys).Pairwise (fun (x y : ℕ × ℕ) => x.1 < y.1))
    (hsize : pp ([(3,2),(5,1),(7,1)]++ys) < 10^21)
    (hW : (pp ([(3,2),(5,1),(7,1)]++ys)).Weird)
    (hD : ∀ d∈(pp ([(3,2),(5,1),(7,1)]++ys)).properDivisors, d.Deficient) : False := by
  let fs : List (ℕ × ℕ) := [(3,2),(5,1),(7,1)]
  let n := pp (fs++ys)
  let S := ps (fs++ys)
  have hnpos : 0 < n := pp_pos _ (by intro x hx; exact (hpr x hx).pos)
  have hab := two_lt_sigma hnpos hW
  have hsig := sigma_pp _ hpr hpw
  change 2*n < ∑ d∈n.divisors,d at hab
  change ∑ d∈n.divisors,d = S at hsig
  rw [hsig] at hab
  let E := S-2*n
  have hE : E+2*n=S := Nat.sub_add_cancel hab.le
  have hn : n = 315*pp ys := by change pp (fs++ys)=315*pp ys; rw [pp_append]; rfl
  have hS : S = 624*ps ys := by change ps (fs++ys)=624*ps ys; rw [ps_append]; rfl
  have ho := pp_odd ys (foldr_odd ys 313 hF)
  have hmod : E%12=6 := by
    obtain ⟨k,hk⟩ := ho
    rw [hn,hS,hk] at hE
    omega
  by_cases hs : E < 4000
  · exact small ys hU hF hlen hpr hpw hsize hW hD E hE hs hmod
  · rcases ys with _|⟨⟨p,e⟩,ys⟩
    · simp at hlen
    rcases ys with _|⟨⟨q,f⟩,zs⟩
    · simp at hlen
    have hlen' : zs.length=4 := by simp only [List.length_cons] at hlen; omega
    simp only [List.foldr_cons,F] at hF
    obtain ⟨hplo,_,hp,_,he,hpq,_,hq,_,hf,hF'⟩ := hF
    have hphi : p < 541 := by rcases hU with h|h; omega; exact h (p,e) (by simp)
    have hsmall : ∀ x∈zs, x.1.Prime ∧ 0 < x.2 ∧ q < x.1 := by
      intro x hx
      have hh := foldr_all zs (q+2) hF' x hx
      exact ⟨hpr x (by simp [hx]),hh.2,by omega⟩
    have hpw' : zs.Pairwise (fun x y=>x.1 < y.1) := by
      have h := (List.pairwise_append.mp hpw).2.1
      exact (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).2
    have hsz : 315*pp ((p,e)::(q,f)::zs) < 10^21 := by rw [← hn]; exact hsize
    have hE' : E+630*pp ((p,e)::(q,f)::zs)=624*ps ((p,e)::(q,f)::zs) := by rw [hn,hS] at hE; omega
    obtain ⟨T,hT,hTs⟩ := bigSolve hp hq hplo hphi he hf (by omega) hsmall hpw' hlen' hsz hE' (by omega)
    rw [← hn] at hT
    exact hW.2 (pseudoperfect_of_complement hnpos (by rwa [hsig]) hT (by rw [hsig,hTs]))


private def firstPrimes : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523]
private def firstPrimesCalc : List ℕ := ((List.range 228).map (fun i=>313+i)).filter (fun p=> decide (p%2=1) && !hasDiv p p 3)
set_option maxRecDepth 4000 in
private lemma firstPrimes_eq : firstPrimesCalc=firstPrimes := by decide +kernel
private lemma mem_firstPrimes {p : ℕ} (hp : p.Prime) (hlo : 313 ≤ p) (hhi : p < 541) : p ∈ firstPrimes := by
  rw [← firstPrimes_eq]
  simp only [firstPrimesCalc,List.mem_filter,List.mem_map,List.mem_range,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  have ho := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hnd : hasDiv p p 3=false := by
    by_contra h
    have h' : hasDiv p p 3=true := by simpa using h
    exact hasDiv_spec hp _ _ (by decide) h'
  exact ⟨⟨p-313,by omega,by omega⟩,by obtain ⟨k,hk⟩:=ho; omega,hnd⟩

private def holes313 : List ℕ := [630, 2190]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert313 : PLift (holes313=firstHoles 313) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_0 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 315 415 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_0 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 315 415 5 := runH cert313_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_1 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 415 515 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_1 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 415 515 5 := runH cert313_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_2 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 515 615 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_2 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 515 615 5 := runH cert313_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_3 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 615 631 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_3 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 615 631 5 := runH cert313_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_1_0 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,1)] 62213445 123831552 633 743 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_1_0 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,1)] 633 743 4 := runH cert313_1_4_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_1_1 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,1)] 62213445 123831552 743 863 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_1_1 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,1)] 743 863 4 := runH cert313_1_4_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_1_2 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,1)] 62213445 123831552 863 983 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_1_2 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,1)] 863 983 4 := runH cert313_1_4_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_1_3 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,1)] 62213445 123831552 983 1103 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_1_3 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,1)] 983 1103 4 := runH cert313_1_4_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_1_4 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,1)] 62213445 123831552 1103 1223 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_1_4 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,1)] 1103 1223 4 := runH cert313_1_4_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_1_5 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,1)] 62213445 123831552 1223 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_1_5 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,1)] 1223 0 4 := runH cert313_1_4_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert313_1_4_1 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,1)] 633 0 4 := ext_splitH ecert313_1_4_1_0 (ext_splitH ecert313_1_4_1_1 (ext_splitH ecert313_1_4_1_2 (ext_splitH ecert313_1_4_1_3 (ext_splitH ecert313_1_4_1_4 (ecert313_1_4_1_5)))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_2_0 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,2)] 39256683795 78137905248 633 753 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_2_0 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,2)] 633 753 4 := runH cert313_1_4_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_2_1 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,2)] 39256683795 78137905248 753 873 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_2_1 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,2)] 753 873 4 := runH cert313_1_4_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_2_2 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,2)] 39256683795 78137905248 873 993 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_2_2 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,2)] 873 993 4 := runH cert313_1_4_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_2_3 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,2)] 39256683795 78137905248 993 1113 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_2_3 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,2)] 993 1113 4 := runH cert313_1_4_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_2_4 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,2)] 39256683795 78137905248 1113 1233 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_2_4 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,2)] 1113 1233 4 := runH cert313_1_4_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_4_2_5 : PLift ((goH holes313 4 [(3,2),(5,1),(7,1),(313,1),(631,2)] 39256683795 78137905248 1233 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_4_2_5 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,2)] 1233 0 4 := runH cert313_1_4_2_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert313_1_4_2 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1),(631,2)] 633 0 4 := ext_splitH ecert313_1_4_2_0 (ext_splitH ecert313_1_4_2_1 (ext_splitH ecert313_1_4_2_2 (ext_splitH ecert313_1_4_2_3 (ext_splitH ecert313_1_4_2_4 (ecert313_1_4_2_5)))))
private lemma ecert313_1_4 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 631 633 5 := peelH (by decide) (by decide) (by intro f hf hu; interval_cases f; exact subcert313_1_4_1; exact subcert313_1_4_2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_5 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 633 643 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_5 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 633 643 5 := runH cert313_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_6 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 643 647 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_6 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 643 647 5 := runH cert313_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_7 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 647 653 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_7 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 647 653 5 := runH cert313_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_8 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 653 659 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_8 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 653 659 5 := runH cert313_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_9 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 659 661 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_9 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 659 661 5 := runH cert313_1_9.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_10 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 661 677 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_10 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 661 677 5 := runH cert313_1_10.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_11 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 677 691 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_11 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 677 691 5 := runH cert313_1_11.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_12 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 691 733 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_12 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 691 733 5 := runH cert313_1_12.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_1_13 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,1)] 98595 195936 733 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_1_13 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 733 0 5 := runH cert313_1_13.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all313_1 : ExtH holes313 [(3,2),(5,1),(7,1),(313,1)] 315 0 5 := ext_splitH ecert313_1_0 (ext_splitH ecert313_1_1 (ext_splitH ecert313_1_2 (ext_splitH ecert313_1_3 (ext_splitH ecert313_1_4 (ext_splitH ecert313_1_5 (ext_splitH ecert313_1_6 (ext_splitH ecert313_1_7 (ext_splitH ecert313_1_8 (ext_splitH ecert313_1_9 (ext_splitH ecert313_1_10 (ext_splitH ecert313_1_11 (ext_splitH ecert313_1_12 (ecert313_1_13)))))))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_2_0 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,2)] 30860235 61328592 315 415 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_2_0 : ExtH holes313 [(3,2),(5,1),(7,1),(313,2)] 315 415 5 := runH cert313_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_2_1 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,2)] 30860235 61328592 415 515 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_2_1 : ExtH holes313 [(3,2),(5,1),(7,1),(313,2)] 415 515 5 := runH cert313_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_2_2 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,2)] 30860235 61328592 515 615 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_2_2 : ExtH holes313 [(3,2),(5,1),(7,1),(313,2)] 515 615 5 := runH cert313_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_2_3 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,2)] 30860235 61328592 615 715 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_2_3 : ExtH holes313 [(3,2),(5,1),(7,1),(313,2)] 615 715 5 := runH cert313_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert313_2_4 : PLift ((goH holes313 5 [(3,2),(5,1),(7,1),(313,2)] 30860235 61328592 715 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert313_2_4 : ExtH holes313 [(3,2),(5,1),(7,1),(313,2)] 715 0 5 := runH cert313_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all313_2 : ExtH holes313 [(3,2),(5,1),(7,1),(313,2)] 315 0 5 := ext_splitH ecert313_2_0 (ext_splitH ecert313_2_1 (ext_splitH ecert313_2_2 (ext_splitH ecert313_2_3 (ecert313_2_4))))
private lemma small313 : Ext [(3,2),(5,1),(7,1)] 313 315 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert313.down (by intro e he hu; interval_cases e; exact all313_1; exact all313_2)

private def holes317 : List ℕ := [630, 942, 1578, 2214, 2850, 3798]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert317 : PLift (holes317=firstHoles 317) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_0 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 319 419 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_0 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 319 419 5 := runH cert317_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_1 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 419 519 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_1 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 419 519 5 := runH cert317_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_2 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 519 619 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_2 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 519 619 5 := runH cert317_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_3 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 619 641 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_3 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 619 641 5 := runH cert317_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_4 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 641 643 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_4 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 641 643 5 := runH cert317_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_5 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 643 647 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_5 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 643 647 5 := runH cert317_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_6 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 647 653 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_6 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 647 653 5 := runH cert317_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_7 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 653 659 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_7 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 653 659 5 := runH cert317_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_8 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 659 661 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_8 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 659 661 5 := runH cert317_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_9 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 661 677 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_9 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 661 677 5 := runH cert317_1_9.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_10 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 677 701 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_10 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 677 701 5 := runH cert317_1_10.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_1_11 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,1)] 99855 198432 701 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_1_11 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 701 0 5 := runH cert317_1_11.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all317_1 : ExtH holes317 [(3,2),(5,1),(7,1),(317,1)] 319 0 5 := ext_splitH ecert317_1_0 (ext_splitH ecert317_1_1 (ext_splitH ecert317_1_2 (ext_splitH ecert317_1_3 (ext_splitH ecert317_1_4 (ext_splitH ecert317_1_5 (ext_splitH ecert317_1_6 (ext_splitH ecert317_1_7 (ext_splitH ecert317_1_8 (ext_splitH ecert317_1_9 (ext_splitH ecert317_1_10 (ecert317_1_11)))))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_2_0 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,2)] 31654035 62903568 319 419 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_2_0 : ExtH holes317 [(3,2),(5,1),(7,1),(317,2)] 319 419 5 := runH cert317_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_2_1 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,2)] 31654035 62903568 419 519 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_2_1 : ExtH holes317 [(3,2),(5,1),(7,1),(317,2)] 419 519 5 := runH cert317_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_2_2 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,2)] 31654035 62903568 519 619 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_2_2 : ExtH holes317 [(3,2),(5,1),(7,1),(317,2)] 519 619 5 := runH cert317_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_2_3 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,2)] 31654035 62903568 619 719 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_2_3 : ExtH holes317 [(3,2),(5,1),(7,1),(317,2)] 619 719 5 := runH cert317_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert317_2_4 : PLift ((goH holes317 5 [(3,2),(5,1),(7,1),(317,2)] 31654035 62903568 719 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert317_2_4 : ExtH holes317 [(3,2),(5,1),(7,1),(317,2)] 719 0 5 := runH cert317_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all317_2 : ExtH holes317 [(3,2),(5,1),(7,1),(317,2)] 319 0 5 := ext_splitH ecert317_2_0 (ext_splitH ecert317_2_1 (ext_splitH ecert317_2_2 (ext_splitH ecert317_2_3 (ecert317_2_4))))
private lemma small317 : Ext [(3,2),(5,1),(7,1)] 317 319 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert317.down (by intro e he hu; interval_cases e; exact all317_1; exact all317_2)

private def holes331 : List ℕ := [642, 966, 978, 990, 1638, 1962, 2298, 2634, 2958, 3954]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert331 : PLift (holes331=firstHoles 331) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_0 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 333 347 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_0 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 333 347 5 := runH cert331_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_1 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 347 349 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_1 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 347 349 5 := runH cert331_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_2 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 349 449 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_2 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 349 449 5 := runH cert331_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_3 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 449 549 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_3 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 449 549 5 := runH cert331_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_4 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 549 647 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_4 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 549 647 5 := runH cert331_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_5 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 647 659 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_5 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 647 659 5 := runH cert331_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_6 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 659 677 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_6 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 659 677 5 := runH cert331_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_7 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 677 777 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_7 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 677 777 5 := runH cert331_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_1_8 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,1)] 104265 207168 777 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_1_8 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 777 0 5 := runH cert331_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all331_1 : ExtH holes331 [(3,2),(5,1),(7,1),(331,1)] 333 0 5 := ext_splitH ecert331_1_0 (ext_splitH ecert331_1_1 (ext_splitH ecert331_1_2 (ext_splitH ecert331_1_3 (ext_splitH ecert331_1_4 (ext_splitH ecert331_1_5 (ext_splitH ecert331_1_6 (ext_splitH ecert331_1_7 (ecert331_1_8))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_2_0 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,2)] 34511715 68573232 333 433 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_2_0 : ExtH holes331 [(3,2),(5,1),(7,1),(331,2)] 333 433 5 := runH cert331_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_2_1 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,2)] 34511715 68573232 433 533 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_2_1 : ExtH holes331 [(3,2),(5,1),(7,1),(331,2)] 433 533 5 := runH cert331_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_2_2 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,2)] 34511715 68573232 533 633 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_2_2 : ExtH holes331 [(3,2),(5,1),(7,1),(331,2)] 533 633 5 := runH cert331_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_2_3 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,2)] 34511715 68573232 633 733 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_2_3 : ExtH holes331 [(3,2),(5,1),(7,1),(331,2)] 633 733 5 := runH cert331_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert331_2_4 : PLift ((goH holes331 5 [(3,2),(5,1),(7,1),(331,2)] 34511715 68573232 733 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert331_2_4 : ExtH holes331 [(3,2),(5,1),(7,1),(331,2)] 733 0 5 := runH cert331_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all331_2 : ExtH holes331 [(3,2),(5,1),(7,1),(331,2)] 333 0 5 := ext_splitH ecert331_2_0 (ext_splitH ecert331_2_1 (ext_splitH ecert331_2_2 (ext_splitH ecert331_2_3 (ecert331_2_4))))
private lemma small331 : Ext [(3,2),(5,1),(7,1)] 331 333 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert331.down (by intro e he hu; interval_cases e; exact all331_1; exact all331_2)

private def holes337 : List ℕ := [654, 966, 978, 990, 1002, 1662, 1998, 2334, 2670, 3006]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert337 : PLift (holes337=firstHoles 337) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_0 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,1)] 106155 210912 339 347 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_0 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 339 347 5 := runH cert337_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_0 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 349 469 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_0 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 349 469 4 := runH cert337_1_1_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_1 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 469 589 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_1 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 469 589 4 := runH cert337_1_1_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_2 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 589 691 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_2 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 589 691 4 := runH cert337_1_1_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_3 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 691 739 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_3 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 691 739 4 := runH cert337_1_1_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_4 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 739 787 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_4 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 739 787 4 := runH cert337_1_1_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_5 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 787 853 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_5 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 787 853 4 := runH cert337_1_1_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_6 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 853 941 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_6 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 853 941 4 := runH cert337_1_1_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_7 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 941 1061 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_7 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 941 1061 4 := runH cert337_1_1_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_8 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 1061 1181 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_8 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 1061 1181 4 := runH cert337_1_1_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_1_9 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,1)] 36835785 73397376 1181 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_1_9 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 1181 0 4 := runH cert337_1_1_1_9.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert337_1_1_1 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,1)] 349 0 4 := ext_splitH ecert337_1_1_1_0 (ext_splitH ecert337_1_1_1_1 (ext_splitH ecert337_1_1_1_2 (ext_splitH ecert337_1_1_1_3 (ext_splitH ecert337_1_1_1_4 (ext_splitH ecert337_1_1_1_5 (ext_splitH ecert337_1_1_1_6 (ext_splitH ecert337_1_1_1_7 (ext_splitH ecert337_1_1_1_8 (ecert337_1_1_1_9)))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_2_0 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,2)] 12782017395 25469100384 349 469 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_2_0 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 349 469 4 := runH cert337_1_1_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_2_1 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,2)] 12782017395 25469100384 469 589 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_2_1 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 469 589 4 := runH cert337_1_1_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_2_2 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,2)] 12782017395 25469100384 589 709 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_2_2 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 589 709 4 := runH cert337_1_1_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_2_3 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,2)] 12782017395 25469100384 709 829 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_2_3 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 709 829 4 := runH cert337_1_1_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_2_4 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,2)] 12782017395 25469100384 829 949 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_2_4 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 829 949 4 := runH cert337_1_1_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_2_5 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,2)] 12782017395 25469100384 949 1069 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_2_5 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 949 1069 4 := runH cert337_1_1_2_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_2_6 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,2)] 12782017395 25469100384 1069 1189 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_2_6 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 1069 1189 4 := runH cert337_1_1_2_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_1_2_7 : PLift ((goH holes337 4 [(3,2),(5,1),(7,1),(337,1),(347,2)] 12782017395 25469100384 1189 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_1_2_7 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 1189 0 4 := runH cert337_1_1_2_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert337_1_1_2 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1),(347,2)] 349 0 4 := ext_splitH ecert337_1_1_2_0 (ext_splitH ecert337_1_1_2_1 (ext_splitH ecert337_1_1_2_2 (ext_splitH ecert337_1_1_2_3 (ext_splitH ecert337_1_1_2_4 (ext_splitH ecert337_1_1_2_5 (ext_splitH ecert337_1_1_2_6 (ecert337_1_1_2_7)))))))
private lemma ecert337_1_1 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 347 349 5 := peelH (by decide) (by decide) (by intro f hf hu; interval_cases f; exact subcert337_1_1_1; exact subcert337_1_1_2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_2 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,1)] 106155 210912 349 449 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_2 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 349 449 5 := runH cert337_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_3 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,1)] 106155 210912 449 549 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_3 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 449 549 5 := runH cert337_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_4 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,1)] 106155 210912 549 649 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_4 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 549 649 5 := runH cert337_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_5 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,1)] 106155 210912 649 677 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_5 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 649 677 5 := runH cert337_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_6 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,1)] 106155 210912 677 777 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_6 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 677 777 5 := runH cert337_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_1_7 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,1)] 106155 210912 777 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_1_7 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 777 0 5 := runH cert337_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all337_1 : ExtH holes337 [(3,2),(5,1),(7,1),(337,1)] 339 0 5 := ext_splitH ecert337_1_0 (ext_splitH ecert337_1_1 (ext_splitH ecert337_1_2 (ext_splitH ecert337_1_3 (ext_splitH ecert337_1_4 (ext_splitH ecert337_1_5 (ext_splitH ecert337_1_6 (ecert337_1_7)))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_2_0 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,2)] 35774235 71077968 339 439 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_2_0 : ExtH holes337 [(3,2),(5,1),(7,1),(337,2)] 339 439 5 := runH cert337_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_2_1 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,2)] 35774235 71077968 439 539 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_2_1 : ExtH holes337 [(3,2),(5,1),(7,1),(337,2)] 439 539 5 := runH cert337_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_2_2 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,2)] 35774235 71077968 539 639 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_2_2 : ExtH holes337 [(3,2),(5,1),(7,1),(337,2)] 539 639 5 := runH cert337_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_2_3 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,2)] 35774235 71077968 639 739 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_2_3 : ExtH holes337 [(3,2),(5,1),(7,1),(337,2)] 639 739 5 := runH cert337_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert337_2_4 : PLift ((goH holes337 5 [(3,2),(5,1),(7,1),(337,2)] 35774235 71077968 739 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert337_2_4 : ExtH holes337 [(3,2),(5,1),(7,1),(337,2)] 739 0 5 := runH cert337_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all337_2 : ExtH holes337 [(3,2),(5,1),(7,1),(337,2)] 339 0 5 := ext_splitH ecert337_2_0 (ext_splitH ecert337_2_1 (ext_splitH ecert337_2_2 (ext_splitH ecert337_2_3 (ecert337_2_4))))
private lemma small337 : Ext [(3,2),(5,1),(7,1)] 337 339 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert337.down (by intro e he hu; interval_cases e; exact all337_1; exact all337_2)

private def holes347 : List ℕ := [654, 978, 990, 1002, 1014, 1026, 1038, 1698, 2046, 2394, 2742, 3090]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert347 : PLift (holes347=firstHoles 347) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_1_0 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,1)] 109305 217152 349 449 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_1_0 : ExtH holes347 [(3,2),(5,1),(7,1),(347,1)] 349 449 5 := runH cert347_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_1_1 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,1)] 109305 217152 449 549 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_1_1 : ExtH holes347 [(3,2),(5,1),(7,1),(347,1)] 449 549 5 := runH cert347_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_1_2 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,1)] 109305 217152 549 649 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_1_2 : ExtH holes347 [(3,2),(5,1),(7,1),(347,1)] 549 649 5 := runH cert347_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_1_3 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,1)] 109305 217152 649 691 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_1_3 : ExtH holes347 [(3,2),(5,1),(7,1),(347,1)] 649 691 5 := runH cert347_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_1_4 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,1)] 109305 217152 691 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_1_4 : ExtH holes347 [(3,2),(5,1),(7,1),(347,1)] 691 0 5 := runH cert347_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all347_1 : ExtH holes347 [(3,2),(5,1),(7,1),(347,1)] 349 0 5 := ext_splitH ecert347_1_0 (ext_splitH ecert347_1_1 (ext_splitH ecert347_1_2 (ext_splitH ecert347_1_3 (ecert347_1_4))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_2_0 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,2)] 37928835 75352368 349 449 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_2_0 : ExtH holes347 [(3,2),(5,1),(7,1),(347,2)] 349 449 5 := runH cert347_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_2_1 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,2)] 37928835 75352368 449 549 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_2_1 : ExtH holes347 [(3,2),(5,1),(7,1),(347,2)] 449 549 5 := runH cert347_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_2_2 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,2)] 37928835 75352368 549 649 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_2_2 : ExtH holes347 [(3,2),(5,1),(7,1),(347,2)] 549 649 5 := runH cert347_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_2_3 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,2)] 37928835 75352368 649 749 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_2_3 : ExtH holes347 [(3,2),(5,1),(7,1),(347,2)] 649 749 5 := runH cert347_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert347_2_4 : PLift ((goH holes347 5 [(3,2),(5,1),(7,1),(347,2)] 37928835 75352368 749 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert347_2_4 : ExtH holes347 [(3,2),(5,1),(7,1),(347,2)] 749 0 5 := runH cert347_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all347_2 : ExtH holes347 [(3,2),(5,1),(7,1),(347,2)] 349 0 5 := ext_splitH ecert347_2_0 (ext_splitH ecert347_2_1 (ext_splitH ecert347_2_2 (ext_splitH ecert347_2_3 (ecert347_2_4))))
private lemma small347 : Ext [(3,2),(5,1),(7,1)] 347 349 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert347.down (by intro e he hu; interval_cases e; exact all347_1; exact all347_2)

private def holes349 : List ℕ := [666, 978, 990, 1002, 1014, 1026, 1038, 1710, 2058, 2406, 2754, 3102]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert349 : PLift (holes349=firstHoles 349) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_0 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,1)] 109935 218400 351 353 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_0 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 351 353 5 := runH cert349_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_0 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 355 475 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_0 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 355 475 4 := runH cert349_1_1_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_1 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 475 595 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 475 595 4 := runH cert349_1_1_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_2 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 595 715 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 595 715 4 := runH cert349_1_1_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_3 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 715 761 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_3 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 715 761 4 := runH cert349_1_1_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_4 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 761 829 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_4 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 761 829 4 := runH cert349_1_1_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_5 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 829 949 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_5 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 829 949 4 := runH cert349_1_1_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_6 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 949 1069 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_6 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 949 1069 4 := runH cert349_1_1_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_7 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 1069 1189 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_7 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 1069 1189 4 := runH cert349_1_1_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_1_8 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,1)] 38807055 77313600 1189 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_1_8 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 1189 0 4 := runH cert349_1_1_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert349_1_1_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,1)] 355 0 4 := ext_splitH ecert349_1_1_1_0 (ext_splitH ecert349_1_1_1_1 (ext_splitH ecert349_1_1_1_2 (ext_splitH ecert349_1_1_1_3 (ext_splitH ecert349_1_1_1_4 (ext_splitH ecert349_1_1_1_5 (ext_splitH ecert349_1_1_1_6 (ext_splitH ecert349_1_1_1_7 (ecert349_1_1_1_8))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_2_0 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,2)] 13698890415 27291919200 355 475 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_2_0 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 355 475 4 := runH cert349_1_1_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_2_1 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,2)] 13698890415 27291919200 475 595 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_2_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 475 595 4 := runH cert349_1_1_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_2_2 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,2)] 13698890415 27291919200 595 715 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_2_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 595 715 4 := runH cert349_1_1_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_2_3 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,2)] 13698890415 27291919200 715 835 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_2_3 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 715 835 4 := runH cert349_1_1_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_2_4 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,2)] 13698890415 27291919200 835 955 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_2_4 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 835 955 4 := runH cert349_1_1_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_2_5 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,2)] 13698890415 27291919200 955 1075 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_2_5 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 955 1075 4 := runH cert349_1_1_2_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_2_6 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,2)] 13698890415 27291919200 1075 1195 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_2_6 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 1075 1195 4 := runH cert349_1_1_2_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_1_2_7 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(353,2)] 13698890415 27291919200 1195 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_1_2_7 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 1195 0 4 := runH cert349_1_1_2_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert349_1_1_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(353,2)] 355 0 4 := ext_splitH ecert349_1_1_2_0 (ext_splitH ecert349_1_1_2_1 (ext_splitH ecert349_1_1_2_2 (ext_splitH ecert349_1_1_2_3 (ext_splitH ecert349_1_1_2_4 (ext_splitH ecert349_1_1_2_5 (ext_splitH ecert349_1_1_2_6 (ecert349_1_1_2_7)))))))
private lemma ecert349_1_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 353 355 5 := peelH (by decide) (by decide) (by intro f hf hu; interval_cases f; exact subcert349_1_1_1; exact subcert349_1_1_2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_2 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,1)] 109935 218400 355 359 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 355 359 5 := runH cert349_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_0 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 361 481 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_0 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 361 481 4 := runH cert349_1_3_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_1 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 481 601 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 481 601 4 := runH cert349_1_3_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_2 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 601 719 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 601 719 4 := runH cert349_1_3_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_3 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 719 769 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_3 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 719 769 4 := runH cert349_1_3_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_4 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 769 853 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_4 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 769 853 4 := runH cert349_1_3_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_5 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 853 973 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_5 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 853 973 4 := runH cert349_1_3_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_6 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 973 1093 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_6 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 973 1093 4 := runH cert349_1_3_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_7 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 1093 1213 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_7 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 1093 1213 4 := runH cert349_1_3_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_1_8 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,1)] 39466665 78624000 1213 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_1_8 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 1213 0 4 := runH cert349_1_3_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert349_1_3_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,1)] 361 0 4 := ext_splitH ecert349_1_3_1_0 (ext_splitH ecert349_1_3_1_1 (ext_splitH ecert349_1_3_1_2 (ext_splitH ecert349_1_3_1_3 (ext_splitH ecert349_1_3_1_4 (ext_splitH ecert349_1_3_1_5 (ext_splitH ecert349_1_3_1_6 (ext_splitH ecert349_1_3_1_7 (ecert349_1_3_1_8))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_2_0 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,2)] 14168532735 28226234400 361 481 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_2_0 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 361 481 4 := runH cert349_1_3_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_2_1 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,2)] 14168532735 28226234400 481 601 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_2_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 481 601 4 := runH cert349_1_3_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_2_2 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,2)] 14168532735 28226234400 601 721 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_2_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 601 721 4 := runH cert349_1_3_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_2_3 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,2)] 14168532735 28226234400 721 841 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_2_3 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 721 841 4 := runH cert349_1_3_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_2_4 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,2)] 14168532735 28226234400 841 961 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_2_4 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 841 961 4 := runH cert349_1_3_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_2_5 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,2)] 14168532735 28226234400 961 1081 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_2_5 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 961 1081 4 := runH cert349_1_3_2_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_2_6 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,2)] 14168532735 28226234400 1081 1201 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_2_6 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 1081 1201 4 := runH cert349_1_3_2_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_3_2_7 : PLift ((goH holes349 4 [(3,2),(5,1),(7,1),(349,1),(359,2)] 14168532735 28226234400 1201 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_3_2_7 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 1201 0 4 := runH cert349_1_3_2_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert349_1_3_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1),(359,2)] 361 0 4 := ext_splitH ecert349_1_3_2_0 (ext_splitH ecert349_1_3_2_1 (ext_splitH ecert349_1_3_2_2 (ext_splitH ecert349_1_3_2_3 (ext_splitH ecert349_1_3_2_4 (ext_splitH ecert349_1_3_2_5 (ext_splitH ecert349_1_3_2_6 (ecert349_1_3_2_7)))))))
private lemma ecert349_1_3 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 359 361 5 := peelH (by decide) (by decide) (by intro f hf hu; interval_cases f; exact subcert349_1_3_1; exact subcert349_1_3_2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_4 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,1)] 109935 218400 361 461 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_4 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 361 461 5 := runH cert349_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_5 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,1)] 109935 218400 461 561 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_5 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 461 561 5 := runH cert349_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_6 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,1)] 109935 218400 561 661 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_6 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 561 661 5 := runH cert349_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_7 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,1)] 109935 218400 661 761 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_7 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 661 761 5 := runH cert349_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_1_8 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,1)] 109935 218400 761 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_1_8 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 761 0 5 := runH cert349_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all349_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,1)] 351 0 5 := ext_splitH ecert349_1_0 (ext_splitH ecert349_1_1 (ext_splitH ecert349_1_2 (ext_splitH ecert349_1_3 (ext_splitH ecert349_1_4 (ext_splitH ecert349_1_5 (ext_splitH ecert349_1_6 (ext_splitH ecert349_1_7 (ecert349_1_8))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_2_0 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,2)] 38367315 76222224 351 451 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_2_0 : ExtH holes349 [(3,2),(5,1),(7,1),(349,2)] 351 451 5 := runH cert349_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_2_1 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,2)] 38367315 76222224 451 551 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_2_1 : ExtH holes349 [(3,2),(5,1),(7,1),(349,2)] 451 551 5 := runH cert349_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_2_2 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,2)] 38367315 76222224 551 651 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_2_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,2)] 551 651 5 := runH cert349_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_2_3 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,2)] 38367315 76222224 651 751 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_2_3 : ExtH holes349 [(3,2),(5,1),(7,1),(349,2)] 651 751 5 := runH cert349_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert349_2_4 : PLift ((goH holes349 5 [(3,2),(5,1),(7,1),(349,2)] 38367315 76222224 751 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert349_2_4 : ExtH holes349 [(3,2),(5,1),(7,1),(349,2)] 751 0 5 := runH cert349_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all349_2 : ExtH holes349 [(3,2),(5,1),(7,1),(349,2)] 351 0 5 := ext_splitH ecert349_2_0 (ext_splitH ecert349_2_1 (ext_splitH ecert349_2_2 (ext_splitH ecert349_2_3 (ecert349_2_4))))
private lemma small349 : Ext [(3,2),(5,1),(7,1)] 349 351 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert349.down (by intro e he hu; interval_cases e; exact all349_1; exact all349_2)

private def holes353 : List ℕ := [666, 978, 990, 1002, 1014, 1026, 1038, 1050, 1722, 2082, 2430, 2778, 3138]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert353 : PLift (holes353=firstHoles 353) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_0 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,1)] 111195 220896 355 359 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_0 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1)] 355 359 5 := runH cert353_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_0 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 361 481 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_0 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 361 481 4 := runH cert353_1_1_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_1 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 481 601 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_1 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 481 601 4 := runH cert353_1_1_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_2 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 601 721 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_2 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 601 721 4 := runH cert353_1_1_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_3 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 721 773 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_3 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 721 773 4 := runH cert353_1_1_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_4 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 773 859 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_4 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 773 859 4 := runH cert353_1_1_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_5 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 859 979 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_5 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 859 979 4 := runH cert353_1_1_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_6 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 979 1099 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_6 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 979 1099 4 := runH cert353_1_1_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_7 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 1099 1219 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_7 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 1099 1219 4 := runH cert353_1_1_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_1_8 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,1)] 39919005 79522560 1219 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_1_8 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 1219 0 4 := runH cert353_1_1_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert353_1_1_1 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,1)] 361 0 4 := ext_splitH ecert353_1_1_1_0 (ext_splitH ecert353_1_1_1_1 (ext_splitH ecert353_1_1_1_2 (ext_splitH ecert353_1_1_1_3 (ext_splitH ecert353_1_1_1_4 (ext_splitH ecert353_1_1_1_5 (ext_splitH ecert353_1_1_1_6 (ext_splitH ecert353_1_1_1_7 (ecert353_1_1_1_8))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_2_0 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,2)] 14330922795 28548819936 361 481 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_2_0 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 361 481 4 := runH cert353_1_1_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_2_1 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,2)] 14330922795 28548819936 481 601 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_2_1 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 481 601 4 := runH cert353_1_1_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_2_2 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,2)] 14330922795 28548819936 601 721 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_2_2 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 601 721 4 := runH cert353_1_1_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_2_3 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,2)] 14330922795 28548819936 721 841 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_2_3 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 721 841 4 := runH cert353_1_1_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_2_4 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,2)] 14330922795 28548819936 841 961 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_2_4 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 841 961 4 := runH cert353_1_1_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_2_5 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,2)] 14330922795 28548819936 961 1081 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_2_5 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 961 1081 4 := runH cert353_1_1_2_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_2_6 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,2)] 14330922795 28548819936 1081 1201 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_2_6 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 1081 1201 4 := runH cert353_1_1_2_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_1_2_7 : PLift ((goH holes353 4 [(3,2),(5,1),(7,1),(353,1),(359,2)] 14330922795 28548819936 1201 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_1_2_7 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 1201 0 4 := runH cert353_1_1_2_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert353_1_1_2 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1),(359,2)] 361 0 4 := ext_splitH ecert353_1_1_2_0 (ext_splitH ecert353_1_1_2_1 (ext_splitH ecert353_1_1_2_2 (ext_splitH ecert353_1_1_2_3 (ext_splitH ecert353_1_1_2_4 (ext_splitH ecert353_1_1_2_5 (ext_splitH ecert353_1_1_2_6 (ecert353_1_1_2_7)))))))
private lemma ecert353_1_1 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1)] 359 361 5 := peelH (by decide) (by decide) (by intro f hf hu; interval_cases f; exact subcert353_1_1_1; exact subcert353_1_1_2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_2 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,1)] 111195 220896 361 461 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_2 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1)] 361 461 5 := runH cert353_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_3 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,1)] 111195 220896 461 561 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_3 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1)] 461 561 5 := runH cert353_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_4 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,1)] 111195 220896 561 661 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_4 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1)] 561 661 5 := runH cert353_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_5 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,1)] 111195 220896 661 761 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_5 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1)] 661 761 5 := runH cert353_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_1_6 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,1)] 111195 220896 761 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_1_6 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1)] 761 0 5 := runH cert353_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all353_1 : ExtH holes353 [(3,2),(5,1),(7,1),(353,1)] 355 0 5 := ext_splitH ecert353_1_0 (ext_splitH ecert353_1_1 (ext_splitH ecert353_1_2 (ext_splitH ecert353_1_3 (ext_splitH ecert353_1_4 (ext_splitH ecert353_1_5 (ecert353_1_6))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_2_0 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,2)] 39251835 77976912 355 455 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_2_0 : ExtH holes353 [(3,2),(5,1),(7,1),(353,2)] 355 455 5 := runH cert353_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_2_1 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,2)] 39251835 77976912 455 555 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_2_1 : ExtH holes353 [(3,2),(5,1),(7,1),(353,2)] 455 555 5 := runH cert353_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_2_2 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,2)] 39251835 77976912 555 655 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_2_2 : ExtH holes353 [(3,2),(5,1),(7,1),(353,2)] 555 655 5 := runH cert353_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_2_3 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,2)] 39251835 77976912 655 755 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_2_3 : ExtH holes353 [(3,2),(5,1),(7,1),(353,2)] 655 755 5 := runH cert353_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert353_2_4 : PLift ((goH holes353 5 [(3,2),(5,1),(7,1),(353,2)] 39251835 77976912 755 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert353_2_4 : ExtH holes353 [(3,2),(5,1),(7,1),(353,2)] 755 0 5 := runH cert353_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all353_2 : ExtH holes353 [(3,2),(5,1),(7,1),(353,2)] 355 0 5 := ext_splitH ecert353_2_0 (ext_splitH ecert353_2_1 (ext_splitH ecert353_2_2 (ext_splitH ecert353_2_3 (ecert353_2_4))))
private lemma small353 : Ext [(3,2),(5,1),(7,1)] 353 355 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert353.down (by intro e he hu; interval_cases e; exact all353_1; exact all353_2)

private def holes359 : List ℕ := [666, 990, 1002, 1014, 1026, 1038, 1050, 1062, 1074, 1746, 2106, 2466, 2826, 3186]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert359 : PLift (holes359=firstHoles 359) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_1_0 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,1)] 113085 224640 361 461 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_1_0 : ExtH holes359 [(3,2),(5,1),(7,1),(359,1)] 361 461 5 := runH cert359_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_1_1 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,1)] 113085 224640 461 561 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_1_1 : ExtH holes359 [(3,2),(5,1),(7,1),(359,1)] 461 561 5 := runH cert359_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_1_2 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,1)] 113085 224640 561 661 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_1_2 : ExtH holes359 [(3,2),(5,1),(7,1),(359,1)] 561 661 5 := runH cert359_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_1_3 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,1)] 113085 224640 661 761 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_1_3 : ExtH holes359 [(3,2),(5,1),(7,1),(359,1)] 661 761 5 := runH cert359_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_1_4 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,1)] 113085 224640 761 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_1_4 : ExtH holes359 [(3,2),(5,1),(7,1),(359,1)] 761 0 5 := runH cert359_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all359_1 : ExtH holes359 [(3,2),(5,1),(7,1),(359,1)] 361 0 5 := ext_splitH ecert359_1_0 (ext_splitH ecert359_1_1 (ext_splitH ecert359_1_2 (ext_splitH ecert359_1_3 (ecert359_1_4))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_2_0 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,2)] 40597515 80646384 361 461 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_2_0 : ExtH holes359 [(3,2),(5,1),(7,1),(359,2)] 361 461 5 := runH cert359_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_2_1 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,2)] 40597515 80646384 461 561 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_2_1 : ExtH holes359 [(3,2),(5,1),(7,1),(359,2)] 461 561 5 := runH cert359_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_2_2 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,2)] 40597515 80646384 561 661 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_2_2 : ExtH holes359 [(3,2),(5,1),(7,1),(359,2)] 561 661 5 := runH cert359_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_2_3 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,2)] 40597515 80646384 661 761 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_2_3 : ExtH holes359 [(3,2),(5,1),(7,1),(359,2)] 661 761 5 := runH cert359_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert359_2_4 : PLift ((goH holes359 5 [(3,2),(5,1),(7,1),(359,2)] 40597515 80646384 761 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert359_2_4 : ExtH holes359 [(3,2),(5,1),(7,1),(359,2)] 761 0 5 := runH cert359_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all359_2 : ExtH holes359 [(3,2),(5,1),(7,1),(359,2)] 361 0 5 := ext_splitH ecert359_2_0 (ext_splitH ecert359_2_1 (ext_splitH ecert359_2_2 (ext_splitH ecert359_2_3 (ecert359_2_4))))
private lemma small359 : Ext [(3,2),(5,1),(7,1)] 359 361 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert359.down (by intro e he hu; interval_cases e; exact all359_1; exact all359_2)

private def holes367 : List ℕ := [678, 1002, 1014, 1026, 1038, 1050, 1062, 1074, 1086, 1098, 1782, 2142, 2514, 2886, 3246]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert367 : PLift (holes367=firstHoles 367) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_1_0 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,1)] 115605 229632 369 469 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_1_0 : ExtH holes367 [(3,2),(5,1),(7,1),(367,1)] 369 469 5 := runH cert367_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_1_1 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,1)] 115605 229632 469 569 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_1_1 : ExtH holes367 [(3,2),(5,1),(7,1),(367,1)] 469 569 5 := runH cert367_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_1_2 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,1)] 115605 229632 569 669 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_1_2 : ExtH holes367 [(3,2),(5,1),(7,1),(367,1)] 569 669 5 := runH cert367_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_1_3 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,1)] 115605 229632 669 769 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_1_3 : ExtH holes367 [(3,2),(5,1),(7,1),(367,1)] 669 769 5 := runH cert367_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_1_4 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,1)] 115605 229632 769 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_1_4 : ExtH holes367 [(3,2),(5,1),(7,1),(367,1)] 769 0 5 := runH cert367_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all367_1 : ExtH holes367 [(3,2),(5,1),(7,1),(367,1)] 369 0 5 := ext_splitH ecert367_1_0 (ext_splitH ecert367_1_1 (ext_splitH ecert367_1_2 (ext_splitH ecert367_1_3 (ecert367_1_4))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_2_0 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,2)] 42427035 84275568 369 469 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_2_0 : ExtH holes367 [(3,2),(5,1),(7,1),(367,2)] 369 469 5 := runH cert367_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_2_1 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,2)] 42427035 84275568 469 569 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_2_1 : ExtH holes367 [(3,2),(5,1),(7,1),(367,2)] 469 569 5 := runH cert367_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_2_2 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,2)] 42427035 84275568 569 669 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_2_2 : ExtH holes367 [(3,2),(5,1),(7,1),(367,2)] 569 669 5 := runH cert367_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_2_3 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,2)] 42427035 84275568 669 769 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_2_3 : ExtH holes367 [(3,2),(5,1),(7,1),(367,2)] 669 769 5 := runH cert367_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert367_2_4 : PLift ((goH holes367 5 [(3,2),(5,1),(7,1),(367,2)] 42427035 84275568 769 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert367_2_4 : ExtH holes367 [(3,2),(5,1),(7,1),(367,2)] 769 0 5 := runH cert367_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all367_2 : ExtH holes367 [(3,2),(5,1),(7,1),(367,2)] 369 0 5 := ext_splitH ecert367_2_0 (ext_splitH ecert367_2_1 (ext_splitH ecert367_2_2 (ext_splitH ecert367_2_3 (ecert367_2_4))))
private lemma small367 : Ext [(3,2),(5,1),(7,1)] 367 369 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert367.down (by intro e he hu; interval_cases e; exact all367_1; exact all367_2)

private def holes373 : List ℕ := [690, 1002, 1014, 1026, 1038, 1050, 1062, 1074, 1086, 1098, 1110, 1806, 2178, 2550, 2922, 3294]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert373 : PLift (holes373=firstHoles 373) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_0 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,1)] 117495 233376 375 379 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_0 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 375 379 5 := runH cert373_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_1_0 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,1)] 44530605 88682880 381 501 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_1_0 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 381 501 4 := runH cert373_1_1_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_1_1 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,1)] 44530605 88682880 501 621 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_1_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 501 621 4 := runH cert373_1_1_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_1_2 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,1)] 44530605 88682880 621 741 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_1_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 621 741 4 := runH cert373_1_1_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_1_3 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,1)] 44530605 88682880 741 861 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_1_3 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 741 861 4 := runH cert373_1_1_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_1_4 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,1)] 44530605 88682880 861 981 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_1_4 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 861 981 4 := runH cert373_1_1_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_1_5 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,1)] 44530605 88682880 981 1101 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_1_5 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 981 1101 4 := runH cert373_1_1_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_1_6 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,1)] 44530605 88682880 1101 1221 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_1_6 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 1101 1221 4 := runH cert373_1_1_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_1_7 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,1)] 44530605 88682880 1221 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_1_7 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 1221 0 4 := runH cert373_1_1_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert373_1_1_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,1)] 381 0 4 := ext_splitH ecert373_1_1_1_0 (ext_splitH ecert373_1_1_1_1 (ext_splitH ecert373_1_1_1_2 (ext_splitH ecert373_1_1_1_3 (ext_splitH ecert373_1_1_1_4 (ext_splitH ecert373_1_1_1_5 (ext_splitH ecert373_1_1_1_6 (ecert373_1_1_1_7)))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_2_0 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,2)] 16877099295 33611044896 381 501 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_2_0 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 381 501 4 := runH cert373_1_1_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_2_1 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,2)] 16877099295 33611044896 501 621 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_2_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 501 621 4 := runH cert373_1_1_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_2_2 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,2)] 16877099295 33611044896 621 741 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_2_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 621 741 4 := runH cert373_1_1_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_2_3 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,2)] 16877099295 33611044896 741 861 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_2_3 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 741 861 4 := runH cert373_1_1_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_2_4 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,2)] 16877099295 33611044896 861 981 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_2_4 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 861 981 4 := runH cert373_1_1_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_2_5 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,2)] 16877099295 33611044896 981 1101 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_2_5 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 981 1101 4 := runH cert373_1_1_2_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_2_6 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,2)] 16877099295 33611044896 1101 1221 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_2_6 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 1101 1221 4 := runH cert373_1_1_2_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_1_2_7 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(379,2)] 16877099295 33611044896 1221 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_1_2_7 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 1221 0 4 := runH cert373_1_1_2_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert373_1_1_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(379,2)] 381 0 4 := ext_splitH ecert373_1_1_2_0 (ext_splitH ecert373_1_1_2_1 (ext_splitH ecert373_1_1_2_2 (ext_splitH ecert373_1_1_2_3 (ext_splitH ecert373_1_1_2_4 (ext_splitH ecert373_1_1_2_5 (ext_splitH ecert373_1_1_2_6 (ecert373_1_1_2_7)))))))
private lemma ecert373_1_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 379 381 5 := peelH (by decide) (by decide) (by intro f hf hu; interval_cases f; exact subcert373_1_1_1; exact subcert373_1_1_2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_2 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,1)] 117495 233376 381 383 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 381 383 5 := runH cert373_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_1_0 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,1)] 45000585 89616384 385 505 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_1_0 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 385 505 4 := runH cert373_1_3_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_1_1 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,1)] 45000585 89616384 505 625 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_1_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 505 625 4 := runH cert373_1_3_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_1_2 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,1)] 45000585 89616384 625 745 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_1_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 625 745 4 := runH cert373_1_3_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_1_3 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,1)] 45000585 89616384 745 865 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_1_3 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 745 865 4 := runH cert373_1_3_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_1_4 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,1)] 45000585 89616384 865 985 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_1_4 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 865 985 4 := runH cert373_1_3_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_1_5 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,1)] 45000585 89616384 985 1105 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_1_5 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 985 1105 4 := runH cert373_1_3_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_1_6 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,1)] 45000585 89616384 1105 1225 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_1_6 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 1105 1225 4 := runH cert373_1_3_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_1_7 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,1)] 45000585 89616384 1225 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_1_7 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 1225 0 4 := runH cert373_1_3_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert373_1_3_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,1)] 385 0 4 := ext_splitH ecert373_1_3_1_0 (ext_splitH ecert373_1_3_1_1 (ext_splitH ecert373_1_3_1_2 (ext_splitH ecert373_1_3_1_3 (ext_splitH ecert373_1_3_1_4 (ext_splitH ecert373_1_3_1_5 (ext_splitH ecert373_1_3_1_6 (ecert373_1_3_1_7)))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_2_0 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,2)] 17235224055 34323308448 385 505 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_2_0 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 385 505 4 := runH cert373_1_3_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_2_1 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,2)] 17235224055 34323308448 505 625 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_2_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 505 625 4 := runH cert373_1_3_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_2_2 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,2)] 17235224055 34323308448 625 745 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_2_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 625 745 4 := runH cert373_1_3_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_2_3 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,2)] 17235224055 34323308448 745 865 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_2_3 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 745 865 4 := runH cert373_1_3_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_2_4 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,2)] 17235224055 34323308448 865 985 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_2_4 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 865 985 4 := runH cert373_1_3_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_2_5 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,2)] 17235224055 34323308448 985 1105 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_2_5 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 985 1105 4 := runH cert373_1_3_2_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_2_6 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,2)] 17235224055 34323308448 1105 1225 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_2_6 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 1105 1225 4 := runH cert373_1_3_2_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_3_2_7 : PLift ((goH holes373 4 [(3,2),(5,1),(7,1),(373,1),(383,2)] 17235224055 34323308448 1225 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_3_2_7 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 1225 0 4 := runH cert373_1_3_2_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert373_1_3_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1),(383,2)] 385 0 4 := ext_splitH ecert373_1_3_2_0 (ext_splitH ecert373_1_3_2_1 (ext_splitH ecert373_1_3_2_2 (ext_splitH ecert373_1_3_2_3 (ext_splitH ecert373_1_3_2_4 (ext_splitH ecert373_1_3_2_5 (ext_splitH ecert373_1_3_2_6 (ecert373_1_3_2_7)))))))
private lemma ecert373_1_3 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 383 385 5 := peelH (by decide) (by decide) (by intro f hf hu; interval_cases f; exact subcert373_1_3_1; exact subcert373_1_3_2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_4 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,1)] 117495 233376 385 485 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_4 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 385 485 5 := runH cert373_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_5 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,1)] 117495 233376 485 585 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_5 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 485 585 5 := runH cert373_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_6 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,1)] 117495 233376 585 685 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_6 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 585 685 5 := runH cert373_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_7 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,1)] 117495 233376 685 785 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_7 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 685 785 5 := runH cert373_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_1_8 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,1)] 117495 233376 785 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_1_8 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 785 0 5 := runH cert373_1_8.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all373_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,1)] 375 0 5 := ext_splitH ecert373_1_0 (ext_splitH ecert373_1_1 (ext_splitH ecert373_1_2 (ext_splitH ecert373_1_3 (ext_splitH ecert373_1_4 (ext_splitH ecert373_1_5 (ext_splitH ecert373_1_6 (ext_splitH ecert373_1_7 (ecert373_1_8))))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_2_0 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,2)] 43825635 87049872 375 475 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_2_0 : ExtH holes373 [(3,2),(5,1),(7,1),(373,2)] 375 475 5 := runH cert373_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_2_1 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,2)] 43825635 87049872 475 575 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_2_1 : ExtH holes373 [(3,2),(5,1),(7,1),(373,2)] 475 575 5 := runH cert373_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_2_2 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,2)] 43825635 87049872 575 675 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_2_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,2)] 575 675 5 := runH cert373_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_2_3 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,2)] 43825635 87049872 675 775 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_2_3 : ExtH holes373 [(3,2),(5,1),(7,1),(373,2)] 675 775 5 := runH cert373_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert373_2_4 : PLift ((goH holes373 5 [(3,2),(5,1),(7,1),(373,2)] 43825635 87049872 775 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert373_2_4 : ExtH holes373 [(3,2),(5,1),(7,1),(373,2)] 775 0 5 := runH cert373_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all373_2 : ExtH holes373 [(3,2),(5,1),(7,1),(373,2)] 375 0 5 := ext_splitH ecert373_2_0 (ext_splitH ecert373_2_1 (ext_splitH ecert373_2_2 (ext_splitH ecert373_2_3 (ecert373_2_4))))
private lemma small373 : Ext [(3,2),(5,1),(7,1)] 373 375 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert373.down (by intro e he hu; interval_cases e; exact all373_1; exact all373_2)

private def holes379 : List ℕ := [690, 1014, 1026, 1038, 1050, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1830, 2202, 2586, 2970, 3342]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert379 : PLift (holes379=firstHoles 379) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_0 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,1)] 119385 237120 381 383 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_0 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1)] 381 383 5 := runH cert379_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_1_0 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,1)] 45724455 91054080 385 505 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_1_0 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 385 505 4 := runH cert379_1_1_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_1_1 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,1)] 45724455 91054080 505 625 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_1_1 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 505 625 4 := runH cert379_1_1_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_1_2 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,1)] 45724455 91054080 625 745 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_1_2 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 625 745 4 := runH cert379_1_1_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_1_3 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,1)] 45724455 91054080 745 865 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_1_3 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 745 865 4 := runH cert379_1_1_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_1_4 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,1)] 45724455 91054080 865 985 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_1_4 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 865 985 4 := runH cert379_1_1_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_1_5 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,1)] 45724455 91054080 985 1105 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_1_5 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 985 1105 4 := runH cert379_1_1_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_1_6 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,1)] 45724455 91054080 1105 1225 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_1_6 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 1105 1225 4 := runH cert379_1_1_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_1_7 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,1)] 45724455 91054080 1225 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_1_7 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 1225 0 4 := runH cert379_1_1_1_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert379_1_1_1 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,1)] 385 0 4 := ext_splitH ecert379_1_1_1_0 (ext_splitH ecert379_1_1_1_1 (ext_splitH ecert379_1_1_1_2 (ext_splitH ecert379_1_1_1_3 (ext_splitH ecert379_1_1_1_4 (ext_splitH ecert379_1_1_1_5 (ext_splitH ecert379_1_1_1_6 (ecert379_1_1_1_7)))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_2_0 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,2)] 17512466265 34873949760 385 505 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_2_0 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 385 505 4 := runH cert379_1_1_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_2_1 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,2)] 17512466265 34873949760 505 625 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_2_1 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 505 625 4 := runH cert379_1_1_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_2_2 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,2)] 17512466265 34873949760 625 745 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_2_2 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 625 745 4 := runH cert379_1_1_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_2_3 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,2)] 17512466265 34873949760 745 865 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_2_3 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 745 865 4 := runH cert379_1_1_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_2_4 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,2)] 17512466265 34873949760 865 985 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_2_4 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 865 985 4 := runH cert379_1_1_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_2_5 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,2)] 17512466265 34873949760 985 1105 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_2_5 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 985 1105 4 := runH cert379_1_1_2_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_2_6 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,2)] 17512466265 34873949760 1105 1225 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_2_6 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 1105 1225 4 := runH cert379_1_1_2_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_1_2_7 : PLift ((goH holes379 4 [(3,2),(5,1),(7,1),(379,1),(383,2)] 17512466265 34873949760 1225 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_1_2_7 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 1225 0 4 := runH cert379_1_1_2_7.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma subcert379_1_1_2 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1),(383,2)] 385 0 4 := ext_splitH ecert379_1_1_2_0 (ext_splitH ecert379_1_1_2_1 (ext_splitH ecert379_1_1_2_2 (ext_splitH ecert379_1_1_2_3 (ext_splitH ecert379_1_1_2_4 (ext_splitH ecert379_1_1_2_5 (ext_splitH ecert379_1_1_2_6 (ecert379_1_1_2_7)))))))
private lemma ecert379_1_1 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1)] 383 385 5 := peelH (by decide) (by decide) (by intro f hf hu; interval_cases f; exact subcert379_1_1_1; exact subcert379_1_1_2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_2 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,1)] 119385 237120 385 485 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_2 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1)] 385 485 5 := runH cert379_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_3 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,1)] 119385 237120 485 585 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_3 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1)] 485 585 5 := runH cert379_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_4 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,1)] 119385 237120 585 685 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_4 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1)] 585 685 5 := runH cert379_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_5 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,1)] 119385 237120 685 785 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_5 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1)] 685 785 5 := runH cert379_1_5.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_1_6 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,1)] 119385 237120 785 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_1_6 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1)] 785 0 5 := runH cert379_1_6.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all379_1 : ExtH holes379 [(3,2),(5,1),(7,1),(379,1)] 381 0 5 := ext_splitH ecert379_1_0 (ext_splitH ecert379_1_1 (ext_splitH ecert379_1_2 (ext_splitH ecert379_1_3 (ext_splitH ecert379_1_4 (ext_splitH ecert379_1_5 (ecert379_1_6))))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_2_0 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,2)] 45246915 89869104 381 481 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_2_0 : ExtH holes379 [(3,2),(5,1),(7,1),(379,2)] 381 481 5 := runH cert379_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_2_1 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,2)] 45246915 89869104 481 581 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_2_1 : ExtH holes379 [(3,2),(5,1),(7,1),(379,2)] 481 581 5 := runH cert379_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_2_2 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,2)] 45246915 89869104 581 681 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_2_2 : ExtH holes379 [(3,2),(5,1),(7,1),(379,2)] 581 681 5 := runH cert379_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_2_3 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,2)] 45246915 89869104 681 781 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_2_3 : ExtH holes379 [(3,2),(5,1),(7,1),(379,2)] 681 781 5 := runH cert379_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert379_2_4 : PLift ((goH holes379 5 [(3,2),(5,1),(7,1),(379,2)] 45246915 89869104 781 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert379_2_4 : ExtH holes379 [(3,2),(5,1),(7,1),(379,2)] 781 0 5 := runH cert379_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all379_2 : ExtH holes379 [(3,2),(5,1),(7,1),(379,2)] 381 0 5 := ext_splitH ecert379_2_0 (ext_splitH ecert379_2_1 (ext_splitH ecert379_2_2 (ext_splitH ecert379_2_3 (ecert379_2_4))))
private lemma small379 : Ext [(3,2),(5,1),(7,1)] 379 381 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert379.down (by intro e he hu; interval_cases e; exact all379_1; exact all379_2)

private def holes383 : List ℕ := [690, 1014, 1026, 1038, 1050, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1842, 2226, 2610, 2994, 3378]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert383 : PLift (holes383=firstHoles 383) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_1_0 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,1)] 120645 239616 385 485 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_1_0 : ExtH holes383 [(3,2),(5,1),(7,1),(383,1)] 385 485 5 := runH cert383_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_1_1 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,1)] 120645 239616 485 585 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_1_1 : ExtH holes383 [(3,2),(5,1),(7,1),(383,1)] 485 585 5 := runH cert383_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_1_2 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,1)] 120645 239616 585 685 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_1_2 : ExtH holes383 [(3,2),(5,1),(7,1),(383,1)] 585 685 5 := runH cert383_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_1_3 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,1)] 120645 239616 685 785 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_1_3 : ExtH holes383 [(3,2),(5,1),(7,1),(383,1)] 685 785 5 := runH cert383_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_1_4 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,1)] 120645 239616 785 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_1_4 : ExtH holes383 [(3,2),(5,1),(7,1),(383,1)] 785 0 5 := runH cert383_1_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all383_1 : ExtH holes383 [(3,2),(5,1),(7,1),(383,1)] 385 0 5 := ext_splitH ecert383_1_0 (ext_splitH ecert383_1_1 (ext_splitH ecert383_1_2 (ext_splitH ecert383_1_3 (ecert383_1_4))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_2_0 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,2)] 46207035 91773552 385 485 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_2_0 : ExtH holes383 [(3,2),(5,1),(7,1),(383,2)] 385 485 5 := runH cert383_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_2_1 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,2)] 46207035 91773552 485 585 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_2_1 : ExtH holes383 [(3,2),(5,1),(7,1),(383,2)] 485 585 5 := runH cert383_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_2_2 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,2)] 46207035 91773552 585 685 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_2_2 : ExtH holes383 [(3,2),(5,1),(7,1),(383,2)] 585 685 5 := runH cert383_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_2_3 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,2)] 46207035 91773552 685 785 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_2_3 : ExtH holes383 [(3,2),(5,1),(7,1),(383,2)] 685 785 5 := runH cert383_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert383_2_4 : PLift ((goH holes383 5 [(3,2),(5,1),(7,1),(383,2)] 46207035 91773552 785 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert383_2_4 : ExtH holes383 [(3,2),(5,1),(7,1),(383,2)] 785 0 5 := runH cert383_2_4.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all383_2 : ExtH holes383 [(3,2),(5,1),(7,1),(383,2)] 385 0 5 := ext_splitH ecert383_2_0 (ext_splitH ecert383_2_1 (ext_splitH ecert383_2_2 (ext_splitH ecert383_2_3 (ecert383_2_4))))
private lemma small383 : Ext [(3,2),(5,1),(7,1)] 383 385 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert383.down (by intro e he hu; interval_cases e; exact all383_1; exact all383_2)

private def holes389 : List ℕ := [702, 1014, 1026, 1038, 1050, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1866, 2262, 2646, 3030, 3426]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert389 : PLift (holes389=firstHoles 389) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert389_1_0 : PLift ((goH holes389 5 [(3,2),(5,1),(7,1),(389,1)] 122535 243360 391 491 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert389_1_0 : ExtH holes389 [(3,2),(5,1),(7,1),(389,1)] 391 491 5 := runH cert389_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert389_1_1 : PLift ((goH holes389 5 [(3,2),(5,1),(7,1),(389,1)] 122535 243360 491 591 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert389_1_1 : ExtH holes389 [(3,2),(5,1),(7,1),(389,1)] 491 591 5 := runH cert389_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert389_1_2 : PLift ((goH holes389 5 [(3,2),(5,1),(7,1),(389,1)] 122535 243360 591 691 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert389_1_2 : ExtH holes389 [(3,2),(5,1),(7,1),(389,1)] 591 691 5 := runH cert389_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert389_1_3 : PLift ((goH holes389 5 [(3,2),(5,1),(7,1),(389,1)] 122535 243360 691 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert389_1_3 : ExtH holes389 [(3,2),(5,1),(7,1),(389,1)] 691 0 5 := runH cert389_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all389_1 : ExtH holes389 [(3,2),(5,1),(7,1),(389,1)] 391 0 5 := ext_splitH ecert389_1_0 (ext_splitH ecert389_1_1 (ext_splitH ecert389_1_2 (ecert389_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert389_2_0 : PLift ((goH holes389 5 [(3,2),(5,1),(7,1),(389,2)] 47666115 94667664 391 491 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert389_2_0 : ExtH holes389 [(3,2),(5,1),(7,1),(389,2)] 391 491 5 := runH cert389_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert389_2_1 : PLift ((goH holes389 5 [(3,2),(5,1),(7,1),(389,2)] 47666115 94667664 491 591 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert389_2_1 : ExtH holes389 [(3,2),(5,1),(7,1),(389,2)] 491 591 5 := runH cert389_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert389_2_2 : PLift ((goH holes389 5 [(3,2),(5,1),(7,1),(389,2)] 47666115 94667664 591 691 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert389_2_2 : ExtH holes389 [(3,2),(5,1),(7,1),(389,2)] 591 691 5 := runH cert389_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert389_2_3 : PLift ((goH holes389 5 [(3,2),(5,1),(7,1),(389,2)] 47666115 94667664 691 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert389_2_3 : ExtH holes389 [(3,2),(5,1),(7,1),(389,2)] 691 0 5 := runH cert389_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all389_2 : ExtH holes389 [(3,2),(5,1),(7,1),(389,2)] 391 0 5 := ext_splitH ecert389_2_0 (ext_splitH ecert389_2_1 (ext_splitH ecert389_2_2 (ecert389_2_3)))
private lemma small389 : Ext [(3,2),(5,1),(7,1)] 389 391 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert389.down (by intro e he hu; interval_cases e; exact all389_1; exact all389_2)

private def holes397 : List ℕ := [714, 1026, 1038, 1050, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1902, 2298, 2694, 3090, 3486]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert397 : PLift (holes397=firstHoles 397) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert397_1_0 : PLift ((goH holes397 5 [(3,2),(5,1),(7,1),(397,1)] 125055 248352 399 499 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert397_1_0 : ExtH holes397 [(3,2),(5,1),(7,1),(397,1)] 399 499 5 := runH cert397_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert397_1_1 : PLift ((goH holes397 5 [(3,2),(5,1),(7,1),(397,1)] 125055 248352 499 599 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert397_1_1 : ExtH holes397 [(3,2),(5,1),(7,1),(397,1)] 499 599 5 := runH cert397_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert397_1_2 : PLift ((goH holes397 5 [(3,2),(5,1),(7,1),(397,1)] 125055 248352 599 699 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert397_1_2 : ExtH holes397 [(3,2),(5,1),(7,1),(397,1)] 599 699 5 := runH cert397_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert397_1_3 : PLift ((goH holes397 5 [(3,2),(5,1),(7,1),(397,1)] 125055 248352 699 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert397_1_3 : ExtH holes397 [(3,2),(5,1),(7,1),(397,1)] 699 0 5 := runH cert397_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all397_1 : ExtH holes397 [(3,2),(5,1),(7,1),(397,1)] 399 0 5 := ext_splitH ecert397_1_0 (ext_splitH ecert397_1_1 (ext_splitH ecert397_1_2 (ecert397_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert397_2_0 : PLift ((goH holes397 5 [(3,2),(5,1),(7,1),(397,2)] 49646835 98596368 399 499 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert397_2_0 : ExtH holes397 [(3,2),(5,1),(7,1),(397,2)] 399 499 5 := runH cert397_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert397_2_1 : PLift ((goH holes397 5 [(3,2),(5,1),(7,1),(397,2)] 49646835 98596368 499 599 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert397_2_1 : ExtH holes397 [(3,2),(5,1),(7,1),(397,2)] 499 599 5 := runH cert397_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert397_2_2 : PLift ((goH holes397 5 [(3,2),(5,1),(7,1),(397,2)] 49646835 98596368 599 699 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert397_2_2 : ExtH holes397 [(3,2),(5,1),(7,1),(397,2)] 599 699 5 := runH cert397_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert397_2_3 : PLift ((goH holes397 5 [(3,2),(5,1),(7,1),(397,2)] 49646835 98596368 699 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert397_2_3 : ExtH holes397 [(3,2),(5,1),(7,1),(397,2)] 699 0 5 := runH cert397_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all397_2 : ExtH holes397 [(3,2),(5,1),(7,1),(397,2)] 399 0 5 := ext_splitH ecert397_2_0 (ext_splitH ecert397_2_1 (ext_splitH ecert397_2_2 (ecert397_2_3)))
private lemma small397 : Ext [(3,2),(5,1),(7,1)] 397 399 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert397.down (by intro e he hu; interval_cases e; exact all397_1; exact all397_2)

private def holes401 : List ℕ := [714, 1026, 1038, 1050, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1914, 2322, 2718, 3114, 3522]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert401 : PLift (holes401=firstHoles 401) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert401_1_0 : PLift ((goH holes401 5 [(3,2),(5,1),(7,1),(401,1)] 126315 250848 403 503 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert401_1_0 : ExtH holes401 [(3,2),(5,1),(7,1),(401,1)] 403 503 5 := runH cert401_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert401_1_1 : PLift ((goH holes401 5 [(3,2),(5,1),(7,1),(401,1)] 126315 250848 503 603 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert401_1_1 : ExtH holes401 [(3,2),(5,1),(7,1),(401,1)] 503 603 5 := runH cert401_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert401_1_2 : PLift ((goH holes401 5 [(3,2),(5,1),(7,1),(401,1)] 126315 250848 603 703 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert401_1_2 : ExtH holes401 [(3,2),(5,1),(7,1),(401,1)] 603 703 5 := runH cert401_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert401_1_3 : PLift ((goH holes401 5 [(3,2),(5,1),(7,1),(401,1)] 126315 250848 703 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert401_1_3 : ExtH holes401 [(3,2),(5,1),(7,1),(401,1)] 703 0 5 := runH cert401_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all401_1 : ExtH holes401 [(3,2),(5,1),(7,1),(401,1)] 403 0 5 := ext_splitH ecert401_1_0 (ext_splitH ecert401_1_1 (ext_splitH ecert401_1_2 (ecert401_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert401_2_0 : PLift ((goH holes401 5 [(3,2),(5,1),(7,1),(401,2)] 50652315 100590672 403 503 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert401_2_0 : ExtH holes401 [(3,2),(5,1),(7,1),(401,2)] 403 503 5 := runH cert401_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert401_2_1 : PLift ((goH holes401 5 [(3,2),(5,1),(7,1),(401,2)] 50652315 100590672 503 603 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert401_2_1 : ExtH holes401 [(3,2),(5,1),(7,1),(401,2)] 503 603 5 := runH cert401_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert401_2_2 : PLift ((goH holes401 5 [(3,2),(5,1),(7,1),(401,2)] 50652315 100590672 603 703 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert401_2_2 : ExtH holes401 [(3,2),(5,1),(7,1),(401,2)] 603 703 5 := runH cert401_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert401_2_3 : PLift ((goH holes401 5 [(3,2),(5,1),(7,1),(401,2)] 50652315 100590672 703 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert401_2_3 : ExtH holes401 [(3,2),(5,1),(7,1),(401,2)] 703 0 5 := runH cert401_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all401_2 : ExtH holes401 [(3,2),(5,1),(7,1),(401,2)] 403 0 5 := ext_splitH ecert401_2_0 (ext_splitH ecert401_2_1 (ext_splitH ecert401_2_2 (ecert401_2_3)))
private lemma small401 : Ext [(3,2),(5,1),(7,1)] 401 403 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert401.down (by intro e he hu; interval_cases e; exact all401_1; exact all401_2)

private def holes409 : List ℕ := [726, 1038, 1050, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1950, 2358, 2766, 3174, 3582]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert409 : PLift (holes409=firstHoles 409) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert409_1_0 : PLift ((goH holes409 5 [(3,2),(5,1),(7,1),(409,1)] 128835 255840 411 511 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert409_1_0 : ExtH holes409 [(3,2),(5,1),(7,1),(409,1)] 411 511 5 := runH cert409_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert409_1_1 : PLift ((goH holes409 5 [(3,2),(5,1),(7,1),(409,1)] 128835 255840 511 611 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert409_1_1 : ExtH holes409 [(3,2),(5,1),(7,1),(409,1)] 511 611 5 := runH cert409_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert409_1_2 : PLift ((goH holes409 5 [(3,2),(5,1),(7,1),(409,1)] 128835 255840 611 711 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert409_1_2 : ExtH holes409 [(3,2),(5,1),(7,1),(409,1)] 611 711 5 := runH cert409_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert409_1_3 : PLift ((goH holes409 5 [(3,2),(5,1),(7,1),(409,1)] 128835 255840 711 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert409_1_3 : ExtH holes409 [(3,2),(5,1),(7,1),(409,1)] 711 0 5 := runH cert409_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all409_1 : ExtH holes409 [(3,2),(5,1),(7,1),(409,1)] 411 0 5 := ext_splitH ecert409_1_0 (ext_splitH ecert409_1_1 (ext_splitH ecert409_1_2 (ecert409_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert409_2_0 : PLift ((goH holes409 5 [(3,2),(5,1),(7,1),(409,2)] 52693515 104639184 411 511 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert409_2_0 : ExtH holes409 [(3,2),(5,1),(7,1),(409,2)] 411 511 5 := runH cert409_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert409_2_1 : PLift ((goH holes409 5 [(3,2),(5,1),(7,1),(409,2)] 52693515 104639184 511 611 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert409_2_1 : ExtH holes409 [(3,2),(5,1),(7,1),(409,2)] 511 611 5 := runH cert409_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert409_2_2 : PLift ((goH holes409 5 [(3,2),(5,1),(7,1),(409,2)] 52693515 104639184 611 711 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert409_2_2 : ExtH holes409 [(3,2),(5,1),(7,1),(409,2)] 611 711 5 := runH cert409_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert409_2_3 : PLift ((goH holes409 5 [(3,2),(5,1),(7,1),(409,2)] 52693515 104639184 711 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert409_2_3 : ExtH holes409 [(3,2),(5,1),(7,1),(409,2)] 711 0 5 := runH cert409_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all409_2 : ExtH holes409 [(3,2),(5,1),(7,1),(409,2)] 411 0 5 := ext_splitH ecert409_2_0 (ext_splitH ecert409_2_1 (ext_splitH ecert409_2_2 (ecert409_2_3)))
private lemma small409 : Ext [(3,2),(5,1),(7,1)] 409 411 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert409.down (by intro e he hu; interval_cases e; exact all409_1; exact all409_2)

private def holes419 : List ℕ := [726, 1050, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1986, 2406, 2826, 3246, 3666]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert419 : PLift (holes419=firstHoles 419) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert419_1_0 : PLift ((goH holes419 5 [(3,2),(5,1),(7,1),(419,1)] 131985 262080 421 521 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert419_1_0 : ExtH holes419 [(3,2),(5,1),(7,1),(419,1)] 421 521 5 := runH cert419_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert419_1_1 : PLift ((goH holes419 5 [(3,2),(5,1),(7,1),(419,1)] 131985 262080 521 621 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert419_1_1 : ExtH holes419 [(3,2),(5,1),(7,1),(419,1)] 521 621 5 := runH cert419_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert419_1_2 : PLift ((goH holes419 5 [(3,2),(5,1),(7,1),(419,1)] 131985 262080 621 721 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert419_1_2 : ExtH holes419 [(3,2),(5,1),(7,1),(419,1)] 621 721 5 := runH cert419_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert419_1_3 : PLift ((goH holes419 5 [(3,2),(5,1),(7,1),(419,1)] 131985 262080 721 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert419_1_3 : ExtH holes419 [(3,2),(5,1),(7,1),(419,1)] 721 0 5 := runH cert419_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all419_1 : ExtH holes419 [(3,2),(5,1),(7,1),(419,1)] 421 0 5 := ext_splitH ecert419_1_0 (ext_splitH ecert419_1_1 (ext_splitH ecert419_1_2 (ecert419_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert419_2_0 : PLift ((goH holes419 5 [(3,2),(5,1),(7,1),(419,2)] 55301715 109812144 421 521 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert419_2_0 : ExtH holes419 [(3,2),(5,1),(7,1),(419,2)] 421 521 5 := runH cert419_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert419_2_1 : PLift ((goH holes419 5 [(3,2),(5,1),(7,1),(419,2)] 55301715 109812144 521 621 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert419_2_1 : ExtH holes419 [(3,2),(5,1),(7,1),(419,2)] 521 621 5 := runH cert419_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert419_2_2 : PLift ((goH holes419 5 [(3,2),(5,1),(7,1),(419,2)] 55301715 109812144 621 721 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert419_2_2 : ExtH holes419 [(3,2),(5,1),(7,1),(419,2)] 621 721 5 := runH cert419_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert419_2_3 : PLift ((goH holes419 5 [(3,2),(5,1),(7,1),(419,2)] 55301715 109812144 721 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert419_2_3 : ExtH holes419 [(3,2),(5,1),(7,1),(419,2)] 721 0 5 := runH cert419_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all419_2 : ExtH holes419 [(3,2),(5,1),(7,1),(419,2)] 421 0 5 := ext_splitH ecert419_2_0 (ext_splitH ecert419_2_1 (ext_splitH ecert419_2_2 (ecert419_2_3)))
private lemma small419 : Ext [(3,2),(5,1),(7,1)] 419 421 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert419.down (by intro e he hu; interval_cases e; exact all419_1; exact all419_2)

private def holes421 : List ℕ := [738, 1050, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1998, 2418, 2838, 3258, 3678]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert421 : PLift (holes421=firstHoles 421) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert421_1_0 : PLift ((goH holes421 5 [(3,2),(5,1),(7,1),(421,1)] 132615 263328 423 523 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert421_1_0 : ExtH holes421 [(3,2),(5,1),(7,1),(421,1)] 423 523 5 := runH cert421_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert421_1_1 : PLift ((goH holes421 5 [(3,2),(5,1),(7,1),(421,1)] 132615 263328 523 623 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert421_1_1 : ExtH holes421 [(3,2),(5,1),(7,1),(421,1)] 523 623 5 := runH cert421_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert421_1_2 : PLift ((goH holes421 5 [(3,2),(5,1),(7,1),(421,1)] 132615 263328 623 723 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert421_1_2 : ExtH holes421 [(3,2),(5,1),(7,1),(421,1)] 623 723 5 := runH cert421_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert421_1_3 : PLift ((goH holes421 5 [(3,2),(5,1),(7,1),(421,1)] 132615 263328 723 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert421_1_3 : ExtH holes421 [(3,2),(5,1),(7,1),(421,1)] 723 0 5 := runH cert421_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all421_1 : ExtH holes421 [(3,2),(5,1),(7,1),(421,1)] 423 0 5 := ext_splitH ecert421_1_0 (ext_splitH ecert421_1_1 (ext_splitH ecert421_1_2 (ecert421_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert421_2_0 : PLift ((goH holes421 5 [(3,2),(5,1),(7,1),(421,2)] 55830915 110861712 423 523 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert421_2_0 : ExtH holes421 [(3,2),(5,1),(7,1),(421,2)] 423 523 5 := runH cert421_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert421_2_1 : PLift ((goH holes421 5 [(3,2),(5,1),(7,1),(421,2)] 55830915 110861712 523 623 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert421_2_1 : ExtH holes421 [(3,2),(5,1),(7,1),(421,2)] 523 623 5 := runH cert421_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert421_2_2 : PLift ((goH holes421 5 [(3,2),(5,1),(7,1),(421,2)] 55830915 110861712 623 723 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert421_2_2 : ExtH holes421 [(3,2),(5,1),(7,1),(421,2)] 623 723 5 := runH cert421_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert421_2_3 : PLift ((goH holes421 5 [(3,2),(5,1),(7,1),(421,2)] 55830915 110861712 723 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert421_2_3 : ExtH holes421 [(3,2),(5,1),(7,1),(421,2)] 723 0 5 := runH cert421_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all421_2 : ExtH holes421 [(3,2),(5,1),(7,1),(421,2)] 423 0 5 := ext_splitH ecert421_2_0 (ext_splitH ecert421_2_1 (ext_splitH ecert421_2_2 (ecert421_2_3)))
private lemma small421 : Ext [(3,2),(5,1),(7,1)] 421 423 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert421.down (by intro e he hu; interval_cases e; exact all421_1; exact all421_2)

private def holes431 : List ℕ := [738, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 2034, 2466, 2898, 3330, 3762]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert431 : PLift (holes431=firstHoles 431) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert431_1_0 : PLift ((goH holes431 5 [(3,2),(5,1),(7,1),(431,1)] 135765 269568 433 533 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert431_1_0 : ExtH holes431 [(3,2),(5,1),(7,1),(431,1)] 433 533 5 := runH cert431_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert431_1_1 : PLift ((goH holes431 5 [(3,2),(5,1),(7,1),(431,1)] 135765 269568 533 633 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert431_1_1 : ExtH holes431 [(3,2),(5,1),(7,1),(431,1)] 533 633 5 := runH cert431_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert431_1_2 : PLift ((goH holes431 5 [(3,2),(5,1),(7,1),(431,1)] 135765 269568 633 733 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert431_1_2 : ExtH holes431 [(3,2),(5,1),(7,1),(431,1)] 633 733 5 := runH cert431_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert431_1_3 : PLift ((goH holes431 5 [(3,2),(5,1),(7,1),(431,1)] 135765 269568 733 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert431_1_3 : ExtH holes431 [(3,2),(5,1),(7,1),(431,1)] 733 0 5 := runH cert431_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all431_1 : ExtH holes431 [(3,2),(5,1),(7,1),(431,1)] 433 0 5 := ext_splitH ecert431_1_0 (ext_splitH ecert431_1_1 (ext_splitH ecert431_1_2 (ecert431_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert431_2_0 : PLift ((goH holes431 5 [(3,2),(5,1),(7,1),(431,2)] 58514715 116184432 433 533 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert431_2_0 : ExtH holes431 [(3,2),(5,1),(7,1),(431,2)] 433 533 5 := runH cert431_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert431_2_1 : PLift ((goH holes431 5 [(3,2),(5,1),(7,1),(431,2)] 58514715 116184432 533 633 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert431_2_1 : ExtH holes431 [(3,2),(5,1),(7,1),(431,2)] 533 633 5 := runH cert431_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert431_2_2 : PLift ((goH holes431 5 [(3,2),(5,1),(7,1),(431,2)] 58514715 116184432 633 733 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert431_2_2 : ExtH holes431 [(3,2),(5,1),(7,1),(431,2)] 633 733 5 := runH cert431_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert431_2_3 : PLift ((goH holes431 5 [(3,2),(5,1),(7,1),(431,2)] 58514715 116184432 733 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert431_2_3 : ExtH holes431 [(3,2),(5,1),(7,1),(431,2)] 733 0 5 := runH cert431_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all431_2 : ExtH holes431 [(3,2),(5,1),(7,1),(431,2)] 433 0 5 := ext_splitH ecert431_2_0 (ext_splitH ecert431_2_1 (ext_splitH ecert431_2_2 (ecert431_2_3)))
private lemma small431 : Ext [(3,2),(5,1),(7,1)] 431 433 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert431.down (by intro e he hu; interval_cases e; exact all431_1; exact all431_2)

private def holes433 : List ℕ := [750, 1062, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 2046, 2478, 2910, 3342, 3774]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert433 : PLift (holes433=firstHoles 433) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert433_1_0 : PLift ((goH holes433 5 [(3,2),(5,1),(7,1),(433,1)] 136395 270816 435 535 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert433_1_0 : ExtH holes433 [(3,2),(5,1),(7,1),(433,1)] 435 535 5 := runH cert433_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert433_1_1 : PLift ((goH holes433 5 [(3,2),(5,1),(7,1),(433,1)] 136395 270816 535 635 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert433_1_1 : ExtH holes433 [(3,2),(5,1),(7,1),(433,1)] 535 635 5 := runH cert433_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert433_1_2 : PLift ((goH holes433 5 [(3,2),(5,1),(7,1),(433,1)] 136395 270816 635 735 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert433_1_2 : ExtH holes433 [(3,2),(5,1),(7,1),(433,1)] 635 735 5 := runH cert433_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert433_1_3 : PLift ((goH holes433 5 [(3,2),(5,1),(7,1),(433,1)] 136395 270816 735 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert433_1_3 : ExtH holes433 [(3,2),(5,1),(7,1),(433,1)] 735 0 5 := runH cert433_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all433_1 : ExtH holes433 [(3,2),(5,1),(7,1),(433,1)] 435 0 5 := ext_splitH ecert433_1_0 (ext_splitH ecert433_1_1 (ext_splitH ecert433_1_2 (ecert433_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert433_2_0 : PLift ((goH holes433 5 [(3,2),(5,1),(7,1),(433,2)] 59059035 117263952 435 535 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert433_2_0 : ExtH holes433 [(3,2),(5,1),(7,1),(433,2)] 435 535 5 := runH cert433_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert433_2_1 : PLift ((goH holes433 5 [(3,2),(5,1),(7,1),(433,2)] 59059035 117263952 535 635 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert433_2_1 : ExtH holes433 [(3,2),(5,1),(7,1),(433,2)] 535 635 5 := runH cert433_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert433_2_2 : PLift ((goH holes433 5 [(3,2),(5,1),(7,1),(433,2)] 59059035 117263952 635 735 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert433_2_2 : ExtH holes433 [(3,2),(5,1),(7,1),(433,2)] 635 735 5 := runH cert433_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert433_2_3 : PLift ((goH holes433 5 [(3,2),(5,1),(7,1),(433,2)] 59059035 117263952 735 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert433_2_3 : ExtH holes433 [(3,2),(5,1),(7,1),(433,2)] 735 0 5 := runH cert433_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all433_2 : ExtH holes433 [(3,2),(5,1),(7,1),(433,2)] 435 0 5 := ext_splitH ecert433_2_0 (ext_splitH ecert433_2_1 (ext_splitH ecert433_2_2 (ecert433_2_3)))
private lemma small433 : Ext [(3,2),(5,1),(7,1)] 433 435 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert433.down (by intro e he hu; interval_cases e; exact all433_1; exact all433_2)

private def holes439 : List ℕ := [750, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 2070, 2502, 2946, 3390, 3822]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert439 : PLift (holes439=firstHoles 439) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert439_1_0 : PLift ((goH holes439 5 [(3,2),(5,1),(7,1),(439,1)] 138285 274560 441 541 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert439_1_0 : ExtH holes439 [(3,2),(5,1),(7,1),(439,1)] 441 541 5 := runH cert439_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert439_1_1 : PLift ((goH holes439 5 [(3,2),(5,1),(7,1),(439,1)] 138285 274560 541 641 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert439_1_1 : ExtH holes439 [(3,2),(5,1),(7,1),(439,1)] 541 641 5 := runH cert439_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert439_1_2 : PLift ((goH holes439 5 [(3,2),(5,1),(7,1),(439,1)] 138285 274560 641 741 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert439_1_2 : ExtH holes439 [(3,2),(5,1),(7,1),(439,1)] 641 741 5 := runH cert439_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert439_1_3 : PLift ((goH holes439 5 [(3,2),(5,1),(7,1),(439,1)] 138285 274560 741 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert439_1_3 : ExtH holes439 [(3,2),(5,1),(7,1),(439,1)] 741 0 5 := runH cert439_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all439_1 : ExtH holes439 [(3,2),(5,1),(7,1),(439,1)] 441 0 5 := ext_splitH ecert439_1_0 (ext_splitH ecert439_1_1 (ext_splitH ecert439_1_2 (ecert439_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert439_2_0 : PLift ((goH holes439 5 [(3,2),(5,1),(7,1),(439,2)] 60707115 120532464 441 541 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert439_2_0 : ExtH holes439 [(3,2),(5,1),(7,1),(439,2)] 441 541 5 := runH cert439_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert439_2_1 : PLift ((goH holes439 5 [(3,2),(5,1),(7,1),(439,2)] 60707115 120532464 541 641 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert439_2_1 : ExtH holes439 [(3,2),(5,1),(7,1),(439,2)] 541 641 5 := runH cert439_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert439_2_2 : PLift ((goH holes439 5 [(3,2),(5,1),(7,1),(439,2)] 60707115 120532464 641 741 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert439_2_2 : ExtH holes439 [(3,2),(5,1),(7,1),(439,2)] 641 741 5 := runH cert439_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert439_2_3 : PLift ((goH holes439 5 [(3,2),(5,1),(7,1),(439,2)] 60707115 120532464 741 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert439_2_3 : ExtH holes439 [(3,2),(5,1),(7,1),(439,2)] 741 0 5 := runH cert439_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all439_2 : ExtH holes439 [(3,2),(5,1),(7,1),(439,2)] 441 0 5 := ext_splitH ecert439_2_0 (ext_splitH ecert439_2_1 (ext_splitH ecert439_2_2 (ecert439_2_3)))
private lemma small439 : Ext [(3,2),(5,1),(7,1)] 439 441 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert439.down (by intro e he hu; interval_cases e; exact all439_1; exact all439_2)

private def holes443 : List ℕ := [750, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 2082, 2526, 2970, 3414, 3858]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert443 : PLift (holes443=firstHoles 443) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert443_1_0 : PLift ((goH holes443 5 [(3,2),(5,1),(7,1),(443,1)] 139545 277056 445 545 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert443_1_0 : ExtH holes443 [(3,2),(5,1),(7,1),(443,1)] 445 545 5 := runH cert443_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert443_1_1 : PLift ((goH holes443 5 [(3,2),(5,1),(7,1),(443,1)] 139545 277056 545 645 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert443_1_1 : ExtH holes443 [(3,2),(5,1),(7,1),(443,1)] 545 645 5 := runH cert443_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert443_1_2 : PLift ((goH holes443 5 [(3,2),(5,1),(7,1),(443,1)] 139545 277056 645 745 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert443_1_2 : ExtH holes443 [(3,2),(5,1),(7,1),(443,1)] 645 745 5 := runH cert443_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert443_1_3 : PLift ((goH holes443 5 [(3,2),(5,1),(7,1),(443,1)] 139545 277056 745 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert443_1_3 : ExtH holes443 [(3,2),(5,1),(7,1),(443,1)] 745 0 5 := runH cert443_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all443_1 : ExtH holes443 [(3,2),(5,1),(7,1),(443,1)] 445 0 5 := ext_splitH ecert443_1_0 (ext_splitH ecert443_1_1 (ext_splitH ecert443_1_2 (ecert443_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert443_2_0 : PLift ((goH holes443 5 [(3,2),(5,1),(7,1),(443,2)] 61818435 122736432 445 545 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert443_2_0 : ExtH holes443 [(3,2),(5,1),(7,1),(443,2)] 445 545 5 := runH cert443_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert443_2_1 : PLift ((goH holes443 5 [(3,2),(5,1),(7,1),(443,2)] 61818435 122736432 545 645 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert443_2_1 : ExtH holes443 [(3,2),(5,1),(7,1),(443,2)] 545 645 5 := runH cert443_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert443_2_2 : PLift ((goH holes443 5 [(3,2),(5,1),(7,1),(443,2)] 61818435 122736432 645 745 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert443_2_2 : ExtH holes443 [(3,2),(5,1),(7,1),(443,2)] 645 745 5 := runH cert443_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert443_2_3 : PLift ((goH holes443 5 [(3,2),(5,1),(7,1),(443,2)] 61818435 122736432 745 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert443_2_3 : ExtH holes443 [(3,2),(5,1),(7,1),(443,2)] 745 0 5 := runH cert443_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all443_2 : ExtH holes443 [(3,2),(5,1),(7,1),(443,2)] 445 0 5 := ext_splitH ecert443_2_0 (ext_splitH ecert443_2_1 (ext_splitH ecert443_2_2 (ecert443_2_3)))
private lemma small443 : Ext [(3,2),(5,1),(7,1)] 443 445 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert443.down (by intro e he hu; interval_cases e; exact all443_1; exact all443_2)

private def holes449 : List ℕ := [762, 1074, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 2106, 2562, 3006, 3450, 3906]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert449 : PLift (holes449=firstHoles 449) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert449_1_0 : PLift ((goH holes449 5 [(3,2),(5,1),(7,1),(449,1)] 141435 280800 451 551 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert449_1_0 : ExtH holes449 [(3,2),(5,1),(7,1),(449,1)] 451 551 5 := runH cert449_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert449_1_1 : PLift ((goH holes449 5 [(3,2),(5,1),(7,1),(449,1)] 141435 280800 551 651 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert449_1_1 : ExtH holes449 [(3,2),(5,1),(7,1),(449,1)] 551 651 5 := runH cert449_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert449_1_2 : PLift ((goH holes449 5 [(3,2),(5,1),(7,1),(449,1)] 141435 280800 651 751 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert449_1_2 : ExtH holes449 [(3,2),(5,1),(7,1),(449,1)] 651 751 5 := runH cert449_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert449_1_3 : PLift ((goH holes449 5 [(3,2),(5,1),(7,1),(449,1)] 141435 280800 751 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert449_1_3 : ExtH holes449 [(3,2),(5,1),(7,1),(449,1)] 751 0 5 := runH cert449_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all449_1 : ExtH holes449 [(3,2),(5,1),(7,1),(449,1)] 451 0 5 := ext_splitH ecert449_1_0 (ext_splitH ecert449_1_1 (ext_splitH ecert449_1_2 (ecert449_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert449_2_0 : PLift ((goH holes449 5 [(3,2),(5,1),(7,1),(449,2)] 63504315 126079824 451 551 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert449_2_0 : ExtH holes449 [(3,2),(5,1),(7,1),(449,2)] 451 551 5 := runH cert449_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert449_2_1 : PLift ((goH holes449 5 [(3,2),(5,1),(7,1),(449,2)] 63504315 126079824 551 651 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert449_2_1 : ExtH holes449 [(3,2),(5,1),(7,1),(449,2)] 551 651 5 := runH cert449_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert449_2_2 : PLift ((goH holes449 5 [(3,2),(5,1),(7,1),(449,2)] 63504315 126079824 651 751 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert449_2_2 : ExtH holes449 [(3,2),(5,1),(7,1),(449,2)] 651 751 5 := runH cert449_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert449_2_3 : PLift ((goH holes449 5 [(3,2),(5,1),(7,1),(449,2)] 63504315 126079824 751 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert449_2_3 : ExtH holes449 [(3,2),(5,1),(7,1),(449,2)] 751 0 5 := runH cert449_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all449_2 : ExtH holes449 [(3,2),(5,1),(7,1),(449,2)] 451 0 5 := ext_splitH ecert449_2_0 (ext_splitH ecert449_2_1 (ext_splitH ecert449_2_2 (ecert449_2_3)))
private lemma small449 : Ext [(3,2),(5,1),(7,1)] 449 451 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert449.down (by intro e he hu; interval_cases e; exact all449_1; exact all449_2)

private def holes457 : List ℕ := [774, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 2142, 2598, 3054, 3510, 3966]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert457 : PLift (holes457=firstHoles 457) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert457_1_0 : PLift ((goH holes457 5 [(3,2),(5,1),(7,1),(457,1)] 143955 285792 459 559 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert457_1_0 : ExtH holes457 [(3,2),(5,1),(7,1),(457,1)] 459 559 5 := runH cert457_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert457_1_1 : PLift ((goH holes457 5 [(3,2),(5,1),(7,1),(457,1)] 143955 285792 559 659 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert457_1_1 : ExtH holes457 [(3,2),(5,1),(7,1),(457,1)] 559 659 5 := runH cert457_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert457_1_2 : PLift ((goH holes457 5 [(3,2),(5,1),(7,1),(457,1)] 143955 285792 659 759 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert457_1_2 : ExtH holes457 [(3,2),(5,1),(7,1),(457,1)] 659 759 5 := runH cert457_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert457_1_3 : PLift ((goH holes457 5 [(3,2),(5,1),(7,1),(457,1)] 143955 285792 759 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert457_1_3 : ExtH holes457 [(3,2),(5,1),(7,1),(457,1)] 759 0 5 := runH cert457_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all457_1 : ExtH holes457 [(3,2),(5,1),(7,1),(457,1)] 459 0 5 := ext_splitH ecert457_1_0 (ext_splitH ecert457_1_1 (ext_splitH ecert457_1_2 (ecert457_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert457_2_0 : PLift ((goH holes457 5 [(3,2),(5,1),(7,1),(457,2)] 65787435 130607568 459 559 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert457_2_0 : ExtH holes457 [(3,2),(5,1),(7,1),(457,2)] 459 559 5 := runH cert457_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert457_2_1 : PLift ((goH holes457 5 [(3,2),(5,1),(7,1),(457,2)] 65787435 130607568 559 659 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert457_2_1 : ExtH holes457 [(3,2),(5,1),(7,1),(457,2)] 559 659 5 := runH cert457_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert457_2_2 : PLift ((goH holes457 5 [(3,2),(5,1),(7,1),(457,2)] 65787435 130607568 659 759 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert457_2_2 : ExtH holes457 [(3,2),(5,1),(7,1),(457,2)] 659 759 5 := runH cert457_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert457_2_3 : PLift ((goH holes457 5 [(3,2),(5,1),(7,1),(457,2)] 65787435 130607568 759 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert457_2_3 : ExtH holes457 [(3,2),(5,1),(7,1),(457,2)] 759 0 5 := runH cert457_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all457_2 : ExtH holes457 [(3,2),(5,1),(7,1),(457,2)] 459 0 5 := ext_splitH ecert457_2_0 (ext_splitH ecert457_2_1 (ext_splitH ecert457_2_2 (ecert457_2_3)))
private lemma small457 : Ext [(3,2),(5,1),(7,1)] 457 459 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert457.down (by intro e he hu; interval_cases e; exact all457_1; exact all457_2)

private def holes461 : List ℕ := [774, 1086, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 2154, 2622, 3078, 3534]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert461 : PLift (holes461=firstHoles 461) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert461_1_0 : PLift ((goH holes461 5 [(3,2),(5,1),(7,1),(461,1)] 145215 288288 463 563 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert461_1_0 : ExtH holes461 [(3,2),(5,1),(7,1),(461,1)] 463 563 5 := runH cert461_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert461_1_1 : PLift ((goH holes461 5 [(3,2),(5,1),(7,1),(461,1)] 145215 288288 563 663 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert461_1_1 : ExtH holes461 [(3,2),(5,1),(7,1),(461,1)] 563 663 5 := runH cert461_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert461_1_2 : PLift ((goH holes461 5 [(3,2),(5,1),(7,1),(461,1)] 145215 288288 663 763 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert461_1_2 : ExtH holes461 [(3,2),(5,1),(7,1),(461,1)] 663 763 5 := runH cert461_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert461_1_3 : PLift ((goH holes461 5 [(3,2),(5,1),(7,1),(461,1)] 145215 288288 763 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert461_1_3 : ExtH holes461 [(3,2),(5,1),(7,1),(461,1)] 763 0 5 := runH cert461_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all461_1 : ExtH holes461 [(3,2),(5,1),(7,1),(461,1)] 463 0 5 := ext_splitH ecert461_1_0 (ext_splitH ecert461_1_1 (ext_splitH ecert461_1_2 (ecert461_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert461_2_0 : PLift ((goH holes461 5 [(3,2),(5,1),(7,1),(461,2)] 66944115 132901392 463 563 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert461_2_0 : ExtH holes461 [(3,2),(5,1),(7,1),(461,2)] 463 563 5 := runH cert461_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert461_2_1 : PLift ((goH holes461 5 [(3,2),(5,1),(7,1),(461,2)] 66944115 132901392 563 663 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert461_2_1 : ExtH holes461 [(3,2),(5,1),(7,1),(461,2)] 563 663 5 := runH cert461_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert461_2_2 : PLift ((goH holes461 5 [(3,2),(5,1),(7,1),(461,2)] 66944115 132901392 663 763 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert461_2_2 : ExtH holes461 [(3,2),(5,1),(7,1),(461,2)] 663 763 5 := runH cert461_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert461_2_3 : PLift ((goH holes461 5 [(3,2),(5,1),(7,1),(461,2)] 66944115 132901392 763 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert461_2_3 : ExtH holes461 [(3,2),(5,1),(7,1),(461,2)] 763 0 5 := runH cert461_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all461_2 : ExtH holes461 [(3,2),(5,1),(7,1),(461,2)] 463 0 5 := ext_splitH ecert461_2_0 (ext_splitH ecert461_2_1 (ext_splitH ecert461_2_2 (ecert461_2_3)))
private lemma small461 : Ext [(3,2),(5,1),(7,1)] 461 463 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert461.down (by intro e he hu; interval_cases e; exact all461_1; exact all461_2)

private def holes463 : List ℕ := [774, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 2166, 2622, 3090, 3558]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert463 : PLift (holes463=firstHoles 463) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert463_1_0 : PLift ((goH holes463 5 [(3,2),(5,1),(7,1),(463,1)] 145845 289536 465 565 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert463_1_0 : ExtH holes463 [(3,2),(5,1),(7,1),(463,1)] 465 565 5 := runH cert463_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert463_1_1 : PLift ((goH holes463 5 [(3,2),(5,1),(7,1),(463,1)] 145845 289536 565 665 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert463_1_1 : ExtH holes463 [(3,2),(5,1),(7,1),(463,1)] 565 665 5 := runH cert463_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert463_1_2 : PLift ((goH holes463 5 [(3,2),(5,1),(7,1),(463,1)] 145845 289536 665 765 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert463_1_2 : ExtH holes463 [(3,2),(5,1),(7,1),(463,1)] 665 765 5 := runH cert463_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert463_1_3 : PLift ((goH holes463 5 [(3,2),(5,1),(7,1),(463,1)] 145845 289536 765 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert463_1_3 : ExtH holes463 [(3,2),(5,1),(7,1),(463,1)] 765 0 5 := runH cert463_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all463_1 : ExtH holes463 [(3,2),(5,1),(7,1),(463,1)] 465 0 5 := ext_splitH ecert463_1_0 (ext_splitH ecert463_1_1 (ext_splitH ecert463_1_2 (ecert463_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert463_2_0 : PLift ((goH holes463 5 [(3,2),(5,1),(7,1),(463,2)] 67526235 134055792 465 565 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert463_2_0 : ExtH holes463 [(3,2),(5,1),(7,1),(463,2)] 465 565 5 := runH cert463_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert463_2_1 : PLift ((goH holes463 5 [(3,2),(5,1),(7,1),(463,2)] 67526235 134055792 565 665 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert463_2_1 : ExtH holes463 [(3,2),(5,1),(7,1),(463,2)] 565 665 5 := runH cert463_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert463_2_2 : PLift ((goH holes463 5 [(3,2),(5,1),(7,1),(463,2)] 67526235 134055792 665 765 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert463_2_2 : ExtH holes463 [(3,2),(5,1),(7,1),(463,2)] 665 765 5 := runH cert463_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert463_2_3 : PLift ((goH holes463 5 [(3,2),(5,1),(7,1),(463,2)] 67526235 134055792 765 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert463_2_3 : ExtH holes463 [(3,2),(5,1),(7,1),(463,2)] 765 0 5 := runH cert463_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all463_2 : ExtH holes463 [(3,2),(5,1),(7,1),(463,2)] 465 0 5 := ext_splitH ecert463_2_0 (ext_splitH ecert463_2_1 (ext_splitH ecert463_2_2 (ecert463_2_3)))
private lemma small463 : Ext [(3,2),(5,1),(7,1)] 463 465 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert463.down (by intro e he hu; interval_cases e; exact all463_1; exact all463_2)

private def holes467 : List ℕ := [774, 1098, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 2178, 2646, 3114, 3582]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert467 : PLift (holes467=firstHoles 467) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert467_1_0 : PLift ((goH holes467 5 [(3,2),(5,1),(7,1),(467,1)] 147105 292032 469 569 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert467_1_0 : ExtH holes467 [(3,2),(5,1),(7,1),(467,1)] 469 569 5 := runH cert467_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert467_1_1 : PLift ((goH holes467 5 [(3,2),(5,1),(7,1),(467,1)] 147105 292032 569 669 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert467_1_1 : ExtH holes467 [(3,2),(5,1),(7,1),(467,1)] 569 669 5 := runH cert467_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert467_1_2 : PLift ((goH holes467 5 [(3,2),(5,1),(7,1),(467,1)] 147105 292032 669 769 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert467_1_2 : ExtH holes467 [(3,2),(5,1),(7,1),(467,1)] 669 769 5 := runH cert467_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert467_1_3 : PLift ((goH holes467 5 [(3,2),(5,1),(7,1),(467,1)] 147105 292032 769 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert467_1_3 : ExtH holes467 [(3,2),(5,1),(7,1),(467,1)] 769 0 5 := runH cert467_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all467_1 : ExtH holes467 [(3,2),(5,1),(7,1),(467,1)] 469 0 5 := ext_splitH ecert467_1_0 (ext_splitH ecert467_1_1 (ext_splitH ecert467_1_2 (ecert467_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert467_2_0 : PLift ((goH holes467 5 [(3,2),(5,1),(7,1),(467,2)] 68698035 136379568 469 569 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert467_2_0 : ExtH holes467 [(3,2),(5,1),(7,1),(467,2)] 469 569 5 := runH cert467_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert467_2_1 : PLift ((goH holes467 5 [(3,2),(5,1),(7,1),(467,2)] 68698035 136379568 569 669 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert467_2_1 : ExtH holes467 [(3,2),(5,1),(7,1),(467,2)] 569 669 5 := runH cert467_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert467_2_2 : PLift ((goH holes467 5 [(3,2),(5,1),(7,1),(467,2)] 68698035 136379568 669 769 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert467_2_2 : ExtH holes467 [(3,2),(5,1),(7,1),(467,2)] 669 769 5 := runH cert467_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert467_2_3 : PLift ((goH holes467 5 [(3,2),(5,1),(7,1),(467,2)] 68698035 136379568 769 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert467_2_3 : ExtH holes467 [(3,2),(5,1),(7,1),(467,2)] 769 0 5 := runH cert467_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all467_2 : ExtH holes467 [(3,2),(5,1),(7,1),(467,2)] 469 0 5 := ext_splitH ecert467_2_0 (ext_splitH ecert467_2_1 (ext_splitH ecert467_2_2 (ecert467_2_3)))
private lemma small467 : Ext [(3,2),(5,1),(7,1)] 467 469 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert467.down (by intro e he hu; interval_cases e; exact all467_1; exact all467_2)

private def holes479 : List ℕ := [786, 1110, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 1410, 1422, 1434, 2226, 2706, 3186, 3666]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert479 : PLift (holes479=firstHoles 479) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert479_1_0 : PLift ((goH holes479 5 [(3,2),(5,1),(7,1),(479,1)] 150885 299520 481 581 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert479_1_0 : ExtH holes479 [(3,2),(5,1),(7,1),(479,1)] 481 581 5 := runH cert479_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert479_1_1 : PLift ((goH holes479 5 [(3,2),(5,1),(7,1),(479,1)] 150885 299520 581 681 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert479_1_1 : ExtH holes479 [(3,2),(5,1),(7,1),(479,1)] 581 681 5 := runH cert479_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert479_1_2 : PLift ((goH holes479 5 [(3,2),(5,1),(7,1),(479,1)] 150885 299520 681 781 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert479_1_2 : ExtH holes479 [(3,2),(5,1),(7,1),(479,1)] 681 781 5 := runH cert479_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert479_1_3 : PLift ((goH holes479 5 [(3,2),(5,1),(7,1),(479,1)] 150885 299520 781 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert479_1_3 : ExtH holes479 [(3,2),(5,1),(7,1),(479,1)] 781 0 5 := runH cert479_1_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all479_1 : ExtH holes479 [(3,2),(5,1),(7,1),(479,1)] 481 0 5 := ext_splitH ecert479_1_0 (ext_splitH ecert479_1_1 (ext_splitH ecert479_1_2 (ecert479_1_3)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert479_2_0 : PLift ((goH holes479 5 [(3,2),(5,1),(7,1),(479,2)] 72273915 143470704 481 581 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert479_2_0 : ExtH holes479 [(3,2),(5,1),(7,1),(479,2)] 481 581 5 := runH cert479_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert479_2_1 : PLift ((goH holes479 5 [(3,2),(5,1),(7,1),(479,2)] 72273915 143470704 581 681 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert479_2_1 : ExtH holes479 [(3,2),(5,1),(7,1),(479,2)] 581 681 5 := runH cert479_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert479_2_2 : PLift ((goH holes479 5 [(3,2),(5,1),(7,1),(479,2)] 72273915 143470704 681 781 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert479_2_2 : ExtH holes479 [(3,2),(5,1),(7,1),(479,2)] 681 781 5 := runH cert479_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert479_2_3 : PLift ((goH holes479 5 [(3,2),(5,1),(7,1),(479,2)] 72273915 143470704 781 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert479_2_3 : ExtH holes479 [(3,2),(5,1),(7,1),(479,2)] 781 0 5 := runH cert479_2_3.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all479_2 : ExtH holes479 [(3,2),(5,1),(7,1),(479,2)] 481 0 5 := ext_splitH ecert479_2_0 (ext_splitH ecert479_2_1 (ext_splitH ecert479_2_2 (ecert479_2_3)))
private lemma small479 : Ext [(3,2),(5,1),(7,1)] 479 481 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert479.down (by intro e he hu; interval_cases e; exact all479_1; exact all479_2)

private def holes487 : List ℕ := [798, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 1410, 1422, 1434, 1446, 1458, 2262, 2742, 3234, 3726]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert487 : PLift (holes487=firstHoles 487) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert487_1_0 : PLift ((goH holes487 5 [(3,2),(5,1),(7,1),(487,1)] 153405 304512 489 589 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert487_1_0 : ExtH holes487 [(3,2),(5,1),(7,1),(487,1)] 489 589 5 := runH cert487_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert487_1_1 : PLift ((goH holes487 5 [(3,2),(5,1),(7,1),(487,1)] 153405 304512 589 689 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert487_1_1 : ExtH holes487 [(3,2),(5,1),(7,1),(487,1)] 589 689 5 := runH cert487_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert487_1_2 : PLift ((goH holes487 5 [(3,2),(5,1),(7,1),(487,1)] 153405 304512 689 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert487_1_2 : ExtH holes487 [(3,2),(5,1),(7,1),(487,1)] 689 0 5 := runH cert487_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all487_1 : ExtH holes487 [(3,2),(5,1),(7,1),(487,1)] 489 0 5 := ext_splitH ecert487_1_0 (ext_splitH ecert487_1_1 (ecert487_1_2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert487_2_0 : PLift ((goH holes487 5 [(3,2),(5,1),(7,1),(487,2)] 74708235 148297968 489 589 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert487_2_0 : ExtH holes487 [(3,2),(5,1),(7,1),(487,2)] 489 589 5 := runH cert487_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert487_2_1 : PLift ((goH holes487 5 [(3,2),(5,1),(7,1),(487,2)] 74708235 148297968 589 689 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert487_2_1 : ExtH holes487 [(3,2),(5,1),(7,1),(487,2)] 589 689 5 := runH cert487_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert487_2_2 : PLift ((goH holes487 5 [(3,2),(5,1),(7,1),(487,2)] 74708235 148297968 689 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert487_2_2 : ExtH holes487 [(3,2),(5,1),(7,1),(487,2)] 689 0 5 := runH cert487_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all487_2 : ExtH holes487 [(3,2),(5,1),(7,1),(487,2)] 489 0 5 := ext_splitH ecert487_2_0 (ext_splitH ecert487_2_1 (ecert487_2_2))
private lemma small487 : Ext [(3,2),(5,1),(7,1)] 487 489 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert487.down (by intro e he hu; interval_cases e; exact all487_1; exact all487_2)

private def holes491 : List ℕ := [798, 1122, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 1410, 1422, 1434, 1446, 1458, 1470, 2274, 2766, 3258, 3750]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert491 : PLift (holes491=firstHoles 491) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert491_1_0 : PLift ((goH holes491 5 [(3,2),(5,1),(7,1),(491,1)] 154665 307008 493 593 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert491_1_0 : ExtH holes491 [(3,2),(5,1),(7,1),(491,1)] 493 593 5 := runH cert491_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert491_1_1 : PLift ((goH holes491 5 [(3,2),(5,1),(7,1),(491,1)] 154665 307008 593 693 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert491_1_1 : ExtH holes491 [(3,2),(5,1),(7,1),(491,1)] 593 693 5 := runH cert491_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert491_1_2 : PLift ((goH holes491 5 [(3,2),(5,1),(7,1),(491,1)] 154665 307008 693 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert491_1_2 : ExtH holes491 [(3,2),(5,1),(7,1),(491,1)] 693 0 5 := runH cert491_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all491_1 : ExtH holes491 [(3,2),(5,1),(7,1),(491,1)] 493 0 5 := ext_splitH ecert491_1_0 (ext_splitH ecert491_1_1 (ecert491_1_2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert491_2_0 : PLift ((goH holes491 5 [(3,2),(5,1),(7,1),(491,2)] 75940515 150741552 493 593 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert491_2_0 : ExtH holes491 [(3,2),(5,1),(7,1),(491,2)] 493 593 5 := runH cert491_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert491_2_1 : PLift ((goH holes491 5 [(3,2),(5,1),(7,1),(491,2)] 75940515 150741552 593 693 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert491_2_1 : ExtH holes491 [(3,2),(5,1),(7,1),(491,2)] 593 693 5 := runH cert491_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert491_2_2 : PLift ((goH holes491 5 [(3,2),(5,1),(7,1),(491,2)] 75940515 150741552 693 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert491_2_2 : ExtH holes491 [(3,2),(5,1),(7,1),(491,2)] 693 0 5 := runH cert491_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all491_2 : ExtH holes491 [(3,2),(5,1),(7,1),(491,2)] 493 0 5 := ext_splitH ecert491_2_0 (ext_splitH ecert491_2_1 (ecert491_2_2))
private lemma small491 : Ext [(3,2),(5,1),(7,1)] 491 493 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert491.down (by intro e he hu; interval_cases e; exact all491_1; exact all491_2)

private def holes499 : List ℕ := [810, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 1410, 1422, 1434, 1446, 1458, 1470, 1482, 1494, 2310, 2802, 3306, 3810]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert499 : PLift (holes499=firstHoles 499) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert499_1_0 : PLift ((goH holes499 5 [(3,2),(5,1),(7,1),(499,1)] 157185 312000 501 601 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert499_1_0 : ExtH holes499 [(3,2),(5,1),(7,1),(499,1)] 501 601 5 := runH cert499_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert499_1_1 : PLift ((goH holes499 5 [(3,2),(5,1),(7,1),(499,1)] 157185 312000 601 701 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert499_1_1 : ExtH holes499 [(3,2),(5,1),(7,1),(499,1)] 601 701 5 := runH cert499_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert499_1_2 : PLift ((goH holes499 5 [(3,2),(5,1),(7,1),(499,1)] 157185 312000 701 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert499_1_2 : ExtH holes499 [(3,2),(5,1),(7,1),(499,1)] 701 0 5 := runH cert499_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all499_1 : ExtH holes499 [(3,2),(5,1),(7,1),(499,1)] 501 0 5 := ext_splitH ecert499_1_0 (ext_splitH ecert499_1_1 (ecert499_1_2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert499_2_0 : PLift ((goH holes499 5 [(3,2),(5,1),(7,1),(499,2)] 78435315 155688624 501 601 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert499_2_0 : ExtH holes499 [(3,2),(5,1),(7,1),(499,2)] 501 601 5 := runH cert499_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert499_2_1 : PLift ((goH holes499 5 [(3,2),(5,1),(7,1),(499,2)] 78435315 155688624 601 701 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert499_2_1 : ExtH holes499 [(3,2),(5,1),(7,1),(499,2)] 601 701 5 := runH cert499_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert499_2_2 : PLift ((goH holes499 5 [(3,2),(5,1),(7,1),(499,2)] 78435315 155688624 701 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert499_2_2 : ExtH holes499 [(3,2),(5,1),(7,1),(499,2)] 701 0 5 := runH cert499_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all499_2 : ExtH holes499 [(3,2),(5,1),(7,1),(499,2)] 501 0 5 := ext_splitH ecert499_2_0 (ext_splitH ecert499_2_1 (ecert499_2_2))
private lemma small499 : Ext [(3,2),(5,1),(7,1)] 499 501 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert499.down (by intro e he hu; interval_cases e; exact all499_1; exact all499_2)

private def holes503 : List ℕ := [810, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 1410, 1422, 1434, 1446, 1458, 1470, 1482, 1494, 1506, 2322, 2826, 3330, 3834]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert503 : PLift (holes503=firstHoles 503) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert503_1_0 : PLift ((goH holes503 5 [(3,2),(5,1),(7,1),(503,1)] 158445 314496 505 605 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert503_1_0 : ExtH holes503 [(3,2),(5,1),(7,1),(503,1)] 505 605 5 := runH cert503_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert503_1_1 : PLift ((goH holes503 5 [(3,2),(5,1),(7,1),(503,1)] 158445 314496 605 705 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert503_1_1 : ExtH holes503 [(3,2),(5,1),(7,1),(503,1)] 605 705 5 := runH cert503_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert503_1_2 : PLift ((goH holes503 5 [(3,2),(5,1),(7,1),(503,1)] 158445 314496 705 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert503_1_2 : ExtH holes503 [(3,2),(5,1),(7,1),(503,1)] 705 0 5 := runH cert503_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all503_1 : ExtH holes503 [(3,2),(5,1),(7,1),(503,1)] 505 0 5 := ext_splitH ecert503_1_0 (ext_splitH ecert503_1_1 (ecert503_1_2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert503_2_0 : PLift ((goH holes503 5 [(3,2),(5,1),(7,1),(503,2)] 79697835 158192112 505 605 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert503_2_0 : ExtH holes503 [(3,2),(5,1),(7,1),(503,2)] 505 605 5 := runH cert503_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert503_2_1 : PLift ((goH holes503 5 [(3,2),(5,1),(7,1),(503,2)] 79697835 158192112 605 705 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert503_2_1 : ExtH holes503 [(3,2),(5,1),(7,1),(503,2)] 605 705 5 := runH cert503_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert503_2_2 : PLift ((goH holes503 5 [(3,2),(5,1),(7,1),(503,2)] 79697835 158192112 705 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert503_2_2 : ExtH holes503 [(3,2),(5,1),(7,1),(503,2)] 705 0 5 := runH cert503_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all503_2 : ExtH holes503 [(3,2),(5,1),(7,1),(503,2)] 505 0 5 := ext_splitH ecert503_2_0 (ext_splitH ecert503_2_1 (ecert503_2_2))
private lemma small503 : Ext [(3,2),(5,1),(7,1)] 503 505 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert503.down (by intro e he hu; interval_cases e; exact all503_1; exact all503_2)

private def holes509 : List ℕ := [822, 1134, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 1410, 1422, 1434, 1446, 1458, 1470, 1482, 1494, 1506, 1518, 2346, 2862, 3366, 3870]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert509 : PLift (holes509=firstHoles 509) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert509_1_0 : PLift ((goH holes509 5 [(3,2),(5,1),(7,1),(509,1)] 160335 318240 511 611 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert509_1_0 : ExtH holes509 [(3,2),(5,1),(7,1),(509,1)] 511 611 5 := runH cert509_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert509_1_1 : PLift ((goH holes509 5 [(3,2),(5,1),(7,1),(509,1)] 160335 318240 611 711 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert509_1_1 : ExtH holes509 [(3,2),(5,1),(7,1),(509,1)] 611 711 5 := runH cert509_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert509_1_2 : PLift ((goH holes509 5 [(3,2),(5,1),(7,1),(509,1)] 160335 318240 711 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert509_1_2 : ExtH holes509 [(3,2),(5,1),(7,1),(509,1)] 711 0 5 := runH cert509_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all509_1 : ExtH holes509 [(3,2),(5,1),(7,1),(509,1)] 511 0 5 := ext_splitH ecert509_1_0 (ext_splitH ecert509_1_1 (ecert509_1_2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert509_2_0 : PLift ((goH holes509 5 [(3,2),(5,1),(7,1),(509,2)] 81610515 161984784 511 611 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert509_2_0 : ExtH holes509 [(3,2),(5,1),(7,1),(509,2)] 511 611 5 := runH cert509_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert509_2_1 : PLift ((goH holes509 5 [(3,2),(5,1),(7,1),(509,2)] 81610515 161984784 611 711 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert509_2_1 : ExtH holes509 [(3,2),(5,1),(7,1),(509,2)] 611 711 5 := runH cert509_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert509_2_2 : PLift ((goH holes509 5 [(3,2),(5,1),(7,1),(509,2)] 81610515 161984784 711 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert509_2_2 : ExtH holes509 [(3,2),(5,1),(7,1),(509,2)] 711 0 5 := runH cert509_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all509_2 : ExtH holes509 [(3,2),(5,1),(7,1),(509,2)] 511 0 5 := ext_splitH ecert509_2_0 (ext_splitH ecert509_2_1 (ecert509_2_2))
private lemma small509 : Ext [(3,2),(5,1),(7,1)] 509 511 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert509.down (by intro e he hu; interval_cases e; exact all509_1; exact all509_2)

private def holes521 : List ℕ := [834, 1146, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 1410, 1422, 1434, 1446, 1458, 1470, 1482, 1494, 1506, 1518, 1530, 1542, 1554, 2394, 2922, 3438, 3954]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert521 : PLift (holes521=firstHoles 521) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert521_1_0 : PLift ((goH holes521 5 [(3,2),(5,1),(7,1),(521,1)] 164115 325728 523 623 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert521_1_0 : ExtH holes521 [(3,2),(5,1),(7,1),(521,1)] 523 623 5 := runH cert521_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert521_1_1 : PLift ((goH holes521 5 [(3,2),(5,1),(7,1),(521,1)] 164115 325728 623 723 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert521_1_1 : ExtH holes521 [(3,2),(5,1),(7,1),(521,1)] 623 723 5 := runH cert521_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert521_1_2 : PLift ((goH holes521 5 [(3,2),(5,1),(7,1),(521,1)] 164115 325728 723 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert521_1_2 : ExtH holes521 [(3,2),(5,1),(7,1),(521,1)] 723 0 5 := runH cert521_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all521_1 : ExtH holes521 [(3,2),(5,1),(7,1),(521,1)] 523 0 5 := ext_splitH ecert521_1_0 (ext_splitH ecert521_1_1 (ecert521_1_2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert521_2_0 : PLift ((goH holes521 5 [(3,2),(5,1),(7,1),(521,2)] 85503915 169704912 523 623 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert521_2_0 : ExtH holes521 [(3,2),(5,1),(7,1),(521,2)] 523 623 5 := runH cert521_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert521_2_1 : PLift ((goH holes521 5 [(3,2),(5,1),(7,1),(521,2)] 85503915 169704912 623 723 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert521_2_1 : ExtH holes521 [(3,2),(5,1),(7,1),(521,2)] 623 723 5 := runH cert521_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert521_2_2 : PLift ((goH holes521 5 [(3,2),(5,1),(7,1),(521,2)] 85503915 169704912 723 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert521_2_2 : ExtH holes521 [(3,2),(5,1),(7,1),(521,2)] 723 0 5 := runH cert521_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all521_2 : ExtH holes521 [(3,2),(5,1),(7,1),(521,2)] 523 0 5 := ext_splitH ecert521_2_0 (ext_splitH ecert521_2_1 (ecert521_2_2))
private lemma small521 : Ext [(3,2),(5,1),(7,1)] 521 523 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert521.down (by intro e he hu; interval_cases e; exact all521_1; exact all521_2)

private def holes523 : List ℕ := [834, 1158, 1170, 1182, 1194, 1206, 1218, 1230, 1242, 1254, 1266, 1278, 1290, 1302, 1314, 1326, 1338, 1350, 1362, 1374, 1386, 1398, 1410, 1422, 1434, 1446, 1458, 1470, 1482, 1494, 1506, 1518, 1530, 1542, 1554, 1566, 2406, 2922, 3450, 3978]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def holeCert523 : PLift (holes523=firstHoles 523) := ⟨by decide +kernel⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert523_1_0 : PLift ((goH holes523 5 [(3,2),(5,1),(7,1),(523,1)] 164745 326976 525 625 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert523_1_0 : ExtH holes523 [(3,2),(5,1),(7,1),(523,1)] 525 625 5 := runH cert523_1_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert523_1_1 : PLift ((goH holes523 5 [(3,2),(5,1),(7,1),(523,1)] 164745 326976 625 725 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert523_1_1 : ExtH holes523 [(3,2),(5,1),(7,1),(523,1)] 625 725 5 := runH cert523_1_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert523_1_2 : PLift ((goH holes523 5 [(3,2),(5,1),(7,1),(523,1)] 164745 326976 725 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert523_1_2 : ExtH holes523 [(3,2),(5,1),(7,1),(523,1)] 725 0 5 := runH cert523_1_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all523_1 : ExtH holes523 [(3,2),(5,1),(7,1),(523,1)] 525 0 5 := ext_splitH ecert523_1_0 (ext_splitH ecert523_1_1 (ecert523_1_2))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert523_2_0 : PLift ((goH holes523 5 [(3,2),(5,1),(7,1),(523,2)] 86161635 171009072 525 625 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert523_2_0 : ExtH holes523 [(3,2),(5,1),(7,1),(523,2)] 525 625 5 := runH cert523_2_0.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert523_2_1 : PLift ((goH holes523 5 [(3,2),(5,1),(7,1),(523,2)] 86161635 171009072 625 725 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert523_2_1 : ExtH holes523 [(3,2),(5,1),(7,1),(523,2)] 625 725 5 := runH cert523_2_1.down (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private def cert523_2_2 : PLift ((goH holes523 5 [(3,2),(5,1),(7,1),(523,2)] 86161635 171009072 725 0 []).isSome=true) := ⟨by decide +kernel⟩
private lemma ecert523_2_2 : ExtH holes523 [(3,2),(5,1),(7,1),(523,2)] 725 0 5 := runH cert523_2_2.down (by decide) (by decide) (by decide) (by decide) (by decide)
private lemma all523_2 : ExtH holes523 [(3,2),(5,1),(7,1),(523,2)] 525 0 5 := ext_splitH ecert523_2_0 (ext_splitH ecert523_2_1 (ecert523_2_2))
private lemma small523 : Ext [(3,2),(5,1),(7,1)] 523 525 6 :=
  smallPeel (by decide) (by decide) (by decide) holeCert523.down (by intro e he hu; interval_cases e; exact all523_1; exact all523_2)

private lemma allSmall : Ext [(3,2),(5,1),(7,1)] 313 541 6 := by
  intro ys hU hF hlen hpr hpw hsz hW hDef E hE hSmall hMod
  rcases ys with _|⟨⟨p,a⟩,ys⟩
  · simp at hlen
  have hf := hF
  simp only [List.foldr_cons,F] at hf
  have hp : p.Prime := hf.2.2.1
  have hplo : 313 ≤ p := hf.1
  have hphi : p < 541 := by rcases hU with h|h; omega; exact h (p,a) (by simp)
  have hmem := mem_firstPrimes hp hplo hphi
  have hFp : ((p,a)::ys).foldr F (fun _=>True) p := by simp only [List.foldr_cons,F]; exact ⟨le_rfl,hf.2⟩
  have hUp : ∀ x∈((p,a)::ys).head?, x.1 < p+2 := by simp
  simp only [firstPrimes,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small313 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small317 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small331 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small337 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small347 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small349 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small353 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small359 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small367 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small373 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small379 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small383 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small389 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small397 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small401 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small409 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small419 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small421 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small431 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small433 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small439 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small443 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small449 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small457 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small461 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small463 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small467 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small479 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small487 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small491 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small499 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small503 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small509 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small521 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod
  · exact small523 _ (Or.inr hUp) hFp hlen hpr hpw hsz hW hDef E hE hSmall hMod

end E470Prime313

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1]
  intro xs ys hU ⟨hxs0,hys,hlen⟩ ⟨hpr,hpw⟩ hlt hW hD
  rcases List.forall₂_cons_left_iff.mp hxs0 with ⟨⟨p0,e0⟩,xs1,hs0,hxs1,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p1,e1⟩,xs2,hs1,hxs2,rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p2,e2⟩,xs3,hs2,hxs3,rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
  rcases hs0 with ⟨_,rfl,_,he0⟩
  obtain rfl : e0=2 := (he0 rfl).symm
  rcases hs1 with ⟨_,rfl,_,he1⟩
  obtain rfl : e1=1 := (he1 rfl).symm
  rcases hs2 with ⟨_,rfl,_,he2⟩
  obtain rfl : e2=1 := (he2 rfl).symm
  exact E470Prime313.complete E470Prime313.allSmall ys hU hys hlen hpr hpw hlt hW hD
