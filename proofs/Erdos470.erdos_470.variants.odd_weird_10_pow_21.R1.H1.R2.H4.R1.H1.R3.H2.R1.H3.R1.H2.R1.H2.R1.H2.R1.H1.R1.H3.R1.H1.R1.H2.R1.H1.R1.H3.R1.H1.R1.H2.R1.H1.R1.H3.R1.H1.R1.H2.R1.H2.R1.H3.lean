import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @huurou

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326471 (@huurou; common coverage and arithmetic scan).
-- uses note #2783059 (Cameron-Lyons, subset-sum coverage approach)
-- uses note #2783075 (Cameron-Lyons, candidate excesses)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326395 (@huurou; central interval and excess 2 or 22).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326393 (@huurou; fixed-coordinate structure).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d2f32d86790c50fcba1cd45b574f9b2f4a2ca15/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H2.R1.H3.lean (Ethan, adapted central interval and prime-power search)
-- Further adapted from https://github.com/lefttosolve2/open-math-agents/pull/325380 (@huurou).
-- Further adapted from https://github.com/lefttosolve2/open-math-agents/pull/325503 (@huurou).
-- This section reuses the divisor interval and prime-power lemmas from the cited merged proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L18-L35 (via LTS Wiki)
namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L143-L180 (via LTS Wiki)
def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

def tailSix (xs : Coordinates) (c : ℕ) : Prop :=
  xs.foldr (fun x rest cutoff =>
    cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) c

theorem tail_lower {xs : Coordinates} {c : ℕ} (ht : tailSix xs c) :
    c ^ xs.length ≤ number xs := by
  induction xs generalizing c with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨hx, _, hp, _, he, hs⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul (hx.trans (Nat.le_self_pow (by omega) _))
      ((Nat.pow_le_pow_left (show c ≤ x.1+2 by omega) _).trans (ih hs))


theorem tail_avoids {xs : Coordinates} {c p : ℕ} (hp : p.Prime) (hlt : p < c)
    (ht : tailSix xs c) : p.Coprime (number xs) := by
  induction xs generalizing c with
  | nil => exact Nat.coprime_one_right _
  | cons x xs ih =>
    obtain ⟨hx, _, hq, _, _, hs⟩ := ht
    rw [number_cons, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_primes hp hq |>.mpr (hlt.trans_le hx).ne).pow_right _,
      ih (by omega) hs⟩


def fixedM (f a b c d : ℕ) : ℕ := 9 * 5^f * 37^a * 47^d * 53^b * 67^c

def fixedS (f a b c d : ℕ) : ℕ :=
  13 * powerSum 5 f * powerSum 37 a * powerSum 47 d * powerSum 53 b * powerSum 67 c

theorem fixedM_mono {f a b c d f' a' b' c' d' : ℕ}
    (hf : f' ≤ f) (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d) :
    fixedM f' a' b' c' d' ≤ fixedM f a b c d := by
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hf))
    (Nat.pow_le_pow_right (by decide) ha)) (Nat.pow_le_pow_right (by decide) hd))
    (Nat.pow_le_pow_right (by decide) hb)) (Nat.pow_le_pow_right (by decide) hc)

theorem coprime_fixed {f a b c d t : ℕ}
    (h3 : Nat.Coprime 3 t) (h5 : Nat.Coprime 5 t)
    (h37 : Nat.Coprime 37 t) (h47 : Nat.Coprime 47 t)
    (h53 : Nat.Coprime 53 t) (h67 : Nat.Coprime 67 t) :
    Nat.Coprime (fixedM f a b c d) t := by
  unfold fixedM
  rw [show (9 : ℕ) = 3^2 by decide]
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨⟨h3.pow_left 2, h5.pow_left f⟩, h37.pow_left a⟩,
    h47.pow_left d⟩, h53.pow_left b⟩, h67.pow_left c⟩


private theorem impossible_excess_37 {n s t : ℕ} (hs : s = t + n)
    (hn : 37 ∣ n) (hs37 : 37 ∣ s)
    (hgap : t-n=2 ∨ t-n=7 ∨ t-n=11 ∨ t-n=22 ∨ t-n=36) : False := by
  rcases hgap with h | h | h | h | h <;> omega

private theorem impossible_excess_3_4 {n s t : ℕ} (hs : s = t + n)
    (hn3 : 3 ∣ n) (hs3 : 3 ∣ s) (hs4 : 4 ∣ s) (hnodd : n % 2 = 1)
    (hgap : t-n=2 ∨ t-n=7 ∨ t-n=11 ∨ t-n=22 ∨ t-n=36) : False := by
  rcases hgap with h | h | h | h | h <;> omega

private theorem exponent_cases {d : ℕ} (h1 : 1 ≤ d) (h4 : d < 4) :
    d = 1 ∨ d = 2 ∨ d = 3 := by omega


private theorem sigma_factor_47 (f a b c d : ℕ) (xs : Coordinates) :
    powerSum 47 d ∣ fixedS f a b c d * divisorSum xs := by
  unfold fixedS
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_refl _) _) _) _) _

private theorem exponent_bound {xs : Coordinates} {f a b c d : ℕ} (hf : 2 ≤ f)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (ht : tailSix xs 99) (hl : xs.length = 4)
    (hsize : fixedM f a b c d * number xs < 10^21) : d < 4 := by
  have hlowtail := tail_lower ht
  rw [hl] at hlowtail
  apply Nat.lt_of_not_ge
  intro h
  have hlo := Nat.mul_le_mul (fixedM_mono hf ha hb hc h) hlowtail
  exact hsize.not_ge ((by decide : 10^21 ≤ fixedM 2 1 1 1 4 * 99^4).trans hlo)

private theorem odd_number_fixed {xs : Coordinates} {f a b c d : ℕ}
    (ht : tailSix xs 99) : (fixedM f a b c d * number xs) % 2 = 1 := by
  apply Nat.odd_iff.mp
  apply Nat.coprime_two_right.mp
  exact Nat.coprime_mul_iff_left.mpr ⟨coprime_fixed (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide),
    (tail_avoids (by decide : Nat.Prime 2) (by decide : 2 < 99) ht).symm⟩


private theorem contradict_gaps {n s t d : ℕ} (hsum : s = t + n)
    (hdn : 8325 ∣ n) (hnodd : n % 2 = 1) (hd : 1 ≤ d) (hdmax : d < 4)
    (hfactor : powerSum 47 d ∣ s)
    (hgap : t-n=2 ∨ t-n=7 ∨ t-n=11 ∨ t-n=22 ∨ t-n=36) : False := by
  have h3n : 3 ∣ n := (by decide : 3 ∣ 8325).trans hdn
  have h37n : 37 ∣ n := (by decide : 37 ∣ 8325).trans hdn
  have h48s (he : d=1 ∨ d=3) : 48 ∣ s := by
    apply dvd_trans _ hfactor
    rcases he with he | he
    · rw [he]
      decide
    · rw [he]
      decide
  have odd_exponent (he : d=1 ∨ d=3) : False :=
    impossible_excess_3_4 hsum h3n ((by decide : 3 ∣ 48).trans (h48s he))
      ((by decide : 4 ∣ 48).trans (h48s he)) hnodd hgap
  rcases exponent_cases hd hdmax with he | he | he
  · exact odd_exponent (Or.inl he)
  · have h37s : 37 ∣ s := by
      apply dvd_trans _ hfactor
      rw [he]
      decide
    exact impossible_excess_37 hsum h37n h37s hgap
  · exact odd_exponent (Or.inr he)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L326-L348 (via LTS Wiki)
def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L783-L794 (via LTS Wiki)
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L1484-L1572 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L1582-L1584 (via LTS Wiki)
theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2328-L2516 (via LTS Wiki)
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2524-L2525 (via LTS Wiki)
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2531-L2561 (via LTS Wiki)
private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2569-L2652 (via LTS Wiki)
def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2695-L2800 (via LTS Wiki)
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2808-L2812 (via LTS Wiki)
theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def seedSix : List ℕ := [1,3,5,9,15,25,37,45,75,111,185,225,333,555,925,1665,2775]

theorem seed_valid : seedSix.Nodup ∧ seedSix.toFinset ⊆ Nat.properDivisors 8325 :=
  divisorListOk_sound (by decide)

theorem sigma8325 : (∑ d ∈ Nat.divisors 8325, d) = 15314 := by
  have h := divisorSum_eq (xs := [(3,2), (5,2), (37,1)]) (by
    simp [PrimeCoordinates]
    decide)
  exact h.symm.trans (by decide)

def CentralSix (n : ℕ) : Prop :=
  Covered n.properDivisors 37 ((∑ d ∈ n.properDivisors, d) - 37)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem core_cover : CentralSix 8325 := by
  have h := sigma8325
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  unfold CentralSix
  rw [show (∑ d ∈ Nat.properDivisors 8325, d) - 37 = 6952 by omega]
  exact cover_mono seed_valid.2 (cover_of_bitIntervalOk seed_valid.1 (by decide +kernel))

theorem enough_sum {n : ℕ} (hn : 0 < n) (hd : 8325 ∣ n) :
    3 * n ≤ 4 * ∑ d ∈ n.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hn.ne' hd
  rw [Nat.abundancyIndex, Nat.abundancyIndex, sigma8325, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      div_le_div_iff₀ (by norm_num) (by positivity)] at h
  norm_cast at h
  omega

theorem small_gap_six {n : ℕ} (hn : 0 < n) (hd : 8325 ∣ n) (hc : CentralSix n) :
    GapUpTo n 2 := by
  have h := enough_sum hn hd
  have hn' := Nat.le_of_dvd hn hd
  exact gapUpTo_of_central_and_low (by decide) (by omega) hc
    ((lowDensityOk_sound (C := 37) (G := 2) seed_valid.1 (by decide +kernel)).mono
      (seed_valid.2.trans (properDivisorSubsetOfDvd hn hd)))

theorem seed_multiple (b a : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a) :
    8325 ∣ 9 * 5 ^ b * 37 ^ a := by
  exact Nat.mul_dvd_mul (mul_dvd_mul_left 9 (pow_dvd_pow 5 hb))
    (by simpa only [pow_one] using pow_dvd_pow 37 ha)

theorem seed_fives (b : ℕ) (hb : 2 ≤ b) : 8325 ∣ 333 * 5 ^ b :=
  mul_dvd_mul_left 333 (pow_dvd_pow 5 hb)

theorem cover_fives (b : ℕ) (hb : 2 ≤ b) : CentralSix (333 * 5 ^ b) := by
  induction b, hb using Nat.le_induction with
  | base => exact core_cover
  | succ b hb ih =>
    have hgap := small_gap_six (by positivity) (seed_fives b hb) ih
    have hsum : (∑ d ∈ Nat.divisors 333, d) = 494 := by
      have h := divisorSum_eq (xs := [(3,2),(37,1)]) (by
        simp [PrimeCoordinates]
        decide)
      exact h.symm.trans (by decide)
    rw [pow_succ, ← Nat.mul_assoc]
    exact cover_raise_existing_prime (u := 333) (q := 5) (a := b) (by decide) (by decide)
      (by decide) (by omega) hgap ih (by rw [hsum]; decide)

private theorem five_base_sum_ge (b : ℕ) (hb : 2 ≤ b) :
    225 ≤ ∑ d ∈ Nat.divisors (9 * 5 ^ b), d := by
  have hbase : (225 : ℕ) ≤ 9 * 5 ^ b :=
    Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) hb)
  have hmem : 9 * 5 ^ b ∈ Nat.divisors (9 * 5 ^ b) :=
    Nat.mem_divisors_self (9 * 5 ^ b) (by positivity)
  exact hbase.trans (Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hmem)

private theorem five_base_not_dvd (b : ℕ) : ¬ 37 ∣ 9 * 5 ^ b :=
  (by decide : Nat.Prime 37).coprime_iff_not_dvd.mp
    (Nat.coprime_mul_iff_right.mpr ⟨by decide, (by decide : Nat.Coprime 37 5).pow_right b⟩)

private theorem thirtyseven_raise {b a : ℕ} (hb : 2 ≤ b) (ha : 1 ≤ a)
    (hc : CentralSix (9 * 5 ^ b * 37 ^ a)) : CentralSix (9 * 5 ^ b * 37 ^ (a + 1)) := by
  have hseed := seed_multiple b a hb ha
  have hgap := small_gap_six (by positivity) hseed hc
  have hbound : 37 * 2 + 2 * 37 ≤ (∑ d ∈ Nat.divisors (9 * 5 ^ b), d) + 1 :=
    (by decide : 37 * 2 + 2 * 37 ≤ 225 + 1).trans (Nat.add_le_add_right (five_base_sum_ge b hb) 1)
  rw [pow_succ, ← Nat.mul_assoc]
  exact cover_raise_existing_prime (u := 9 * 5 ^ b) (q := 37) (a := a) (by positivity)
    (by decide) (five_base_not_dvd b) ha hgap hc hbound

theorem cover_thirtysevens (b a : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a) :
    CentralSix (9 * 5 ^ b * 37 ^ a) := by
  induction a, ha using Nat.le_induction with
  | base =>
    rw [pow_one, show 9 * 5 ^ b * 37 = 333 * 5 ^ b by ring]
    exact cover_fives b hb
  | succ a ha ih => exact thirtyseven_raise hb ha ih
theorem fresh_cover_six {n q : ℕ} (a : ℕ) (hn : 0 < n) (hd : 8325 ∣ n)
    (hc : CentralSix n) (hq : q.Prime) (hf : ¬ q ∣ n) (hb : 4*q ≤ n) :
    CentralSix (n * q^a) := by
  have gap := (small_gap_six hn hd hc).prefixGapBound_sort
  have h := enough_sum hn hd
  have hn' := Nat.le_of_dvd hn hd
  have hmul := Nat.le_mul_of_pos_left (∑ d ∈ n.properDivisors, d) hq.pos
  have hlift := cover_raise_coprime_prime_power_add (a := 0) (C := 37)
    hn hq hf (by decide) (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) gap
  simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
  exact hlift hc (by omega) (by omega) a

theorem tail_size (p u r : ℕ) (hr : r ≤ 6) (hu : 8325 * 41 ^ (6-r) ≤ u)
    (hb : u * p^(r+1) < 10^21) : 4*p ≤ u := by
  by_contra! h
  let v := 8325 * 41 ^ (6-r)
  have hv : v ≤ u := hu
  have hlow : 10^21 ≤ v * (v/4)^(r+1) := by
    unfold v
    interval_cases r <;> decide
  exact hb.not_ge (hlow.trans (Nat.mul_le_mul hv (Nat.pow_le_pow_left (by omega) _)))

theorem tail_cover_six {xs : Coordinates} {n c : ℕ} (hc : 41 ≤ c) (ht : tailSix xs c)
    (hr : xs.length ≤ 7) (hl : 8325 * 41 ^ (7-xs.length) ≤ n)
    (hd : 8325 ∣ n) (hcov : CentralSix n) (hcop : n.Coprime (number xs))
    (hv : PrimeCoordinates xs) (hb : n * number xs < 10^21) :
    CentralSix (n * number xs) := by
  induction xs generalizing n c with
  | nil => simpa [number] using hcov
  | cons x xs ih =>
    obtain ⟨hx, _, hp, _, he, hs⟩ := ht
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hv.2
    have hp' : ∀ y ∈ xs, y.1.Prime := fun y hy => hv.1 y (List.mem_cons_of_mem _ hy)
    have hcop' : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ hp (hp' y hy) (hfirst y hy).ne
    rw [number_cons] at hcop hb ⊢
    rw [← Nat.mul_assoc] at hb ⊢
    rw [Nat.coprime_mul_iff_right] at hcop
    have hf : ¬x.1 ∣ n := hp.coprime_iff_not_dvd.mp
      (hcop.1.symm.of_dvd_left (dvd_pow_self _ (by omega)))
    simp only [List.length_cons] at hr hl
    rw [show 7 - (xs.length + 1) = 6 - xs.length by omega] at hl
    have hx' : x.1 ≤ x.1^x.2 := Nat.le_self_pow (by omega) _
    have hb' : 4 * x.1 ≤ n := by
      apply tail_size _ _ xs.length (by omega) hl
      rw [pow_succ', ← Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left n hx')
        ((Nat.pow_le_pow_left (Nat.le_add_right x.1 2) _).trans (tail_lower hs))) hb
    have hl' : 8325 * 41 ^ (7-xs.length) ≤ n * x.1 ^ x.2 := by
      rw [show 7-xs.length = 6-xs.length+1 by omega, pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul hl ((hc.trans hx).trans hx')
    exact ih (by omega) hs (by omega) hl' (dvd_mul_of_dvd_left hd _)
      (fresh_cover_six _ (by omega) hd hcov hp hf hb')
      (Nat.coprime_mul_iff_left.mpr ⟨hcop.2, hcop'⟩) ⟨hp', hrest⟩ hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems
open Finset

theorem only_tiny_gaps {n : ℕ} (hw : n.Weird) (hd : 8325 ∣ n) (hc : CentralSix n) :
    let x := (∑ d ∈ n.properDivisors, d) - n
    x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22 ∨ x = 36 := by
  intro x
  have hn := hw.1.pos
  have hn' := Nat.le_of_dvd hn hd
  have ha : n < ∑ i ∈ n.properDivisors, i := hw.1
  by_contra hg
  apply hw.2
  have hs : HasSubsetSum n.properDivisors x := by
    by_cases hx : x < 37
    · have h : ∀ i : Fin 37, (i.val = 2 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 22 ∨ i.val = 36) ∨
          (subsetBits seedSix).testBit i.val = true := by decide +kernel
      obtain ⟨t, ht, ht'⟩ := testBit_subsetBits seed_valid.1
        ((h ⟨x,hx⟩).resolve_left hg)
      exact ⟨t, ht.trans (seed_valid.2.trans (properDivisorSubsetOfDvd hn hd)), ht'⟩
    exact hc x (by omega) (by unfold x; omega)
  obtain ⟨t, ht, hsum⟩ := hs
  refine ⟨hn, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hf := sum_sdiff (f := fun d : ℕ => d) ht
  unfold x at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems
open Finset

theorem tail_mono {xs : Coordinates} {c d : ℕ} (ht : tailSix xs d) (h : c ≤ d) :
    tailSix xs c := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨hx, hp, hq, ho, he, hs⟩ := ht
    exact ⟨h.trans hx, hp, hq, ho, he, hs⟩

private theorem tail_cons_fixed {p e c : ℕ} {xs : Coordinates}
    (hle : c ≤ p) (h2 : 2 < p) (hp : p.Prime) (ho : Odd p)
    (he : 0 < e) (ht : tailSix xs (p+2)) : tailSix ((p,e)::xs) c := by
  exact ⟨hle,h2,hp,ho,he,ht⟩

private theorem tail_47_53_67 {xs : Coordinates} {b c d : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (ht : tailSix xs 99) :
    tailSix ((47,d)::(53,b)::(67,c)::xs) 41 := by
  have ht69 : tailSix xs 69 := tail_mono ht (by decide : 69 ≤ 99)
  have ht67 : tailSix ((67,c)::xs) 55 :=
    tail_cons_fixed (p := 67) (e := c) (c := 55) (by decide) (by decide) (by decide) ⟨33,rfl⟩ hc ht69
  have ht53 : tailSix ((53,b)::(67,c)::xs) 49 :=
    tail_cons_fixed (p := 53) (e := b) (c := 49) (by decide) (by decide) (by decide) ⟨26,rfl⟩ hb ht67
  exact tail_cons_fixed (p := 47) (e := d) (c := 41) (by decide) (by decide) (by decide) ⟨23,rfl⟩ hd ht53

private theorem number_fixed (f a b c d : ℕ) (xs : Coordinates) :
    number ((3,2) :: (5,f) :: (37,a) :: (47,d) :: (53,b) :: (67,c) :: xs) =
      fixedM f a b c d * number xs := by
  simp only [number_cons, fixedM, ← Nat.mul_assoc, show (3 : ℕ)^2 = 9 by decide]

private theorem divisorSum_fixed (f a b c d : ℕ) (xs : Coordinates) :
    divisorSum ((3,2) :: (5,f) :: (37,a) :: (47,d) :: (53,b) :: (67,c) :: xs) =
      fixedS f a b c d * divisorSum xs := by
  change 13 * (powerSum 5 f * (powerSum 37 a * (powerSum 47 d *
    (powerSum 53 b * (powerSum 67 c * divisorSum xs))))) = fixedS f a b c d * divisorSum xs
  simp only [fixedS, ← Nat.mul_assoc]

private theorem coordinates_remainder {f a b c d : ℕ} {xs : Coordinates}
    (hv : PrimeCoordinates ((3,2) :: (5,f) :: (37,a) :: (47,d) :: (53,b) :: (67,c) :: xs)) :
    PrimeCoordinates ((47,d) :: (53,b) :: (67,c) :: xs) :=
  ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))),
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hv.2).2).2).2⟩

private theorem number_remaining (f a b c d : ℕ) (xs : Coordinates) :
    9*5^f*37^a * number ((47,d)::(53,b)::(67,c)::xs) = fixedM f a b c d * number xs := by
  simp only [number_cons, fixedM, Nat.mul_assoc]

private theorem base_coprime_tail {ys : Coordinates} {f a : ℕ} (ht : tailSix ys 41) :
    (9*5^f*37^a).Coprime (number ys) := by
  rw [show (9 : ℕ) = 3^2 by decide]
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨(tail_avoids (by decide : Nat.Prime 3) (by decide : 3 < 41) ht).pow_left 2,
    (tail_avoids (by decide : Nat.Prime 5) (by decide : 5 < 41) ht).pow_left f⟩,
    (tail_avoids (by decide : Nat.Prime 37) (by decide : 37 < 41) ht).pow_left a⟩

private theorem extend_base {ys : Coordinates} {f a : ℕ}
    (hf : 2 ≤ f) (ha : 1 ≤ a) (ht : tailSix ys 41)
    (hl : ys.length = 7) (hv : PrimeCoordinates ys)
    (hb : (9*5^f*37^a) * number ys < 10^21) :
    CentralSix ((9*5^f*37^a) * number ys) ∧ 8325 ∣ (9*5^f*37^a) * number ys := by
  have hseed : 8325 ∣ 9*5^f*37^a := seed_multiple f a hf ha
  have hbase : CentralSix (9*5^f*37^a) := cover_thirtysevens f a hf ha
  have hcop : (9*5^f*37^a).Coprime (number ys) := base_coprime_tail ht
  have hlow : 8325 * 41 ^ (7-ys.length) ≤ 9*5^f*37^a := by
    rw [hl]
    simp only [Nat.sub_self, pow_zero, mul_one]
    exact Nat.le_of_dvd (by positivity : 0 < 9*5^f*37^a) hseed
  have hlen : ys.length ≤ 7 := hl.le
  have hcov : CentralSix ((9*5^f*37^a) * number ys) :=
    tail_cover_six (xs := ys) (n := 9*5^f*37^a) (c := 41) (by decide)
      ht hlen hlow hseed hbase hcop hv hb
  exact ⟨hcov, dvd_mul_of_dvd_left hseed _⟩

private theorem covered_fixed {xs : Coordinates} {f a b c d : ℕ} (hf : 2 ≤ f)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (ht : tailSix xs 99) (hl : xs.length = 4)
    (hv : PrimeCoordinates ((3,2) :: (5,f) :: (37,a) :: (47,d) :: (53,b) :: (67,c) :: xs))
    (hsize : fixedM f a b c d * number xs < 10^21) :
    CentralSix (fixedM f a b c d * number xs) ∧ 8325 ∣ fixedM f a b c d * number xs := by
  let ys := (47,d)::(53,b)::(67,c)::xs
  have hty : tailSix ys 41 := tail_47_53_67 hb hc hd ht
  have hvy : PrimeCoordinates ys := coordinates_remainder hv
  have hly : ys.length = 7 := by simp only [ys, List.length_cons, hl]
  have hnum : (9*5^f*37^a) * number ys = fixedM f a b c d * number xs :=
    number_remaining f a b c d xs
  have hsize' : (9*5^f*37^a) * number ys < 10^21 := hnum.symm ▸ hsize
  have hresult := extend_base (f := f) (a := a) hf ha hty hly hvy hsize'
  exact hnum ▸ hresult
private theorem sigma_sum_fixed {xs : Coordinates} {f a b c d : ℕ}
    (hv : PrimeCoordinates ((3,2) :: (5,f) :: (37,a) :: (47,d) :: (53,b) :: (67,c) :: xs)) :
    let n := fixedM f a b c d * number xs
    fixedS f a b c d * divisorSum xs = (∑ i ∈ n.properDivisors, i) + n := by
  intro n
  let l := (3,2) :: (5,f) :: (37,a) :: (47,d) :: (53,b) :: (67,c) :: xs
  calc
    fixedS f a b c d * divisorSum xs = divisorSum l := (divisorSum_fixed f a b c d xs).symm
    _ = ∑ i ∈ (number l).divisors, i := divisorSum_eq hv
    _ = ∑ i ∈ n.divisors, i := congrArg (fun k : ℕ => ∑ i ∈ k.divisors, i) (number_fixed f a b c d xs)
    _ = (∑ i ∈ n.properDivisors, i) + n :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
set_option maxHeartbeats 500000 in
theorem close_fixed {xs : Coordinates} {f a b c d : ℕ} (hf : 2 ≤ f)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (ht : tailSix xs 99) (hl : xs.length = 4)
    (hv : PrimeCoordinates ((3,2) :: (5,f) :: (37,a) :: (47,d) :: (53,b) :: (67,c) :: xs))
    (hsize : fixedM f a b c d * number xs < 10^21)
    (hw : (fixedM f a b c d * number xs).Weird) :
    False := by
  obtain ⟨hcov, hdn⟩ := covered_fixed hf ha hb hc hd ht hl hv hsize
  exact contradict_gaps (sigma_sum_fixed hv) hdn (odd_number_fixed ht)
    hd (exponent_bound hf ha hb hc ht hl hsize) (sigma_factor_47 f a b c d xs)
    (only_tiny_gaps hw hdn hcov)
end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro xs ys hslot hprime n hbound hweird _
  obtain ⟨hf, ht, hl⟩ := hslot
  obtain ⟨⟨p,e⟩, rest1, h3, hr1, rfl⟩ := List.forall₂_cons_left_iff.mp hf
  obtain ⟨⟨q,f⟩, rest2, h5, hr2, rfl⟩ := List.forall₂_cons_left_iff.mp hr1
  obtain ⟨⟨u,a⟩, rest3, h37, hr3, rfl⟩ := List.forall₂_cons_left_iff.mp hr2
  obtain ⟨⟨v,d⟩, rest4, h47, hr4, rfl⟩ := List.forall₂_cons_left_iff.mp hr3
  obtain ⟨⟨w,b⟩, rest5, h53, hr5, rfl⟩ := List.forall₂_cons_left_iff.mp hr4
  obtain ⟨⟨z,c⟩, rest6, h67, hr6, rfl⟩ := List.forall₂_cons_left_iff.mp hr5
  have hnil := List.forall₂_nil_left_iff.mp hr6
  have hp : 3 = p := h3.2.1
  have heq : 2 = e := h3.2.2.2 rfl
  have hq : 5 = q := h5.2.1
  have hfq : 2 ≤ f := h5.2.2.1
  have hu : 37 = u := h37.2.1
  have hv : 47 = v := h47.2.1
  have hw : 53 = w := h53.2.1
  have hz : 67 = z := h67.2.1
  have ha : 1 ≤ a := h37.2.2.1
  have hd : 1 ≤ d := h47.2.2.1
  have hb : 1 ≤ b := h53.2.2.1
  have hc : 1 ≤ c := h67.2.2.1
  subst rest6 p e q u v w z
  change 9 * (5^f * (37^a * (47^d * (53^b * (67^c * number ys))))) < 10^21 at hbound
  change (9 * (5^f * (37^a * (47^d * (53^b * (67^c * number ys)))))).Weird at hweird
  have hsize : fixedM f a b c d * number ys < 10^21 := by
    simpa only [fixedM, ← Nat.mul_assoc] using hbound
  have hw' : (fixedM f a b c d * number ys).Weird := by
    simpa only [fixedM, ← Nat.mul_assoc] using hweird
  exact close_fixed hfq ha hb hc hd ht hl hprime hsize hw'