import OMAStatements.S_mo_492903
import Mathlib

namespace OMA_H_S
open ONote OMA.S_mo_492903

theorem sg_def {o : ONote} {x} (e : fundamentalSequence o = x) :
    slowGrowing o =
      match
        (motive := (x : Option ONote ⊕ (ℕ → ONote)) → FundamentalSequenceProp o x → ℕ → ℕ)
        x, e ▸ fundamentalSequence_has_prop o with
      | Sum.inl none, _ => fun _ => 0
      | Sum.inl (some a), _ => fun i => slowGrowing a i + 1
      | Sum.inr f, _ => fun i => slowGrowing (f i) i := by
  subst x
  rw [slowGrowing]
  rfl

theorem sg_zero (o : ONote) (h : fundamentalSequence o = Sum.inl none) (n : ℕ) : slowGrowing o n = 0 := by
  rw [sg_def h]

theorem sg_succ (o a : ONote) (h : fundamentalSequence o = Sum.inl (some a)) (n : ℕ) :
    slowGrowing o n = slowGrowing a n + 1 := by
  rw [sg_def h]

theorem sg_lim (o : ONote) (f) (h : fundamentalSequence o = Sum.inr f) (n : ℕ) :
    slowGrowing o n = slowGrowing (f n) n := by
  rw [sg_def h]

theorem sg (o : ONote) (n : ℕ) : ∀ a m b, o = oadd a m b →
    slowGrowing o n = (n+1) ^ slowGrowing a n * (m:ℕ) + slowGrowing b n := by
  induction o using (InvImage.wf ONote.repr Ordinal.lt_wf).induction with
  | _ o IH =>
    intro a m b e
    have P := fundamentalSequence_has_prop o
    have hz : slowGrowing 0 n = 0 := sg_zero 0 rfl n
    have hz' : slowGrowing ONote.zero n = 0 := hz
    have desc : ∀ c, fundamentalSequence o = Sum.inl (some c) → InvImage (· < ·) ONote.repr c o := by
      intro c hc
      rw [hc] at P
      show c.repr < o.repr
      rw [P.1]; exact Order.lt_succ _
    have desc' : ∀ f, fundamentalSequence o = Sum.inr f → InvImage (· < ·) ONote.repr (f n) o := by
      intro f hf
      rw [hf] at P
      exact (P.2.1 n).2.1
    have Pa := fundamentalSequence_has_prop a
    have key : fundamentalSequence o = fundamentalSequence (oadd a m b) := by rw [e]
    rw [fundamentalSequence] at key
    rcases hb : fundamentalSequence b with (_ | b') | f
    · have Pb := fundamentalSequence_has_prop b
      rw [hb] at Pb
      have b0 : b = 0 := Pb
      have gb : slowGrowing b n = 0 := by rw [b0, hz]
      rw [hb] at key
      simp only at key
      obtain ⟨k, hk⟩ : ∃ k, m.natPred = k := ⟨_, rfl⟩
      have hm : (m:ℕ) = k + 1 := by rw [← hk, add_comm, PNat.one_add_natPred]
      rw [gb, hm, Nat.add_zero]
      rcases ha : fundamentalSequence a with (_ | a') | g
      · rw [ha] at Pa
        have a0 : a = 0 := Pa
        have ga : slowGrowing a n = 0 := by rw [a0, hz]
        rw [ha, hk] at key
        cases k with
        | zero =>
          simp only at key
          rw [sg_succ o _ key, ga]
          simp [hz, hz']
        | succ k =>
          simp only at key
          rw [sg_succ o _ key, IH _ (desc _ key) _ _ _ rfl, ga]
          simp [hz, hz']
      · have ga : slowGrowing a n = slowGrowing a' n + 1 := sg_succ a a' ha n
        rw [ha, hk] at key
        cases k with
        | zero =>
          simp only at key
          have d := desc' _ key
          rw [sg_lim o _ key, IH _ d _ _ _ rfl, ga, pow_succ]
          simp [hz, hz']
        | succ k =>
          simp only at key
          have d := desc' _ key
          have d2 : InvImage (· < ·) ONote.repr (oadd a' n.succPNat ONote.zero) o := by
            rw [ha] at Pa
            show (oadd a' n.succPNat ONote.zero).repr < o.repr
            refine lt_of_le_of_lt ?_ d
            simp only [ONote.repr]
            exact le_add_self
          rw [sg_lim o _ key, IH _ d _ _ _ rfl, IH _ d2 _ _ _ rfl, ga, pow_succ]
          simp [hz, hz']
          ring
      · have ga : slowGrowing a n = slowGrowing (g n) n := sg_lim a g ha n
        rw [ha, hk] at key
        cases k with
        | zero =>
          simp only at key
          have d := desc' _ key
          rw [sg_lim o _ key, IH _ d _ _ _ rfl, ga]
          simp [hz, hz']
        | succ k =>
          simp only at key
          have d := desc' _ key
          have d2 : InvImage (· < ·) ONote.repr (oadd (g n) 1 ONote.zero) o := by
            show (oadd (g n) 1 ONote.zero).repr < o.repr
            refine lt_of_le_of_lt ?_ d
            simp only [ONote.repr]
            exact le_add_self
          rw [sg_lim o _ key, IH _ d _ _ _ rfl, IH _ d2 _ _ _ rfl, ga]
          simp [hz, hz']
          ring
    · rw [hb] at key
      simp only at key
      have d := desc _ key
      rw [sg_succ o _ key, IH _ d _ _ _ rfl, sg_succ b b' hb]
      ring
    · rw [hb] at key
      simp only at key
      have d := desc' _ key
      rw [sg_lim o _ key, IH _ d _ _ _ rfl, sg_lim b f hb]

def g (m : ℕ) : ℕ := 2 ^ m

theorem le_g (x : ℕ) : x ≤ g x := le_of_lt Nat.lt_two_pow_self
theorem g_mono : Monotone g := fun a b h => Nat.pow_le_pow_right (by norm_num) h
theorem it_mono (n : ℕ) : Monotone (fun k => g^[k] n) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [Function.iterate_succ_apply']
  exact le_g _
theorem le_it (k n : ℕ) : n ≤ g^[k] n := it_mono n (Nat.zero_le k)

theorem two_mul_le (x : ℕ) : 2 * x ≤ 2 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have : 0 < x → 2 ≤ 2^x := fun h => Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp
    · have := this h; omega

theorem bound (o : ONote) : ∃ k, ∀ᶠ n in Filter.atTop, slowGrowing o n ≤ g^[k] n := by
  induction o with
  | zero =>
    refine ⟨0, Filter.Eventually.of_forall fun n => ?_⟩
    have : slowGrowing ONote.zero n = 0 := sg_zero _ rfl n
    omega
  | oadd a m b iha ihb =>
    obtain ⟨ka, ha⟩ := iha
    obtain ⟨kb, hb⟩ := ihb
    refine ⟨3 + max ka kb, ?_⟩
    filter_upwards [ha, hb, Filter.eventually_ge_atTop (m:ℕ), Filter.eventually_ge_atTop 1] with n h1 h2 h3 h4
    rw [sg _ n a m b rfl, Function.iterate_add_apply]
    have hx : slowGrowing a n ≤ g^[max ka kb] n := h1.trans (it_mono n (le_max_left ka kb))
    have hy : slowGrowing b n ≤ g^[max ka kb] n := h2.trans (it_mono n (le_max_right ka kb))
    have hn := le_it (max ka kb) n
    generalize g^[max ka kb] n = X at *
    show _ ≤ g (g (g X))
    have e1 : (n+1)^slowGrowing a n ≤ 2^(X*X) := by
      calc (n+1)^slowGrowing a n ≤ (2^n)^slowGrowing a n :=
            Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
        _ = 2^(n * slowGrowing a n) := by rw [pow_mul]
        _ ≤ 2^(X*X) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hn hx)
    have e2 : (m:ℕ) ≤ 2^X := (h3.trans hn).trans (le_g X)
    have e3 : slowGrowing b n ≤ 2^X := hy.trans (le_g X)
    have e4 : (n+1)^slowGrowing a n * (m:ℕ) + slowGrowing b n ≤ 2^(X*X+X+1) := by
      have := Nat.mul_le_mul e1 e2
      rw [← pow_add] at this
      have h5 : 2^X ≤ 2^(X*X+X) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ 2 (X*X+X)]
      omega
    refine e4.trans (g_mono ?_)
    show X*X+X+1 ≤ 2^(2^X)
    have h6 : X + 1 ≤ 2^X := Nat.lt_two_pow_self
    calc X*X+X+1 ≤ (X+1)*(X+1) := by nlinarith
      _ ≤ 2^X * 2^X := Nat.mul_le_mul h6 h6
      _ = 2^(2*X) := by rw [two_mul, pow_add]
      _ ≤ 2^(2^X) := Nat.pow_le_pow_right (by norm_num) (two_mul_le X)

def t (k : ℕ) : ONote := (fun a => a.oadd 1 0)^[k] 0

theorem t_succ (k n : ℕ) : slowGrowing (t (k+1)) n = (n+1)^slowGrowing (t k) n := by
  have e : t (k+1) = oadd (t k) 1 0 := by
    simp only [t, Function.iterate_succ_apply']
  rw [sg _ n _ _ _ e, sg_zero 0 rfl]
  simp

theorem t_nf (k : ℕ) : (t k).NF := by
  induction k with
  | zero => exact NF.zero
  | succ k ih =>
    have e : t (k+1) = oadd (t k) 1 0 := by
      simp only [t, Function.iterate_succ_apply']
    rw [e]
    exact NF.oadd ih _ NFBelow.zero

theorem t_low (k n : ℕ) (hn : 1 ≤ n) : g^[k] n ≤ slowGrowing (t (k+2)) n := by
  induction k with
  | zero =>
    have h0 : slowGrowing (t 0) n = 0 := sg_zero _ rfl n
    rw [t_succ, t_succ, h0]
    simp
  | succ k ih =>
    rw [t_succ, Function.iterate_succ_apply']
    exact (g_mono ih).trans (Nat.pow_le_pow_left (by omega) _)

theorem t_mono (n : ℕ) (hn : 1 ≤ n) : Monotone (fun k => slowGrowing (t k) n) := by
  apply monotone_nat_of_le_succ
  intro k
  simp only [t_succ]
  exact le_of_lt (Nat.lt_pow_self (by omega))

theorem el (k : ℕ) : Elementary (g^[k]) := ⟨k, Filter.Eventually.of_forall fun _ => le_rfl⟩

theorem nd (H : ℕ → ℕ) (h : ∀ n, 3 ≤ n → H n ≤ 2^n * n) : ¬ Dominates H := by
  intro d
  obtain ⟨n, h1, h2⟩ := ((d _ (el 2)).and (Filter.eventually_ge_atTop 3)).exists
  have a := h n h2
  have b : 2^n * n < 2^n * 2^n := Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by positivity)
  have c : 2^n * 2^n ≤ 2^(2^n) := by
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by norm_num) (two_mul_le n)
  have e : g^[2] n = 2^(2^n) := rfl
  omega

end OMA_H_S

open OMA_H_S OMA.S_mo_492903 ONote in
theorem OMA.solution : type_of% @OMA.S_mo_492903.main := by
  refine ⟨fun f => ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    refine ⟨t (k+2), t_nf _, ?_⟩
    filter_upwards [hk, Filter.eventually_ge_atTop 1] with n h1 h2
    exact h1.trans (t_low k n h2)
  · rintro ⟨o, _, ho⟩
    obtain ⟨k, hk⟩ := bound o
    refine ⟨k, ?_⟩
    filter_upwards [ho, hk] with n h1 h2
    exact h1.trans h2
  · apply nd
    intro n hn
    rw [fastGrowing_zero]
    have : 2 ≤ 2^n := Nat.le_self_pow (by omega) 2
    have := Nat.mul_le_mul_right n this
    omega
  · apply nd
    intro n hn
    rw [fastGrowing_one]
    have : 2 ≤ 2^n := Nat.le_self_pow (by omega) 2
    exact Nat.mul_le_mul_right n this
  · apply nd
    intro n _
    rw [fastGrowing_two]
  · rintro f ⟨k, hk⟩
    filter_upwards [hk, Filter.eventually_ge_atTop k, Filter.eventually_ge_atTop 1] with n h1 h2 h3
    have e : fastGrowing 3 n = (fastGrowing 2)^[n] n := by
      rw [fastGrowing_succ 3 (show fundamentalSequence 3 = Sum.inl (some 2) from rfl)]
    have low : ∀ j, g^[j] n ≤ (fastGrowing 2)^[j] n := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fastGrowing_two]
        have : 1 ≤ (fun n => 2^n * n)^[j] n := by
          rw [← fastGrowing_two]; exact h3.trans ((le_it j n).trans ih)
        rw [fastGrowing_two] at ih
        exact (g_mono ih).trans (Nat.le_mul_of_pos_right _ this)
    rw [e]
    exact h1.trans ((it_mono n h2).trans (low n))
  · intro o _ d
    obtain ⟨k, hk⟩ := bound o
    obtain ⟨n, h1, h2⟩ := ((d _ (el (k+1))).and hk).exists
    have h3 := h1.trans h2
    rw [Function.iterate_succ_apply'] at h3
    exact absurd h3 (not_le.mpr (Nat.lt_two_pow_self))
  · rintro f ⟨k, hk⟩
    filter_upwards [hk, Filter.eventually_ge_atTop (k+2), Filter.eventually_ge_atTop 1] with n h1 h2 h3
    exact h1.trans ((t_low k n h3).trans (t_mono n h3 h2))
