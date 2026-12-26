import OMAStatements.S_mo_444978

open OMA.S_mo_444978

namespace P444978

universe u

variable {M : Type u} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] {E : M → M}

theorem lt_succ (h : IOpenExp M E) {a b : M} (hab : a < b + 1) : a ≤ b := by
  by_contra hc
  push Not at hc
  obtain ⟨c, rfl⟩ := h.sub b a hc.le
  have hc0 : 0 < c := by
    rcases (h.nonneg c).eq_or_lt with h0 | h0
    · rw [← h0, add_zero] at hc
      exact absurd hc (lt_irrefl _)
    · exact h0
  have : b + 1 ≤ b + c := by
    have := h.discrete c hc0
    gcongr
  exact absurd (lt_of_lt_of_le hab this) (lt_irrefl _)

theorem succ_le (h : IOpenExp M E) {a b : M} (hab : a < b) : a + 1 ≤ b := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_lt_of_le hab (lt_succ h hc)) (lt_irrefl _)

theorem one_le_exp (h : IOpenExp M E) : ∀ x, 1 ≤ E x := by
  refine h.induction _ (.le (.param 1) (.exp .var)) (by rw [h.exp_zero]) ?_
  intro x hx
  rw [h.exp_succ, two_mul]
  exact le_add_of_le_of_nonneg hx (h.nonneg _)

theorem exp_pos (h : IOpenExp M E) (x : M) : 0 < E x :=
  lt_of_lt_of_le zero_lt_one (one_le_exp h x)

theorem exp_add (h : IOpenExp M E) (a b : M) : E (a + b) = E a * E b := by
  refine h.induction (fun b => E (a + b) = E a * E b)
    (.eq (.exp (.add (.param a) .var)) (.mul (.param (E a)) (.exp .var))) ?_ ?_ b
  · simp [h.exp_zero]
  · intro x hx
    show E (a + (x + 1)) = E a * E (x + 1)
    rw [← add_assoc, h.exp_succ, h.exp_succ, hx]
    ring

theorem succ_le_exp (h : IOpenExp M E) : ∀ x, x + 1 ≤ E x := by
  refine h.induction _ (.le (.add .var (.param 1)) (.exp .var)) (by simp [h.exp_zero]) ?_
  intro x hx
  rw [h.exp_succ, two_mul]
  exact add_le_add hx (one_le_exp h x)

theorem lt_exp (h : IOpenExp M E) (x : M) : x < E x :=
  lt_of_lt_of_le (lt_add_one x) (succ_le_exp h x)

theorem exp_mono (h : IOpenExp M E) {a b : M} (hab : a ≤ b) : E a ≤ E b := by
  obtain ⟨c, rfl⟩ := h.sub a b hab
  rw [exp_add h]
  exact le_mul_of_one_le_right (h.nonneg _) (one_le_exp h c)

theorem lt_of_exp_lt (h : IOpenExp M E) {a b : M} (hab : E a < E b) : a < b := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_lt_of_le hab (exp_mono h hc)) (lt_irrefl _)

theorem exists_log (h : IOpenExp M E) {a : M} (ha : 0 < a) :
    ∃ l, E l ≤ a ∧ a < E (l + 1) := by
  by_contra hc
  push Not at hc
  have key := h.induction (fun l => E l ≤ a) (.le (.exp .var) (.param a))
    (by simpa [h.exp_zero] using h.discrete a ha) hc a
  exact absurd (lt_of_lt_of_le (lt_exp h a) key) (lt_irrefl _)

theorem exists_div (h : IOpenExp M E) (a : M) {b : M} (hb : 0 < b) :
    ∃ q r, q * b + r = a ∧ r < b := by
  have : ∃ q, q * b ≤ a ∧ a < (q + 1) * b := by
    by_contra hc
    push Not at hc
    have key := h.induction (fun q => q * b ≤ a) (.le (.mul .var (.param b)) (.param a))
      (by simpa using h.nonneg a) hc (a + 1)
    have h1 : a + 1 ≤ (a + 1) * b :=
      le_mul_of_one_le_right (h.nonneg _) (h.discrete b hb)
    exact absurd (lt_of_lt_of_le (lt_add_one a) (h1.trans key)) (lt_irrefl _)
  obtain ⟨q, h1, h2⟩ := this
  obtain ⟨r, hr⟩ := h.sub _ _ h1
  refine ⟨q, r, hr, ?_⟩
  rw [← hr, add_mul, one_mul] at h2
  exact lt_of_add_lt_add_left h2

theorem div_aux (h : IOpenExp M E) {q q' r r' e : M} (hr : r < e)
    (heq : q * e + r = q' * e + r') : q' ≤ q := by
  by_contra hc
  push Not at hc
  have h1 := succ_le h hc
  have h2 : q * e + r < (q + 1) * e := by
    rw [add_mul, one_mul]
    gcongr
  have h3 : (q + 1) * e ≤ q' * e := mul_le_mul_of_nonneg_right h1 (h.nonneg _)
  have h4 : q' * e ≤ q' * e + r' := le_add_of_nonneg_right (h.nonneg _)
  rw [heq] at h2
  exact absurd (lt_of_lt_of_le h2 (h3.trans h4)) (lt_irrefl _)

theorem div_unique (h : IOpenExp M E) {q q' r r' e : M} (hr : r < e) (hr' : r' < e)
    (heq : q * e + r = q' * e + r') : q = q' ∧ r = r' := by
  have h1 : q = q' := le_antisymm (div_aux h hr' heq.symm) (div_aux h hr heq)
  subst h1
  exact ⟨rfl, add_left_cancel heq⟩

theorem log_unique (h : IOpenExp M E) {a l m : M} (h1 : E l ≤ a) (h2 : a < E (l + 1))
    (h3 : E m ≤ a) (h4 : a < E (m + 1)) : l = m :=
  le_antisymm (lt_succ h (lt_of_exp_lt h (lt_of_le_of_lt h1 h4)))
    (lt_succ h (lt_of_exp_lt h (lt_of_le_of_lt h3 h2)))

open Classical in
noncomputable def len (E : M → M) (a : M) : M :=
  if h : ∃ l, E l ≤ a ∧ a < E (l + 1) then h.choose else 0

open Classical in
noncomputable def tail (E : M → M) (a : M) : M :=
  if h : ∃ t, E (len E a) + t = a then h.choose else 0

noncomputable def cat (E : M → M) (a b : M) : M := a * E (len E b) + tail E b

theorem len_spec (h : IOpenExp M E) {a : M} (ha : 0 < a) :
    E (len E a) ≤ a ∧ a < E (len E a + 1) := by
  have := exists_log h ha
  unfold len
  rw [dif_pos this]
  exact this.choose_spec

theorem len_eq (h : IOpenExp M E) {a l : M} (h1 : E l ≤ a) (h2 : a < E (l + 1)) :
    len E a = l :=
  have ha := lt_of_lt_of_le (exp_pos h l) h1
  log_unique h (len_spec h ha).1 (len_spec h ha).2 h1 h2

theorem tail_spec (h : IOpenExp M E) {a : M} (ha : 0 < a) : E (len E a) + tail E a = a := by
  have := h.sub _ _ (len_spec h ha).1
  unfold tail
  rw [dif_pos this]
  exact this.choose_spec

theorem tail_lt (h : IOpenExp M E) {a : M} (ha : 0 < a) : tail E a < E (len E a) := by
  have h1 := (len_spec h ha).2
  have h2 := tail_spec h ha
  rw [h.exp_succ, two_mul] at h1
  have h3 : E (len E a) + tail E a < E (len E a) + E (len E a) := by rw [h2]; exact h1
  exact lt_of_add_lt_add_left h3

/-- An element given by its length and its tail. -/
theorem build (h : IOpenExp M E) {l t : M} (ht : t < E l) :
    0 < E l + t ∧ len E (E l + t) = l ∧ tail E (E l + t) = t := by
  have h0 : 0 < E l + t := lt_of_lt_of_le (exp_pos h l) (le_add_of_nonneg_right (h.nonneg _))
  have h1 : len E (E l + t) = l := by
    refine len_eq h (le_add_of_nonneg_right (h.nonneg _)) ?_
    rw [h.exp_succ, two_mul]
    gcongr
  refine ⟨h0, h1, ?_⟩
  have := tail_spec h h0
  rw [h1] at this
  exact add_left_cancel this

theorem cat_pos (h : IOpenExp M E) {a b : M} (ha : 0 < a) : 0 < cat E a b :=
  lt_of_lt_of_le (mul_pos ha (exp_pos h _)) (le_add_of_nonneg_right (h.nonneg _))

theorem cat_form (h : IOpenExp M E) {a b : M} (ha : 0 < a) (hb : 0 < b) :
    cat E a b = E (len E a + len E b) + (tail E a * E (len E b) + tail E b) ∧
      tail E a * E (len E b) + tail E b < E (len E a + len E b) := by
  constructor
  · unfold cat
    conv_lhs => rw [← tail_spec h ha]
    rw [exp_add h]
    ring
  · have h1 := succ_le h (tail_lt h ha)
    calc tail E a * E (len E b) + tail E b < tail E a * E (len E b) + E (len E b) := by
          have := tail_lt h hb
          gcongr
      _ = (tail E a + 1) * E (len E b) := by ring
      _ ≤ E (len E a) * E (len E b) := mul_le_mul_of_nonneg_right h1 (h.nonneg _)
      _ = _ := (exp_add h _ _).symm

theorem len_cat (h : IOpenExp M E) {a b : M} (ha : 0 < a) (hb : 0 < b) :
    len E (cat E a b) = len E a + len E b := by
  obtain ⟨h1, h2⟩ := cat_form h ha hb
  rw [h1]
  exact (build h h2).2.1

theorem tail_cat (h : IOpenExp M E) {a b : M} (ha : 0 < a) (hb : 0 < b) :
    tail E (cat E a b) = tail E a * E (len E b) + tail E b := by
  obtain ⟨h1, h2⟩ := cat_form h ha hb
  rw [h1]
  exact (build h h2).2.2

theorem cat_assoc (h : IOpenExp M E) {a b c : M} (_ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cat E (cat E a b) c = cat E a (cat E b c) := by
  have h1 : cat E a (cat E b c) = a * E (len E b + len E c) +
      (tail E b * E (len E c) + tail E c) := by
    rw [← len_cat h hb hc, ← tail_cat h hb hc]
    rfl
  rw [h1, exp_add h]
  unfold cat
  ring

theorem cat_inj (h : IOpenExp M E) {a b c d : M} (hb : 0 < b) (hd : 0 < d)
    (hl : len E b = len E d) (heq : cat E a b = cat E c d) : a = c ∧ b = d := by
  have h1 := tail_lt h hb
  have h2 := tail_lt h hd
  unfold cat at heq
  rw [hl] at h1 heq
  obtain ⟨h3, h4⟩ := div_unique h h1 h2 heq
  refine ⟨h3, ?_⟩
  rw [← tail_spec h hb, ← tail_spec h hd, hl, h4]

theorem exists_cut (h : IOpenExp M E) {a i j : M} (ha : 0 < a) (hij : i + j = len E a) :
    ∃ b c, 0 < b ∧ 0 < c ∧ len E b = i ∧ len E c = j ∧ cat E b c = a := by
  obtain ⟨q, r, h1, h2⟩ := exists_div h a (exp_pos h j)
  obtain ⟨h3, h4, h5⟩ := build h h2
  have hq : 0 < q := by
    rcases (h.nonneg q).eq_or_lt with h0 | h0
    · exfalso
      rw [← h0, zero_mul, zero_add] at h1
      have h6 : E j ≤ E (len E a) := exp_mono h (by
        rw [← hij]
        exact le_add_of_nonneg_left (h.nonneg _))
      rw [h1] at h2
      exact absurd (lt_of_lt_of_le h2 (h6.trans (len_spec h ha).1)) (lt_irrefl _)
    · exact h0
  have hc : cat E q (E j + r) = a := by
    unfold cat
    rw [h4, h5, h1]
  refine ⟨q, E j + r, hq, h3, ?_, h4, hc⟩
  have h6 := len_cat h hq h3
  rw [hc, h4, ← hij] at h6
  exact (add_right_cancel h6).symm

theorem editor (h : IOpenExp M E) {a b c d : M} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (heq : cat E a b = cat E c d) (hl : len E b ≤ len E d) :
    ∃ w, 0 < w ∧ cat E c w = a ∧ cat E w b = d := by
  obtain ⟨k, hk⟩ := h.sub _ _ hl
  obtain ⟨w, e, hw, he, -, h2, h3⟩ := exists_cut h hd ((add_comm k _).trans hk)
  rw [← h3, ← cat_assoc h hc hw he] at heq
  obtain ⟨h4, h5⟩ := cat_inj h hb he h2.symm heq
  exact ⟨w, hw, h4.symm, by rw [h5, h3]⟩

theorem exp_one (h : IOpenExp M E) : E 1 = 2 := by
  have := h.exp_succ 0
  rwa [zero_add, h.exp_zero, mul_one] at this

theorem len_zero (h : IOpenExp M E) {a : M} (ha : 0 < a) (hl : len E a = 0) : a = 1 := by
  have h1 := (len_spec h ha).2
  rw [hl, zero_add, exp_one h, ← one_add_one_eq_two] at h1
  exact le_antisymm (lt_succ h h1) (h.discrete a ha)

theorem len_one (h : IOpenExp M E) : len E (1 : M) = 0 :=
  len_eq h (by rw [h.exp_zero]) (by
    rw [zero_add, exp_one h, ← one_add_one_eq_two]
    exact lt_add_one 1)

theorem tail_one (h : IOpenExp M E) : tail E (1 : M) = 0 := by
  have := tail_spec h (zero_lt_one (α := M))
  rw [len_one h, h.exp_zero] at this
  exact add_left_cancel (this.trans (add_zero 1).symm)

theorem three_eq : (3 : M) = 2 + 1 := two_add_one_eq_three.symm

theorem len_two (h : IOpenExp M E) : len E (2 : M) = 1 :=
  len_eq h (by rw [exp_one h]) (by
    rw [h.exp_succ, exp_one h, two_mul]
    exact lt_add_of_pos_left _ two_pos)

theorem len_three (h : IOpenExp M E) : len E (3 : M) = 1 :=
  len_eq h (by
    rw [exp_one h, three_eq]
    exact (lt_add_one _).le) (by
    rw [h.exp_succ, exp_one h, two_mul, three_eq]
    have : (1 : M) < 2 := one_lt_two
    gcongr)

theorem letters (h : IOpenExp M E) {a : M} (ha : 0 < a) (hl : len E a = 1) : a = 2 ∨ a = 3 := by
  obtain ⟨h1, h2⟩ := len_spec h ha
  rw [hl, exp_one h] at h1
  rw [hl, h.exp_succ, exp_one h, two_mul] at h2
  have h3 : a < (2 + 1) + 1 := by
    rw [add_assoc, one_add_one_eq_two]
    exact h2
  have h4 := lt_succ h h3
  rcases h4.eq_or_lt with h5 | h5
  · right
    rw [h5, three_eq]
  · left
    exact le_antisymm (lt_succ h h5) h1

theorem eq_zero_or (h : IOpenExp M E) {a b : M} (hab : a + b = 1) : a = 0 ∨ b = 0 := by
  rcases (h.nonneg a).eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  · right
    have h1 := h.discrete a h0
    refine le_antisymm ?_ (h.nonneg b)
    have : 1 + b ≤ 1 + 0 := by
      rw [add_zero]
      conv_rhs => rw [← hab]
      gcongr
    exact le_of_add_le_add_left this

end P444978

open P444978 in
theorem OMA.solution : type_of% @OMA.S_mo_444978.main := by
  intro M _ _ _ E h
  refine ⟨exp_add h, lt_exp h, len E, cat E, fun a ha => len_spec h ha, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a b ha hb
    refine ⟨cat_pos h ha, ?_⟩
    conv_rhs => rw [← tail_spec h hb]
    unfold P444978.cat
    rw [tail_spec h hb, add_assoc, add_comm (tail E b), tail_spec h hb]
  · intro a b ha hb
    exact len_cat h ha hb
  · intro a ha
    constructor
    · unfold P444978.cat
      rw [one_mul, tail_spec h ha]
    · unfold P444978.cat
      rw [len_one h, tail_one h, h.exp_zero, mul_one, add_zero]
  · intro a b c ha hb hc
    exact cat_assoc h ha hb hc
  · intro a b c d ha hb hc hd heq
    rcases le_total (len E b) (len E d) with hl | hl
    · obtain ⟨w, h1, h2⟩ := editor h ha hb hc hd heq hl
      exact ⟨w, h1, Or.inr h2⟩
    · obtain ⟨w, h1, h2⟩ := editor h hc hd ha hb heq.symm hl
      exact ⟨w, h1, Or.inl h2⟩
  · refine ⟨?_, one_lt_two.ne', ?_, ?_⟩
    · rw [three_eq]
      exact (lt_add_one _).ne
    · rw [three_eq]
      exact (one_lt_two.trans (lt_add_one _)).ne'
    · intro a b ha hb hab
      have h1 : len E a + len E b = 1 := by
        rw [← len_cat h ha hb]
        rcases hab with hab | hab
        · rw [hab, len_two h]
        · rw [hab, len_three h]
      rcases eq_zero_or h h1 with h2 | h2
      · exact Or.inl (len_zero h ha h2)
      · exact Or.inr (len_zero h hb h2)
  · intro a ha
    rcases (h.nonneg (len E a)).eq_or_lt with h0 | h0
    · exact Or.inl (len_zero h ha h0.symm)
    · right
      obtain ⟨i, hi⟩ := h.sub _ _ (h.discrete _ h0)
      obtain ⟨b, c, hb, hc, -, h2, h3⟩ := exists_cut h ha ((add_comm i 1).trans hi)
      refine ⟨b, hb, ?_⟩
      rcases letters h hc h2 with h4 | h4
      · left
        rw [← h4, h3]
      · right
        rw [← h4, h3]
  · intro a i j ha hij
    obtain ⟨b, c, hb, hc, h1, h2, h3⟩ := exists_cut h ha hij
    refine ⟨(b, c), ⟨hb, hc, h1, h2, h3⟩, ?_⟩
    rintro ⟨b', c'⟩ ⟨-, hc', -, h2', h3'⟩
    obtain ⟨h4, h5⟩ := cat_inj h hc' hc (h2'.trans h2.symm) (h3'.trans h3.symm)
    exact Prod.ext h4 h5
