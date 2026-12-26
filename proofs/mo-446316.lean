import OMAStatements.S_mo_446316

/-!
Source: https://mathoverflow.net/questions/446316
Credit: @Kay0k1

The clock of a winning strategy is the current position itself.
-/

open OMA.S_mo_446316 Ordinal

namespace OMA.P446316

/-! ### Diagonalization -/

lemma diag {ι X : Type} (hι : Cardinal.mk ι ≤ Cardinal.continuum) (P : ι → Set X)
    (hP : ∀ i, Cardinal.continuum ≤ Cardinal.mk (P i)) (E : Setoid X)
    (hE : ∀ x, {y | E y x}.Countable) :
    ∃ f : ι → X, (∀ i, f i ∈ P i) ∧ ∀ i j, i ≠ j → ¬ E (f i) (f j) := by
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq ι
  have key : ∀ (i : ι) (g : {j // r j i} → X), ∃ x ∈ P i, ∀ j, ¬ E x (g j) := by
    intro i g
    by_contra hcon
    push Not at hcon
    have hen : ∀ j, ∃ e : ℕ → X, {y | E y (g j)} = Set.range e := fun j =>
      (hE (g j)).exists_eq_range ⟨g j, E.refl _⟩
    choose e he using hen
    have hsub : P i ⊆ Set.range fun p : {j // r j i} × ℕ => e p.1 p.2 := by
      intro x hx
      obtain ⟨j, hj⟩ := hcon x hx
      have : x ∈ Set.range (e j) := by rw [← he j]; exact hj
      obtain ⟨n, hn⟩ := this
      exact ⟨(j, n), hn⟩
    have h1 := ((hP i).trans (Cardinal.mk_le_mk_of_subset hsub)).trans Cardinal.mk_range_le
    have h2 : Cardinal.mk {j // r j i} < Cardinal.continuum := by
      refine lt_of_lt_of_le ?_ hι
      have := Cardinal.card_typein_lt (r := r) i hr
      rwa [card_typein] at this
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat] at h1
    exact absurd h1 (not_le.2 (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum h2
      Cardinal.aleph0_lt_continuum))
  choose F hF1 hF2 using key
  have hwf : WellFounded r := IsWellFounded.wf
  let f : ι → X := hwf.fix fun i g => F i fun j => g j.1 j.2
  have hf : ∀ i, f i = F i fun j => f j.1 := fun i => hwf.fix_eq _ i
  refine ⟨f, fun i => by rw [hf]; exact hF1 _ _, ?_⟩
  have hlt : ∀ i j, r j i → ¬ E (f i) (f j) := by
    intro i j hj
    rw [hf i]
    exact hF2 i _ ⟨j, hj⟩
  intro i j hij
  rcases trichotomous_of r i j with h | h | h
  · exact fun h' => hlt j i h (E.symm h')
  · exact absurd h hij
  · exact hlt i j h

/-! ### Short plays -/

/-- The list of the first `n` moves. -/
def pre (x : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map x

lemma pre_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ m < n, x m = y m) : pre x n = pre y n := by
  unfold pre
  exact List.map_congr_left fun m hm => h m (List.mem_range.1 hm)

/-- Plays that follow `s` at all stages `n` with `n % 2 = c`. -/
def Con (c : ℕ) (s : List Bool → Bool) : Set (ℕ → Bool) :=
  {x | ∀ n, n % 2 = c → x n = s (pre x n)}

lemma exists_play (c : ℕ) (s : List Bool → Bool) (y : ℕ → Bool) :
    ∃ x ∈ Con c s, ∀ n, n % 2 ≠ c → x n = y (n / 2) := by
  let x : ℕ → Bool := fun n => @Nat.strongRec (fun _ => Bool) (fun n g =>
    if n % 2 = c then s ((List.range n).attach.map fun m => g m.1 (List.mem_range.1 m.2))
    else y (n / 2)) n
  have hx : ∀ n, x n = if n % 2 = c then s (pre x n) else y (n / 2) := by
    intro n
    show @Nat.strongRec (fun _ => Bool) _ n = _
    rw [Nat.strongRec_eq]
    split_ifs
    · congr 1
      unfold pre
      conv_rhs => rw [← List.attach_map_subtype_val (List.range n), List.map_map]
      rfl
    · rfl
  exact ⟨x, fun n hn => by rw [hx, if_pos hn], fun n hn => by rw [hx, if_neg hn]⟩

lemma card_con (c : ℕ) (hc : c < 2) (s : List Bool → Bool) :
    Cardinal.continuum ≤ Cardinal.mk (Con c s) := by
  choose g hg1 hg2 using exists_play c s
  have : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
  rw [← this]
  refine Cardinal.mk_le_of_injective (f := fun y => (⟨g y, hg1 y⟩ : Con c s)) ?_
  intro y y' h
  have h' : g y = g y' := congrArg Subtype.val h
  funext m
  have h1 : (2 * m + (1 - c)) % 2 ≠ c := by omega
  have h2 : (2 * m + (1 - c)) / 2 = m := by omega
  have h3 := hg2 y _ h1
  have h4 := hg2 y' _ h1
  rw [h2] at h3 h4
  rw [← h3, ← h4, h']

/-! ### Stages -/

lemma turn1_nat (n : ℕ) : Turn1 n ↔ n % 2 = 0 := by
  constructor
  · rintro ⟨β, m, h⟩
    have hβ : β = 0 := by
      by_contra hne
      have h1 : ω ≤ ω * β := Ordinal.le_mul_left _ (pos_iff_ne_zero.2 hne)
      have h2 : ω ≤ (n : Ordinal.{0}) := by
        rw [h]; exact h1.trans le_self_add
      exact absurd (natCast_lt_omega0 n) (not_lt.2 h2)
    rw [hβ, mul_zero, zero_add] at h
    have := Nat.cast_injective (R := Ordinal.{0}) h
    omega
  · intro h
    refine ⟨0, n / 2, ?_⟩
    rw [mul_zero, zero_add]
    congr 1; omega

/-- The natural number of a finite ordinal. -/
noncomputable def nt (a : Ordinal.{0}) : ℕ := Cardinal.toNat a.card

lemma nt_nat (n : ℕ) : nt n = n := by simp [nt]

/-- The strategy on lists induced by a strategy of the long game. -/
noncomputable def short (s : Strategy Bool) (l : List Bool) : Bool :=
  s l.length fun b => l.getD (nt b) false

lemma short_pre (s : Strategy Bool) (r : Ordinal.{0} → Bool) (n : ℕ) :
    short s (pre (fun m => r m) n) = s n (seg r n) := by
  have hlen : (pre (fun m => r m) n).length = n := by simp [pre]
  have : ∀ k : ℕ, k = n → s k (fun b => (pre (fun m => r m) n).getD (nt b) false) =
      s n (seg r n) := by
    rintro k rfl
    congr 1
    funext ⟨b, hb⟩
    obtain ⟨m, rfl⟩ := lt_omega0.1 (lt_trans hb (natCast_lt_omega0 k))
    have hm : m < k := by exact_mod_cast (show (m : Ordinal.{0}) < k from hb)
    simp [seg, nt_nat, pre, hm]
  exact this _ hlen

/-- A short play that follows the induced strategy extends to a long play that follows the given
one. -/
lemma exists_long (s : Strategy Bool) (x : ℕ → Bool) (T : Ordinal.{0} → Prop) (c : ℕ)
    (hT : ∀ n : ℕ, T n ↔ n % 2 = c) (hx : x ∈ Con c (short s)) :
    ∃ r : Ordinal.{0} → Bool, (∀ a, T a → r a = s a (seg r a)) ∧ ∀ n : ℕ, r n = x n := by
  classical
  let r : Ordinal.{0} → Bool := WellFounded.fix (r := (· < ·)) Ordinal.lt_wf (fun a g =>
    if a < ω then x (nt a) else s a fun b => g b.1 b.2)
  have hr : ∀ a, r a = if a < ω then x (nt a) else s a (seg r a) := by
    intro a
    exact WellFounded.fix_eq _ _ a
  have hrn : ∀ n : ℕ, r n = x n := by
    intro n
    rw [hr, if_pos (natCast_lt_omega0 n), nt_nat]
  refine ⟨r, fun a ha => ?_, hrn⟩
  by_cases h : a < ω
  · obtain ⟨n, rfl⟩ := lt_omega0.1 h
    rw [← short_pre s r n, hrn, hx n ((hT n).1 ha)]
    congr 1
    exact pre_congr fun m _ => (hrn m).symm
  · rw [hr, if_neg h]


/-! ### Clocks -/

lemma seg_congr' {K : Type*} {a : Ordinal.{0}} {r r' : Ordinal.{0} → K} (h : ∀ b < a, r b = r' b) :
    seg r a = seg r' a := funext fun b => h b.1 b.2

lemma succ_lt_omega1 {a : Ordinal.{0}} (h : a < ω_ 1) : a + 1 < ω_ 1 := by
  have h1 : Order.IsSuccLimit (ω_ 1 : Ordinal.{0}) := by
    rw [← Cardinal.ord_aleph]
    exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have := h1.succ_lt h
  rwa [Order.succ_eq_add_one] at this

section clock

variable {K : Type} [Nonempty K] (X : Pos K)

/-- extension of a position to a total function -/
noncomputable def ext (a : Ordinal.{0}) (h : Set.Iio a → K) : Ordinal.{0} → K := by
  classical exact fun b => if hb : b < a then h ⟨b, hb⟩ else Classical.arbitrary K

lemma ext_seg (r : Ordinal.{0} → K) {a b : Ordinal.{0}} (hb : b < a) : ext a (seg r a) b = r b := by
  simp [ext, seg, hb]

lemma clock_of_win (h : Win1 X) :
    ∃ (C : Type 1) (lt : C → C → Prop), Clock C lt ∧ ClockWin X C lt := by
  obtain ⟨s, hs⟩ := h
  let lt : Ordinal.{0} × (Ordinal.{0} → K) → Ordinal.{0} × (Ordinal.{0} → K) → Prop := fun p q =>
    p.1 < q.1 ∧ (∀ b < p.1, p.2 b = q.2 b) ∧ q.1 < ω_ 1 ∧ (∀ a ≤ q.1, X a (seg q.2 a)) ∧
      ∀ a < q.1, Turn1 a → q.2 a = s a (seg q.2 a)
  refine ⟨Ordinal.{0} × (Ordinal.{0} → K), lt, ⟨?_, ?_⟩, fun a h _ => s a h,
    fun a h _ => (a, ext a h), ?_⟩
  · rintro x y z ⟨h1, h2, -⟩ ⟨h4, h5, h6⟩
    exact ⟨h1.trans h4, fun b hb => (h2 b hb).trans (h5 b (hb.trans h1)), h6⟩
  · rintro ⟨g, hg⟩
    have hle : ∀ a < ω_ 1, a ≤ (g a).1 := by
      intro a
      induction a using WellFoundedLT.induction with
      | _ a ih =>
        intro ha
        by_contra hc
        have hc := not_le.1 hc
        have h1 := ih _ hc (hc.trans ha)
        exact absurd (hg _ _ hc ha).1 (not_lt.2 h1)
    let r : Ordinal.{0} → K := fun b => (g (b + 1)).2 b
    have hr : ∀ a < ω_ 1, 0 < a → ∀ b < (g a).1, b < ω_ 1 → r b = (g a).2 b := by
      intro a ha _ b hb hb1
      have hb2 := succ_lt_omega1 hb1
      have hb3 : b < (g (b + 1)).1 := (lt_add_one b).trans_le (hle _ hb2)
      rcases lt_trichotomy a (b + 1) with h | h | h
      · exact ((hg _ _ h hb2).2.1 b hb).symm
      · subst h; rfl
      · exact (hg _ _ h ha).2.1 b hb3
    have hgood : ∀ a < ω_ 1, X a (seg r a) ∧ (Turn1 a → r a = s a (seg r a)) := by
      intro a ha
      have ha' := succ_lt_omega1 ha
      have h0 : (0 : Ordinal.{0}) < a + 1 := (show (0 : Ordinal.{0}) ≤ a from bot_le).trans_lt (lt_add_one a)
      have h1 := hg 0 (a + 1) h0 ha'
      have h2 : a < (g (a + 1)).1 := (lt_add_one a).trans_le (hle _ ha')
      have h3 : seg r a = seg (g (a + 1)).2 a :=
        seg_congr' fun b hb => hr _ ha' h0 b (hb.trans h2) (hb.trans ha)
      rw [h3, hr _ ha' h0 a h2 ha]
      exact ⟨h1.2.2.2.1 a h2.le, h1.2.2.2.2 a h2⟩
    obtain ⟨a, ha, h⟩ := hs r fun a ha => (hgood a ha).2
    exact h (hgood a ha).1
  · intro r c hc hr
    obtain ⟨a, ⟨ha, hX⟩, hmin⟩ := WellFounded.has_min (r := ((· < ·) : Ordinal.{0} → _ → Prop))
      wellFounded_lt {a | a < ω_ 1 ∧ ¬ X a (seg r a)} (by
        obtain ⟨a, ha, h⟩ := hs r hr
        exact ⟨a, ha, h⟩)
    refine ⟨a, ha, hX, fun b b' hb hb' => ?_⟩
    have hb1 := hb'.trans ha
    have he : ∀ d ≤ b', seg (ext b' (seg r b')) d = seg r d := fun d hd =>
      seg_congr' fun e he => ext_seg r (he.trans_le hd)
    rw [hc b (hb.trans hb1), hc b' hb1]
    refine ⟨hb, fun d hd => ?_, hb1, fun d hd => ?_, fun d hd ht => ?_⟩
    · show ext b (seg r b) d = ext b' (seg r b') d
      rw [ext_seg r hd, ext_seg r (hd.trans hb)]
    · show X d (seg (ext b' (seg r b')) d)
      rw [he d hd]
      by_contra hn
      exact hmin d ⟨hd.trans_lt hb1, hn⟩ (hd.trans_lt hb')
    · show ext b' (seg r b') d = s d (seg (ext b' (seg r b')) d)
      rw [he d hd.le, ext_seg r hd]
      exact hr d (hd.trans hb1) ht

/-- the clock values determined by the moves -/
noncomputable def clk {C : Type 1} (t : (a : Ordinal.{0}) → (Set.Iio a → K) → (Set.Iio a → C) → C)
    (r : Ordinal.{0} → K) : Ordinal.{0} → C :=
  WellFounded.fix (r := (· < ·)) Ordinal.lt_wf fun a ih => t a (seg r a) fun b => ih b.1 b.2

omit [Nonempty K] in
lemma clk_eq {C : Type 1} (t : (a : Ordinal.{0}) → (Set.Iio a → K) → (Set.Iio a → C) → C)
    (r : Ordinal.{0} → K) (a : Ordinal.{0}) : clk t r a = t a (seg r a) (seg (clk t r) a) :=
  WellFounded.fix_eq _ _ a

omit [Nonempty K] in
lemma clk_congr {C : Type 1} (t : (a : Ordinal.{0}) → (Set.Iio a → K) → (Set.Iio a → C) → C)
    (r r' : Ordinal.{0} → K) (a : Ordinal.{0}) (h : ∀ b < a, r b = r' b) :
    clk t r a = clk t r' a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rw [clk_eq, clk_eq, seg_congr' h,
      seg_congr' (r := clk t r) (r' := clk t r') fun b hb => ih b hb fun d hd => h d (hd.trans hb)]

lemma win_of_clock {C : Type 1} {lt : C → C → Prop} (h : ClockWin X C lt) : Win1 X := by
  obtain ⟨s, t, h⟩ := h
  refine ⟨fun a p => s a p (seg (clk t (ext a p)) a), fun r hr => ?_⟩
  obtain ⟨a, ha, hX, -⟩ := h r (clk t r) (fun a _ => clk_eq t r a) fun a ha ht => by
    have := hr a ha ht
    beta_reduce at this
    rw [this]
    congr 1
    exact seg_congr' fun b hb => clk_congr t _ _ b fun d hd => ext_seg r (hd.trans hb)
  exact ⟨a, ha, hX⟩

omit [Nonempty K] in
lemma clopen {C : Type 1} {lt : C → C → Prop} (h : Clock C lt) (r : Ordinal.{0} → K)
    (c : Ordinal.{0} → C) :
    ∃ a < ω_ 1, (¬ X a (seg r a) ∧ Inc lt c a) ∨ ¬ Inc lt c a := by
  by_contra hc
  push Not at hc
  refine h.2 ⟨c, fun a b hab hb => ?_⟩
  exact (hc (b + 1) (succ_lt_omega1 hb)).2 a b hab (lt_add_one b)

end clock

/-! ### A win without a countable bound -/

/-- the run in which both players follow given strategies -/
lemma play {K : Type} (s s' : Strategy K) : ∃ r : Ordinal.{0} → K,
    (∀ a, Turn1 a → r a = s a (seg r a)) ∧ ∀ a, ¬ Turn1 a → r a = s' a (seg r a) := by
  classical
  let r : Ordinal.{0} → K := WellFounded.fix (r := (· < ·)) Ordinal.lt_wf fun a ih =>
    if Turn1 a then s a fun b => ih b.1 b.2 else s' a fun b => ih b.1 b.2
  have hr : ∀ a, r a = if Turn1 a then s a (seg r a) else s' a (seg r a) := fun a =>
    WellFounded.fix_eq _ _ a
  exact ⟨r, fun a h => by rw [hr, if_pos h], fun a h => by rw [hr, if_neg h]⟩

lemma turn1_succ {a : Ordinal.{0}} (h : Turn1 a) : ¬ Turn1 (a + 1) := by
  obtain ⟨β, n, rfl⟩ := h
  rintro ⟨γ, m, h⟩
  have h1 : ω * β + ((2 * n + 1 : ℕ) : Ordinal.{0}) = ω * γ + ((2 * m : ℕ) : Ordinal.{0}) := by
    rw [← h, add_assoc]; push_cast; rfl
  have h2 := congrArg (· % ω) h1
  simp only [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt (natCast_lt_omega0 _)] at h2
  have h3 : 2 * n + 1 = 2 * m := by exact_mod_cast h2
  omega

lemma unc : ¬ (Set.Iio (ω_ 1 : Ordinal.{0})).Countable := by
  intro h
  have h1 := Cardinal.mk_le_aleph0_iff.2 h.to_subtype
  rw [Cardinal.mk_Iio_ordinal] at h1
  simp at h1

lemma cou {α : Ordinal.{0}} (h : α < ω_ 1) : (Set.Iic α).Countable := by
  have h1 : α + 1 < ω_ 1 := succ_lt_omega1 h
  have h2 : (Set.Iio (α + 1)).Countable := by
    apply Cardinal.mk_le_aleph0_iff.1
    rw [Cardinal.mk_Iio_ordinal]
    have : (α + 1).card < Cardinal.aleph 1 := by
      rwa [← Cardinal.lt_ord, Cardinal.ord_aleph]
    rw [← Cardinal.succ_aleph0, Order.lt_succ_iff] at this
    exact Cardinal.lift_le_aleph0.2 this
  exact h2.mono fun b hb => lt_of_le_of_lt hb (lt_add_one α)

lemma no_bound : ∃ X : Pos ℕ, (∀ r, Out X r) ∧ ∀ α < ω_ 1, ∀ s : Strategy ℕ,
    ∃ r : Ordinal.{0} → ℕ, (∀ a, Turn1 a → r a = s a (seg r a)) ∧ ∀ a ≤ α, X a (seg r a) := by
  classical
  refine ⟨fun a h => ∀ b b' : Set.Iio a, ¬ Turn1 b → ¬ Turn1 b' → h b = h b' → b = b',
    fun r => ?_, fun α hα s => ?_⟩
  · by_contra hc
    have hX : ∀ a < ω_ 1, ∀ b b' : Set.Iio a, ¬ Turn1 b → ¬ Turn1 b' → r b = r b' → b = b' := by
      intro a ha
      by_contra h
      exact hc ⟨a, ha, h⟩
    have hinj : Set.InjOn r {a | a < ω_ 1 ∧ ¬ Turn1 a} := by
      rintro b ⟨hb, hb'⟩ d ⟨hd, hd'⟩ e
      have hm : max b d < ω_ 1 := max_lt hb hd
      have := hX (max b d + 1) (succ_lt_omega1 hm)
        ⟨b, (le_max_left b d).trans_lt (lt_add_one _)⟩
        ⟨d, (le_max_right b d).trans_lt (lt_add_one _)⟩ hb' hd' e
      exact congrArg Subtype.val this
    have h1 : {a | a < ω_ 1 ∧ ¬ Turn1 a}.Countable :=
      Set.MapsTo.countable_of_injOn (Set.mapsTo_univ r _) hinj Set.countable_univ
    have h2 : {a | a < ω_ 1 ∧ Turn1 a}.Countable := by
      refine Set.MapsTo.countable_of_injOn (f := fun a => a + 1)
        (t := {a | a < ω_ 1 ∧ ¬ Turn1 a}) ?_ ?_ h1
      · rintro a ⟨ha, ht⟩
        exact ⟨succ_lt_omega1 ha, turn1_succ ht⟩
      · intro a _ b _ h
        have h' : a + 1 = b + 1 := h
        rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one] at h'
        exact Order.succ_injective h'
    refine unc ((h1.union h2).mono fun a ha => ?_)
    by_cases ht : Turn1 a
    · exact Or.inr ⟨ha, ht⟩
    · exact Or.inl ⟨ha, ht⟩
  · obtain ⟨j, hj⟩ := Set.countable_iff_exists_injOn.1 (cou hα)
    obtain ⟨r, h1, h2⟩ := play s fun a _ => j a
    refine ⟨r, h1, fun a ha b b' hb hb' e => ?_⟩
    have e' : r b.1 = r b'.1 := e
    rw [h2 _ hb, h2 _ hb'] at e'
    exact Subtype.ext (hj (b.2.le.trans ha) (b'.2.le.trans ha) e')

/-! ### An undetermined payoff -/

lemma undet : ∃ X : Pos Bool,
    (∀ a, Order.IsSuccLimit a → ∀ r, (∀ b < a, X b (seg r b)) → X a (seg r a)) ∧
      (∀ r, Out X r ↔ ¬ X (ω + 1) (seg r (ω + 1))) ∧ ¬ Win1 X ∧ ¬ Win2 X := by
  have hcard : Cardinal.mk ((List Bool → Bool) ⊕ (List Bool → Bool)) ≤ Cardinal.continuum := by
    simp
  obtain ⟨f, hf1, hf2⟩ := diag hcard
    (Sum.elim (fun s => Con 0 s) (fun s => Con 1 s))
    (by rintro (s | s); exacts [card_con 0 (by omega) s, card_con 1 (by omega) s]) ⊥ (by
      intro x
      refine (Set.countable_singleton x).mono fun y hy => ?_
      exact hy)
  have hne : ∀ i j, i ≠ j → f i ≠ f j := fun i j hij h => hf2 i j hij h
  let A : Set (ℕ → Bool) := Set.range fun s => f (Sum.inr s)
  let X : Pos Bool := fun a h => ∀ h0 : ω < a, (fun n : ℕ => h ⟨n, (natCast_lt_omega0 n).trans h0⟩) ∉ A
  have hω : ω + 1 < ω_ 1 := succ_lt_omega1 omega0_lt_omega_one
  have hX : ∀ r a, ω < a → (X a (seg r a) ↔ (fun n : ℕ => r n) ∉ A) := fun r a ha =>
    ⟨fun h => h ha, fun h _ => h⟩
  have hout : ∀ r, Out X r ↔ (fun n : ℕ => r n) ∈ A := by
    intro r
    constructor
    · rintro ⟨a, ha, h⟩
      by_cases h0 : ω < a
      · rw [hX r a h0] at h; exact not_not.1 h
      · exact absurd (fun h1 => absurd h1 h0) h
    · intro h
      exact ⟨ω + 1, hω, by rw [hX r _ (lt_add_one _)]; exact not_not.2 h⟩
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro a ha r h h0
    have h1 : ω + 1 < a := by
      have := ha.succ_lt h0
      rwa [Order.succ_eq_add_one] at this
    exact (hX r _ (lt_add_one _)).1 (h _ h1)
  · intro r
    rw [hout, hX r _ (lt_add_one _), not_not]
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr, hrn⟩ := exists_long s _ Turn1 0 turn1_nat (hf1 (Sum.inl (short s)))
    obtain ⟨t, ht⟩ := (hout r).1 (hs r fun a _ ha => hr a ha)
    refine hne (Sum.inr t) (Sum.inl (short s)) (by simp) (ht.trans (funext hrn))
  · rintro ⟨s, hs⟩
    obtain ⟨r, hr, hrn⟩ := exists_long s _ (fun a => ¬ Turn1 a) 1
      (fun n => by rw [turn1_nat]; omega) (hf1 (Sum.inr (short s)))
    exact hs r (fun a _ ha => hr a ha) ((hout r).2 ⟨short s, (funext hrn).symm⟩)

end OMA.P446316

open OMA.P446316 in
theorem OMA.solution : type_of% @OMA.S_mo_446316.main :=
  ⟨fun _ _ X => ⟨⟨clock_of_win X, fun ⟨_, _, _, h⟩ => win_of_clock X h⟩,
    fun _ _ h r c => clopen X h r c⟩, no_bound, undet⟩
