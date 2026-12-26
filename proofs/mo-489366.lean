import OMAStatements.S_mo_489366

open OMA.S_mo_489366

namespace P489366

open FirstOrder Cardinal Ordinal

theorem mem_level {B : Set ZFSet.{0}} {a : Ordinal.{0}} {x : ZFSet.{0}} :
    x ∈ Level B a ↔ x ∈ B ∨ ∃ b, ∃ _ : b < a, x ∈ Def (Level B b) := by
  rw [Level]
  rfl

theorem level_mono {B : Set ZFSet.{0}} {a b : Ordinal.{0}} (hab : a ≤ b) :
    Level B a ⊆ Level B b := by
  intro x hx
  rw [mem_level] at hx ⊢
  rcases hx with h | ⟨c, hc, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨c, lt_of_lt_of_le hc hab, h⟩

theorem lr_trans {x y : ZFSet.{0}} (hx : x ∈ LR) (hy : y ∈ x) : y ∈ LR := by
  obtain ⟨a, ha⟩ := hx
  rw [mem_level] at ha
  rcases ha with h | ⟨b, hb, n, φ, p, h⟩
  · exact ⟨a, mem_level.2 (Or.inl ((ZFSet.isTransitive_vonNeumann _).subset_of_mem h hy))⟩
  · obtain ⟨h1, -⟩ := (h y).1 hy
    exact ⟨b, h1⟩

theorem empty_mem_lr : (∅ : ZFSet.{0}) ∈ LR := by
  refine ⟨0, mem_level.2 (Or.inl ?_)⟩
  show ∅ ∈ ZFSet.vonNeumann (ω + 1)
  rw [ZFSet.vonNeumann_add_one, ZFSet.mem_powerset]
  exact ZFSet.empty_subset _

/-! Hereditarily countable sets -/

theorem hc_pair {x y : ZFSet.{0}} (hx : HereditarilyCountable x) (hy : HereditarilyCountable y) :
    HereditarilyCountable {x, y} := by
  obtain ⟨s, hs, hxs, hsc⟩ := hx
  obtain ⟨t, ht, hyt, htc⟩ := hy
  refine ⟨insert {x, y} (s ∪ t), ?_, ZFSet.mem_insert _ _, ?_⟩
  · intro z hz w hw
    rw [ZFSet.mem_insert_iff] at hz ⊢
    right
    rcases hz with rfl | hz
    · rw [ZFSet.mem_pair] at hw
      rw [ZFSet.mem_union]
      rcases hw with rfl | rfl
      · exact Or.inl hxs
      · exact Or.inr hyt
    · rw [ZFSet.mem_union] at hz ⊢
      rcases hz with hz | hz
      · exact Or.inl (hs z hz hw)
      · exact Or.inr (ht z hz hw)
  · refine ((hsc.union htc).insert {x, y}).mono ?_
    intro z hz
    have hz' : z ∈ insert {x, y} (s ∪ t) := hz
    rw [ZFSet.mem_insert_iff, ZFSet.mem_union] at hz'
    exact hz'

theorem countable_Iio {a : Ordinal.{0}} (ha : a < ω_ 1) : (Set.Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at ha
  rw [← Cardinal.succ_aleph0] at ha
  exact Order.lt_succ_iff.1 ha

theorem succ_lt {a : Ordinal.{0}} (ha : a < ω_ 1) : a + 1 < ω_ 1 := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, ← Cardinal.succ_aleph0, Order.lt_succ_iff] at ha ⊢
  rw [Ordinal.card_add_one]
  exact Cardinal.add_le_aleph0.2 ⟨ha, Cardinal.one_le_aleph0⟩

theorem hc_ordinal {a : Ordinal.{0}} (ha : a < ω_ 1) : HereditarilyCountable a.toZFSet := by
  refine ⟨(a + 1).toZFSet, (ZFSet.isOrdinal_toZFSet _).isTransitive, ?_, ?_⟩
  · exact Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one a)
  · refine ((countable_Iio (succ_lt ha)).image Ordinal.toZFSet).mono ?_
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hz
    exact ⟨b, hb, rfl⟩

theorem hc_ordinal_pair {a b : Ordinal.{0}} (ha : a < ω_ 1) (hb : b < ω_ 1) :
    HereditarilyCountable (ZFSet.pair a.toZFSet b.toZFSet) := by
  have h1 := hc_ordinal ha
  have h2 := hc_ordinal hb
  have h3 := hc_pair h1 h1
  rw [ZFSet.pair_eq_singleton] at h3
  exact hc_pair h3 (hc_pair h1 h2)

abbrev Code : Type := (ℕ → ℕ → Prop) × ℕ

def Codes (c : Code) (x : ZFSet.{0}) : Prop :=
  ∃ f : ℕ → ZFSet.{0}, (∀ i, ∀ y ∈ f i, ∃ j, f j = y) ∧ (∀ i j, c.1 i j ↔ f i ∈ f j) ∧ f c.2 = x

theorem codes_unique {c : Code} {x y : ZFSet.{0}} (hx : Codes c x) (hy : Codes c y) : x = y := by
  obtain ⟨f, f1, f2, f3⟩ := hx
  obtain ⟨g, g1, g2, g3⟩ := hy
  have key : ∀ z : ZFSet.{0}, ∀ i, f i = z → g i = z := by
    intro z
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      intro i hi
      ext w
      constructor
      · intro hw
        obtain ⟨j, rfl⟩ := g1 i w hw
        have h1 := (f2 j i).1 ((g2 j i).2 hw)
        rw [hi] at h1
        rw [ih _ h1 j rfl]
        exact h1
      · intro hw
        rw [← hi] at hw
        obtain ⟨j, rfl⟩ := f1 i w hw
        have h1 := (g2 j i).1 ((f2 j i).2 hw)
        rw [← ih _ (hi ▸ hw) j rfl]
        exact h1
  rw [← f3, ← g3]
  exact (key _ _ rfl).symm

theorem exists_code {x : ZFSet.{0}} (hx : HereditarilyCountable x) : ∃ c, Codes c x := by
  obtain ⟨t, ht, hxt, hc⟩ := hx
  obtain ⟨f, hf⟩ := hc.exists_eq_range ⟨x, hxt⟩
  have hf' : ∀ y, y ∈ t ↔ ∃ i, f i = y := fun y => by
    have := Set.ext_iff.1 hf y
    simpa using this
  obtain ⟨n, hn⟩ := (hf' x).1 hxt
  exact ⟨(fun i j => f i ∈ f j, n), f,
    fun i y hy => (hf' y).1 (ht _ ((hf' _).2 ⟨i, rfl⟩) hy), fun _ _ => Iff.rfl, hn⟩

open Classical in
noncomputable def dec (c : Code) : ZFSet.{0} := if h : ∃ x, Codes c x then h.choose else ∅

theorem exists_dec {x : ZFSet.{0}} (hx : HereditarilyCountable x) : ∃ c, dec c = x := by
  obtain ⟨c, hc⟩ := exists_code hx
  refine ⟨c, ?_⟩
  have h : ∃ x, Codes c x := ⟨x, hc⟩
  unfold dec
  rw [dif_pos h]
  exact codes_unique h.choose_spec hc

/-! Counting -/

abbrev K : Type := Σ m : ℕ, Σ n : ℕ, setLang.Formula (Fin (m + 1) ⊕ Fin n) × (Fin m → Code)

instance (n : ℕ) : Countable (MemSymb n) := by
  refine ⟨⟨fun _ => 0, ?_⟩⟩
  rintro ⟨⟩ ⟨⟩ -
  rfl

instance : Countable (Σ l, setLang.Functions l) :=
  ⟨⟨fun x => Empty.elim x.2, fun x => Empty.elim x.2⟩⟩

instance : Countable (Σ l, setLang.Relations l) :=
  inferInstanceAs (Countable (Σ l, MemSymb l))

instance : Countable setLang.Symbols :=
  inferInstanceAs (Countable ((Σ l, setLang.Functions l) ⊕ (Σ l, setLang.Relations l)))

theorem mk_code : #Code ≤ 𝔠 := by
  have : #Code = 𝔠 := by simp [Code]
  exact this.le

theorem mk_K : #K ≤ 𝔠 := by
  have h1 : ∀ m n : ℕ, #(setLang.Formula (Fin (m + 1) ⊕ Fin n) × (Fin m → Code)) ≤ 𝔠 := by
    intro m n
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    refine Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum
      (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum) ?_
    rw [← Cardinal.power_def, Cardinal.mk_fin]
    refine (Cardinal.power_le_power_right mk_code).trans ?_
    exact Cardinal.power_nat_le Cardinal.aleph0_le_continuum
  have h2 : ∀ (F : ℕ → Type), (∀ n, #(F n) ≤ 𝔠) → #(Σ n, F n) ≤ 𝔠 := by
    intro F hF
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ => 𝔠) hF).trans ?_
    rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    exact Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum le_rfl
  exact h2 _ fun m => h2 _ fun n => h1 m n

/-- The hereditarily countable part of a set in `L(ℝ)`. -/
theorem traces (hs : SharpOfReals) : ∃ Φ : K → Set ZFSet.{0},
    ∀ g ∈ LR, ∃ k, ∀ z, HereditarilyCountable z → (z ∈ g ↔ z ∈ Φ k) := by
  obtain ⟨I, -, hind, hgen⟩ := hs
  let Good : ∀ n : ℕ, (Fin n → LR) → Prop := fun n i =>
    ∃ a : Fin n → Ordinal.{0}, StrictMono a ∧ ∀ k, a k ∈ I ∧ (i k).1 = (a k).toZFSet
  have h0 : ∀ n : ℕ, ∃ i0 : Fin n → LR, ∀ i, Good n i → Good n i0 := by
    intro n
    by_cases h : ∃ i, Good n i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun _ _ => hi⟩
    · exact ⟨fun _ => ⟨∅, empty_mem_lr⟩, fun i hi => absurd ⟨i, hi⟩ h⟩
  choose i0 hi0 using h0
  refine ⟨fun k => {z | ∃ (hz : z ∈ LR) (hp : ∀ l, dec (k.2.2.2 l) ∈ LR),
    k.2.2.1.Realize (Sum.elim (Fin.cons ⟨z, hz⟩ (fun l => ⟨dec (k.2.2.2 l), hp l⟩) :
      Fin (k.1 + 1) → LR) (i0 k.2.1))}, ?_⟩
  intro g hg
  obtain ⟨m, n, φ, p, i, a, hp, ha, hai, h⟩ := hgen g hg
  choose c hc using fun k => exists_dec (hp k)
  have hcp : ∀ l, dec (c l) ∈ LR := fun l => by rw [hc l]; exact (p l).2
  have hpe : (fun l => (⟨dec (c l), hcp l⟩ : LR)) = p := by
    funext l
    exact Subtype.ext (hc l)
  obtain ⟨b, hb, hbi⟩ := hi0 n i ⟨a, ha, hai⟩
  refine ⟨⟨m, n, φ, c⟩, ?_⟩
  intro z hz
  have key : ∀ hzL : z ∈ LR, (z ∈ g ↔ φ.Realize (Sum.elim (Fin.cons ⟨z, hzL⟩
      (fun l => (⟨dec (c l), hcp l⟩ : LR)) : Fin (m + 1) → LR) (i0 n))) := by
    intro hzL
    rw [hpe]
    refine (h ⟨z, hzL⟩).trans ?_
    refine hind (m + 1) n φ (Fin.cons ⟨z, hzL⟩ p) i (i0 n) a b ?_ ha hai hb hbi
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact hz
    · exact hp l
  constructor
  · intro hzg
    exact ⟨lr_trans hg hzg, hcp, (key _).1 hzg⟩
  · rintro ⟨h1, h2, h3⟩
    exact (key h1).2 h3

theorem uncountable_univ : ¬ (Set.Iio (ω_ 1 : Ordinal.{0})).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0,
    not_le, Ordinal.card_omega]
  exact Cardinal.aleph0_lt_aleph_one

theorem evade (hs : SharpOfReals) (hch : (𝔠 : Cardinal.{0}) ≤ ℵ₁) :
    ∃ f : Set.Iio (ω_ 1 : Ordinal.{0}) → Ordinal.{0}, (∀ a, f a < ω_ 1) ∧
      ∀ g ∈ LR, IsFun g → ∃ b, ∀ a ∈ Agree f g, a ≤ b := by
  obtain ⟨Φ, hΦ⟩ := traces hs
  have hK : Nonempty (K ↪ Set.Iio (ω_ 1 : Ordinal.{0})) := by
    rw [← Cardinal.lift_mk_le', Cardinal.mk_Iio_ordinal]
    have h1 : (ω_ 1 : Ordinal.{0}).card = ℵ₁ := by
      rw [← Cardinal.ord_aleph, Cardinal.card_ord]
    rw [h1, Cardinal.lift_lift]
    exact Cardinal.lift_le.2 (mk_K.trans hch)
  obtain ⟨e⟩ := hK
  -- values to be avoided
  let Bad : Set.Iio (ω_ 1 : Ordinal.{0}) → Set Ordinal.{0} := fun a =>
    {b | b < ω_ 1 ∧ ∃ k : K, e k < a ∧ (∀ c < ω_ 1,
      ZFSet.pair a.1.toZFSet c.toZFSet ∈ Φ k → c = b) ∧
        ZFSet.pair a.1.toZFSet b.toZFSet ∈ Φ k}
  have hbad : ∀ a, (Bad a).Countable := by
    intro a
    have h1 : {k : K | e k < a}.Countable := by
      have h2 := (countable_Iio a.2)
      have h3 : ((fun k : K => (e k).1) ⁻¹' (Set.Iio a.1)).Countable :=
        h2.preimage_of_injOn (fun x _ y _ hxy => e.injective (Subtype.ext hxy))
      exact h3
    have h4 : Bad a ⊆ ⋃ k ∈ {k : K | e k < a}, {b | b < ω_ 1 ∧ (∀ c < ω_ 1,
        ZFSet.pair a.1.toZFSet c.toZFSet ∈ Φ k → c = b)
          ∧ ZFSet.pair a.1.toZFSet b.toZFSet ∈ Φ k} := by
      rintro b ⟨hb, k, hk, h5⟩
      simp only [Set.mem_iUnion]
      exact ⟨k, hk, hb, h5⟩
    refine (h1.biUnion fun k _ => ?_).mono h4
    refine Set.Subsingleton.countable ?_
    rintro b ⟨hb, h5, h6⟩ b' ⟨hb', h5', h6'⟩
    exact h5' b hb h6
  have hf : ∀ a, ∃ b < (ω_ 1 : Ordinal.{0}), b ∉ Bad a := by
    intro a
    by_contra hcon
    push Not at hcon
    exact uncountable_univ ((hbad a).mono fun b hb => hcon b hb)
  choose f hf1 hf2 using hf
  refine ⟨f, hf1, ?_⟩
  intro g hg hfun
  obtain ⟨k, hk⟩ := hΦ g hg
  refine ⟨e k, ?_⟩
  intro a ha
  by_contra hlt
  push Not at hlt
  refine hf2 a ⟨hf1 a, k, hlt, ?_, ?_⟩
  · intro c hc h1
    have h2 := (hk _ (hc_ordinal_pair a.2 hc)).2 h1
    exact Ordinal.toZFSet_injective (hfun _ _ _ h2 ha)
  · exact (hk _ (hc_ordinal_pair a.2 (hf1 a))).1 ha

theorem club_Ioi (b : Set.Iio (ω_ 1 : Ordinal.{0})) : IsClub (Set.Ioi b) := by
  constructor
  · intro d hd hne _ x hx
    obtain ⟨y, hy⟩ := hne
    exact lt_of_lt_of_le (hd hy) (hx.1 hy)
  · intro a
    have h : max a.1 b.1 < ω_ 1 := max_lt a.2 b.2
    refine ⟨⟨max a.1 b.1 + 1, succ_lt h⟩, ?_, ?_⟩
    · show b.1 < max a.1 b.1 + 1
      exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    · show a.1 ≤ max a.1 b.1 + 1
      exact (le_max_left _ _).trans (lt_add_one _).le

theorem not_covering (hs : SharpOfReals) (hch : (𝔠 : Cardinal.{0}) ≤ ℵ₁) : ¬ LRCovering := by
  intro hcov
  obtain ⟨f, hf, h⟩ := evade hs hch
  haveI : Nonempty (Set.Iio (ω_ 1 : Ordinal.{0})) := ⟨⟨0, Ordinal.omega_pos 1⟩⟩
  obtain ⟨g, hg, hfun, hst⟩ := hcov Set.univ IsStationary.univ f
    (fun a _ => (hf a).trans (Ordinal.omega_strictMono one_lt_two))
  obtain ⟨b, hb⟩ := h g hg hfun
  obtain ⟨a, ⟨-, ha⟩, hab⟩ := hst (club_Ioi b)
  exact absurd (lt_of_lt_of_le hab (hb a ha)) (lt_irrefl _)

theorem nat_lt (n : ℕ) : (n : Ordinal.{0}) < ω_ 1 :=
  (Ordinal.nat_lt_omega0 n).trans Ordinal.omega0_lt_omega_one

theorem diamond_ch (h : Diamond) : (𝔠 : Cardinal.{0}) ≤ ℵ₁ := by
  obtain ⟨A, hA⟩ := h
  let G : Set.Iio (ω_ 1 : Ordinal.{0}) → Set ℕ := fun a => {n | ⟨n, nat_lt n⟩ ∈ A a}
  have hG : Function.Surjective G := by
    intro x
    obtain ⟨a, h1, h2⟩ := hA {b | ∃ n ∈ x, b.1 = (n : ℕ)}
      (club_Ioi ⟨ω, Ordinal.omega0_lt_omega_one⟩)
    refine ⟨a, ?_⟩
    ext n
    have h3 : (⟨n, nat_lt n⟩ : Set.Iio (ω_ 1 : Ordinal.{0})) ∈ Set.Iio a := by
      have h4 : (ω : Ordinal.{0}) < a.1 := h2
      exact (Ordinal.nat_lt_omega0 n).trans h4
    have h5 := Set.ext_iff.1 h1 ⟨n, nat_lt n⟩
    constructor
    · intro hn
      obtain ⟨⟨m, hm, hmn⟩, -⟩ := h5.2 ⟨hn, h3⟩
      have : n = m := by
        have h7 : (n : Ordinal.{0}) = (m : ℕ) := hmn
        exact_mod_cast h7
      rw [this]
      exact hm
    · intro hn
      exact (h5.1 ⟨⟨n, hn, rfl⟩, h3⟩).1
  have h6 := Cardinal.lift_mk_le'.2 ⟨Function.Embedding.ofSurjective G hG⟩
  have h1 : (ω_ 1 : Ordinal.{0}).card = ℵ₁ := by
    rw [← Cardinal.ord_aleph, Cardinal.card_ord]
  rw [Cardinal.mk_Iio_ordinal, h1, Cardinal.lift_lift, Cardinal.lift_le, Cardinal.mk_set,
    Cardinal.mk_nat, Cardinal.two_power_aleph0] at h6
  exact h6

end P489366

open P489366 Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_489366.main := by
  intro hs
  refine ⟨?_, fun h => evade hs h.le, fun h => not_covering hs (diamond_ch h)⟩
  intro hcov
  by_contra hlt
  push Not at hlt
  refine not_covering hs ?_ hcov
  have h1 : (ℵ_ 2 : Cardinal.{0}) = Order.succ ℵ₁ := by
    rw [← Cardinal.aleph_succ, Ordinal.succ_one]
  rw [h1] at hlt
  exact Order.lt_succ_iff.1 hlt
