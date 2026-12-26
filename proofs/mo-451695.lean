import OMAStatements.S_mo_451695

open OMA.S_mo_451695

namespace P451695

open FirstOrder Cardinal Ordinal

theorem mem_L {a : Ordinal.{0}} {x : ZFSet.{0}} : x ∈ L a ↔ ∃ b, ∃ _ : b < a, x ∈ Def (L b) := by
  rw [L]
  rfl

theorem L_mono {a b : Ordinal.{0}} (hab : a ≤ b) : L a ⊆ L b := by
  intro x hx
  rw [mem_L] at hx ⊢
  obtain ⟨c, hc, h⟩ := hx
  exact ⟨c, lt_of_lt_of_le hc hab, h⟩

theorem mem_Refl {a x : Ordinal.{0}} : a ∈ Refl x ↔ ∀ y, ∀ _ : y < x, Reflects a (Refl y) := by
  rw [Refl]
  rfl

theorem Refl_anti {x y : Ordinal.{0}} (h : x ≤ y) : Refl y ⊆ Refl x := by
  intro a ha
  rw [mem_Refl] at ha ⊢
  exact fun z hz => ha z (lt_of_lt_of_le hz h)

theorem Reflects.mono {a : Ordinal.{0}} {C D : Set Ordinal.{0}} (h : Reflects a C) (hCD : C ⊆ D) :
    Reflects a D := by
  intro n φ p hp
  obtain ⟨b, hb, hba, hbp⟩ := h n φ p hp
  exact ⟨b, hCD hb, hba, hbp⟩

theorem mem_Refl_succ {a x : Ordinal.{0}} : a ∈ Refl (x + 1) ↔ Reflects a (Refl x) := by
  rw [mem_Refl]
  constructor
  · intro h
    exact h x (lt_add_one x)
  · intro h y hy
    exact Reflects.mono h (Refl_anti (Order.lt_add_one_iff.1 hy))

theorem Refl_zero : Refl 0 = Set.univ := by
  ext a
  rw [mem_Refl]
  simp only [Set.mem_univ, iff_true]
  intro y hy
  exact absurd hy (not_lt.2 zero_le)

theorem exists_lt {a : Ordinal.{0}} {C : Set Ordinal.{0}} (h : Reflects a C) : ∃ b ∈ C, b < a := by
  obtain ⟨b, hb, hba, -⟩ := h 0 ⊤ Fin.elim0 ⟨fun k => k.elim0, fun V => by
    letI := soStr (L a) V
    exact FirstOrder.Language.Formula.realize_top.2 trivial⟩
  exact ⟨b, hb, hba⟩

theorem le_of_mem_Refl (x a : Ordinal.{0}) (h : a ∈ Refl x) : x ≤ a := by
  induction a using WellFoundedLT.induction generalizing x with
  | _ a ih =>
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb, hba⟩ := exists_lt (mem_Refl.1 h a hlt)
    exact absurd (ih b hba a hb) (not_le.2 hba)

theorem exact_level (x y a : Ordinal.{0}) (h : a ∈ Refl x) (hy : y < x) :
    Reflects a (Refl y \ Refl (y + 1)) := by
  intro n φ p hp
  obtain ⟨b0, hb0, hba0, hbp0⟩ := mem_Refl.1 h y hy n φ p hp
  have hne : {b | b ∈ Refl y ∧ Holds b φ p}.Nonempty := ⟨b0, hb0, hbp0⟩
  have hmin := csInf_mem hne
  refine ⟨sInf {b | b ∈ Refl y ∧ Holds b φ p}, ⟨hmin.1, ?_⟩,
    lt_of_le_of_lt (csInf_le' ⟨hb0, hbp0⟩) hba0, hmin.2⟩
  intro hmem
  obtain ⟨c, hc, hcl, hcp⟩ := mem_Refl_succ.1 hmem n φ p hmin.2
  exact absurd (csInf_le' (s := {b | b ∈ Refl y ∧ Holds b φ p}) ⟨hc, hcp⟩) (not_le.2 hcl)

/-! Countability -/

instance (n : ℕ) : Countable (MemSymb n) := by
  refine ⟨⟨fun _ => 0, ?_⟩⟩
  rintro ⟨⟩ ⟨⟩ -
  rfl

instance : Countable (Σ l, setLang.Functions l) :=
  ⟨⟨fun x => Empty.elim x.2, fun x => Empty.elim x.2⟩⟩

instance : Countable (Σ l, setLang.Relations l) :=
  inferInstanceAs (Countable (Σ l : ℕ, MemSymb l))

instance : Countable setLang.Symbols :=
  inferInstanceAs (Countable ((Σ l, setLang.Functions l) ⊕ (Σ l, setLang.Relations l)))

instance (n : ℕ) : Countable (SOSymb n) := by
  refine ⟨⟨fun s => match s with
    | .mem => 0
    | .var i _ => i + 1, ?_⟩⟩
  intro s t h
  cases s <;> cases t <;> simp_all

instance : Countable (Σ l, soLang.Functions l) :=
  ⟨⟨fun x => Empty.elim x.2, fun x => Empty.elim x.2⟩⟩

instance : Countable (Σ l, soLang.Relations l) :=
  inferInstanceAs (Countable (Σ l : ℕ, SOSymb l))

instance : Countable soLang.Symbols :=
  inferInstanceAs (Countable ((Σ l, soLang.Functions l) ⊕ (Σ l, soLang.Relations l)))

theorem countable_Iio {a : Ordinal.{0}} (ha : a < ω_ 1) : (Set.Iio a).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at ha
  rw [← Cardinal.succ_aleph0] at ha
  exact Order.lt_succ_iff.1 ha

theorem succ_lt {a : Ordinal.{0}} (ha : a < ω_ 1) : a + 1 < ω_ 1 := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, ← Cardinal.succ_aleph0, Order.lt_succ_iff] at ha ⊢
  rw [Ordinal.card_add_one]
  exact Cardinal.add_le_aleph0.2 ⟨ha, Cardinal.one_le_aleph0⟩

theorem countable_Def {X : Set ZFSet.{0}} (hX : X.Countable) : (Def X).Countable := by
  haveI : Countable X := hX.to_subtype
  let T := Σ n : ℕ, setLang.Formula (Fin (n + 1)) × (Fin n → X)
  have h : ∀ x : Def X, ∃ t : T, ∀ y, y ∈ x.1 ↔ ∃ h : y ∈ X,
      t.2.1.Realize (Fin.cons ⟨y, h⟩ t.2.2 : Fin (t.1 + 1) → X) := by
    rintro ⟨x, n, φ, p, h⟩
    exact ⟨⟨n, φ, p⟩, h⟩
  choose t ht using h
  have hinj : Function.Injective t := by
    intro x y hxy
    refine Subtype.ext (ZFSet.ext fun z => ?_)
    rw [ht x, ht y, hxy]
  exact hinj.countable

theorem countable_L (a : Ordinal.{0}) (ha : a < ω_ 1) : (L a).Countable := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    have h : L a ⊆ ⋃ b ∈ Set.Iio a, Def (L b) := by
      intro x hx
      obtain ⟨b, hb, h⟩ := mem_L.1 hx
      simp only [Set.mem_iUnion]
      exact ⟨b, hb, h⟩
    exact ((countable_Iio ha).biUnion fun b hb => countable_Def (ih b hb (hb.trans ha))).mono h

/-! Closure points -/

theorem club_closure (G : Ordinal.{0} → Ordinal.{0}) (hG : ∀ b < ω_ 1, G b < ω_ 1) :
    IsClub {a : Set.Iio (ω_ 1 : Ordinal.{0}) | 0 < a.1 ∧ ∀ b < a.1, G b < a.1} := by
  constructor
  · intro d hd hne _ x hx
    obtain ⟨y0, hy0⟩ := hne
    refine ⟨lt_of_lt_of_le (hd hy0).1 (hx.1 hy0), ?_⟩
    intro b hb
    have h1 : ∃ y ∈ d, b < y.1 := by
      by_contra hcon
      push Not at hcon
      have h2 : x ≤ ⟨b, hb.trans x.2⟩ := hx.2 fun y hy => hcon y hy
      exact absurd (lt_of_lt_of_le hb h2) (lt_irrefl _)
    obtain ⟨y, hy, hby⟩ := h1
    exact lt_of_lt_of_le ((hd hy).2 b hby) (hx.1 hy)
  · intro a
    let H : Ordinal.{0} → Ordinal.{0} := fun c => max c (⨆ b : Set.Iio c, G b.1) + 1
    have hH : ∀ c < ω_ 1, H c < ω_ 1 := by
      intro c hc
      haveI : Countable (Set.Iio c) := (countable_Iio hc).to_subtype
      exact succ_lt (max_lt hc (Ordinal.iSup_lt_omega_one fun b => hG _ (b.2.trans hc)))
    let s : ℕ → Ordinal.{0} := fun n => H^[n] a.1
    have hs : ∀ n, s n < ω_ 1 := by
      intro n
      induction n with
      | zero => exact a.2
      | succ n ih =>
        show H^[n + 1] a.1 < _
        rw [Function.iterate_succ_apply']
        exact hH _ ih
    have hsup : ⨆ n, s n < ω_ 1 := Ordinal.iSup_lt_omega_one hs
    have hpos : 0 < ⨆ n, s n := by
      refine lt_of_lt_of_le ?_ (Ordinal.le_iSup s 1)
      show 0 < max a.1 _ + 1
      exact lt_of_le_of_lt zero_le (lt_add_one _)
    refine ⟨⟨⨆ n, s n, hsup⟩, ⟨hpos, ?_⟩, ?_⟩
    · intro b hb
      obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).1 hb
      have h1 : G b ≤ ⨆ b : Set.Iio (s n), G b.1 :=
        Ordinal.le_iSup (fun b : Set.Iio (s n) => G b.1) ⟨b, hn⟩
      have h2 : G b < s (n + 1) := by
        show _ < H^[n + 1] a.1
        rw [Function.iterate_succ_apply']
        exact lt_of_le_of_lt (h1.trans (le_max_right _ _)) (lt_add_one _)
      exact lt_of_lt_of_le h2 (Ordinal.le_iSup s (n + 1))
    · exact Ordinal.le_iSup s 0

/-- The indices of the least witnesses that are looked at in stage `b`. -/
abbrev T (b : Ordinal.{0}) : Type 1 :=
  Set.Iio (b + 1) × (Σ n : ℕ, soLang.Formula (Fin n) × (Fin n → L b))

/-- The least witness. -/
noncomputable def wit (X : Ordinal.{0} → Set Ordinal.{0}) (b : Ordinal.{0}) (t : T b) :
    Ordinal.{0} :=
  sInf {c | c ∈ X t.1.1 ∧ Holds c t.2.2.1 (fun k => (t.2.2.2 k).1)}

open Classical in
noncomputable def G (X : Ordinal.{0} → Set Ordinal.{0}) (b : Ordinal.{0}) : Ordinal.{0} :=
  max (b + 1) (⨆ t : T b, if wit X b t < ω_ 1 then wit X b t else 0)

theorem countable_T {b : Ordinal.{0}} (hb : b < ω_ 1) : Countable (T b) := by
  haveI : Countable (Set.Iio (b + 1)) := (countable_Iio (succ_lt hb)).to_subtype
  haveI : Countable (L b) := (countable_L b hb).to_subtype
  infer_instance

theorem G_lt (X : Ordinal.{0} → Set Ordinal.{0}) (b : Ordinal.{0}) (hb : b < ω_ 1) :
    G X b < ω_ 1 := by
  haveI := countable_T hb
  refine max_lt (succ_lt hb) (Ordinal.iSup_lt_omega_one fun t => ?_)
  split_ifs with h
  · exact h
  · exact Ordinal.omega_pos 1

theorem reflects_of_closed (X : Ordinal.{0} → Set Ordinal.{0}) {a : Ordinal.{0}} (ha : a < ω_ 1)
    (hcl : ∀ b < a, G X b < a) {x : Ordinal.{0}} (hx : x < a) (hax : a ∈ X x) :
    Reflects a (X x) := by
  intro n φ p hp
  have hsucc : ∀ b < a, b + 1 < a := fun b hb => lt_of_le_of_lt (le_max_left _ _) (hcl b hb)
  have h1 : ∀ k, ∃ b < a, p k ∈ L b := by
    intro k
    obtain ⟨h, -⟩ := hp
    obtain ⟨b, hb, h2⟩ := mem_L.1 (h k)
    exact ⟨b + 1, hsucc b hb, mem_L.2 ⟨b, lt_add_one b, h2⟩⟩
  choose f hf1 hf2 using h1
  have hc : max x (Finset.univ.sup f) < a :=
    max_lt hx ((Finset.sup_lt_iff (lt_of_le_of_lt zero_le hx)).2 fun k _ => hf1 k)
  obtain ⟨c, hcdef⟩ : ∃ c, c = max x (Finset.univ.sup f) := ⟨_, rfl⟩
  rw [← hcdef] at hc
  have hpc : ∀ k, p k ∈ L c := fun k =>
    L_mono ((Finset.le_sup (f := f) (Finset.mem_univ k)).trans (hcdef ▸ le_max_right _ _)) (hf2 k)
  have hxc : x < c + 1 := lt_of_le_of_lt (hcdef ▸ le_max_left _ _) (lt_add_one c)
  let t : T c := (⟨x, hxc⟩, ⟨n, φ, fun k => ⟨p k, hpc k⟩⟩)
  have hmem : a ∈ {d | d ∈ X x ∧ Holds d φ p} := ⟨hax, hp⟩
  have hw := csInf_mem (s := {d | d ∈ X x ∧ Holds d φ p}) ⟨a, hmem⟩
  have hwle : wit X c t ≤ a := csInf_le' hmem
  haveI := countable_T (hc.trans ha)
  have hwG : wit X c t ≤ G X c := by
    have h3 := Ordinal.le_iSup (fun t : T c => if wit X c t < ω_ 1 then wit X c t else 0) t
    simp only [if_pos (lt_of_le_of_lt hwle ha)] at h3
    exact h3.trans (le_max_right _ _)
  exact ⟨wit X c t, hw.1, lt_of_le_of_lt hwG (hcl c hc), hw.2⟩

theorem diag {a : Ordinal.{0}} (ha : a < ω_ 1) (hcl : ∀ b < a, G Refl b < a) :
    ∀ x ≤ a, a ∈ Refl x := by
  intro x
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    intro hx
    rw [mem_Refl]
    intro y hy
    have hya := lt_of_lt_of_le hy hx
    exact reflects_of_closed Refl ha hcl hya (ih y hy hya.le)

end P451695

open P451695 Ordinal in
theorem OMA.solution : type_of% @OMA.S_mo_451695.main := by
  refine ⟨?_, fun x a => mem_Refl_succ, le_of_mem_Refl, ?_, exact_level, ?_⟩
  · intro a
    have h := mem_Refl_succ (a := a) (x := 0)
    rw [zero_add, Refl_zero] at h
    exact h
  · exact ⟨_, club_closure (G Refl) (G_lt Refl), fun a ha => diag a.2 ha.2 a.1 le_rfl⟩
  · intro D
    exact ⟨_, club_closure (G fun _ => D) (G_lt _), fun a ha haD =>
      reflects_of_closed (fun _ => D) a.2 ha.2 ha.1 haD⟩
