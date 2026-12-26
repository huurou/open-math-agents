import OMAStatements.S_mo_140551

namespace OMA.P_mo_140551

open Cardinal Ordinal OMA.S_mo_140551

universe u

section trees
variable {T : Type u} {r : T → T → Prop} (h : Tree r)
include h

lemma ht_lt {a b : T} (hab : r a b) : height h a < height h b := Acc.rank_lt_of_rel (h.wf.apply b) hab

lemma ht_pred (t : T) : ∀ β < height h t, ∃ s, r s t ∧ height h s = β := by
  induction t using h.wf.induction with
  | _ t ih =>
    intro β hβ
    by_contra hc
    push Not at hc
    refine absurd hβ (not_lt.2 ?_)
    rw [height, Acc.rank_eq]
    refine Ordinal.iSup_le fun s => ?_
    rw [Order.succ_le_iff]
    by_contra hs
    rcases (not_lt.1 hs).eq_or_lt with h1 | h1
    · exact hc s.1 s.2 h1.symm
    · obtain ⟨x, hx, hx'⟩ := ih s.1 s.2 β h1
      exact hc x (h.trans _ _ _ hx s.2) hx'

lemma ht_inj {x y t : T} (hx : r x t) (hy : r y t) (e : height h x = height h y) : x = y := by
  rcases h.lin x y t hx hy with h1 | h1 | h1
  · exact absurd e (ht_lt h h1).ne
  · exact h1
  · exact absurd e (ht_lt h h1).ne'

lemma ht_unique (f : T → Ordinal.{u}) (h1 : ∀ s t, r s t → f s < f t) (h2 : ∀ t, ∀ β < f t, ∃ s, r s t ∧ f s = β) (t : T) :
    height h t = f t := by
  induction t using h.wf.induction with
  | _ t ih =>
    rcases lt_trichotomy (height h t) (f t) with h3 | h3 | h3
    · obtain ⟨s, hs, hs'⟩ := h2 t _ h3
      exact absurd ((ih s hs).trans hs') (ht_lt h hs).ne
    · exact h3
    · obtain ⟨s, hs, hs'⟩ := ht_pred h t _ h3
      exact absurd ((ih s hs).symm.trans hs') (h1 s t hs).ne

end trees

section card
variable {κ : Cardinal.{u}}

/-- The ordinal represented by an element of the order type of k. -/
noncomputable def o (a : κ.ord.ToType) : Ordinal.{u} := (ToType.mk.symm a : Set.Iio κ.ord)

lemma o_lt (a : κ.ord.ToType) : o a < κ.ord := (ToType.mk.symm a : Set.Iio κ.ord).2

lemma o_lt_o {a b : κ.ord.ToType} : o a < o b ↔ a < b := by
  unfold o; rw [Subtype.coe_lt_coe]; exact (ToType.mk.symm).lt_iff_lt

lemma o_le_o {a b : κ.ord.ToType} : o a ≤ o b ↔ a ≤ b := by
  unfold o; rw [Subtype.coe_le_coe]; exact (ToType.mk.symm).le_iff_le

lemma o_surj {α : Ordinal.{u}} (h : α < κ.ord) : ∃ a : κ.ord.ToType, o a = α :=
  ⟨ToType.mk ⟨α, h⟩, by unfold o; rw [OrderIso.symm_apply_apply]⟩

lemma o_inj {a b : κ.ord.ToType} (h : o a = o b) : a = b :=
  le_antisymm (o_le_o.1 h.le) (o_le_o.1 h.ge)

lemma succ_lt (hκ : ℵ₀ ≤ κ) {α : Ordinal.{u}} (h : α < κ.ord) : Order.succ α < κ.ord :=
  (Cardinal.isSuccLimit_ord hκ).succ_lt h

lemma nomax (hκ : ℵ₀ ≤ κ) (a : κ.ord.ToType) : ∃ d, a < d := by
  obtain ⟨d, hd⟩ := o_surj (succ_lt hκ (o_lt a))
  exact ⟨d, o_lt_o.1 (hd ▸ Order.lt_succ _)⟩

lemma small_bdd (hκ : ℵ₀ ≤ κ) {S : Set κ.ord.ToType} {a : κ.ord.ToType} (h : ∀ s ∈ S, s ≤ a) : #S < κ := by
  obtain ⟨d, hd⟩ := nomax hκ a
  exact (mk_le_mk_of_subset fun s hs => (h s hs).trans_lt hd).trans_lt (mk_Iio_toType_ord_lt d)

lemma pigeon (hr : κ.IsRegular) {A I : Type u} (hI : #I < κ) {S : Set A} (hS : #S = κ) (g : A → I) :
    ∃ i, #{a | a ∈ S ∧ g a = i} = κ := by
  by_contra hc
  push Not at hc
  have h1 : ∀ i, #{a | a ∈ S ∧ g a = i} < κ := fun i =>
    lt_of_le_of_ne ((mk_le_mk_of_subset fun a ha => ha.1).trans hS.le) (hc i)
  have h2 := (card_iUnion_lt_iff_forall_of_isRegular hr hI).2 h1
  have h3 : S ⊆ ⋃ i, {a | a ∈ S ∧ g a = i} := fun a ha => Set.mem_iUnion.2 ⟨g a, ha, rfl⟩
  exact absurd h2 (not_lt.2 (hS.symm.le.trans (mk_le_mk_of_subset h3)))

lemma singular (hκ : ℵ₀ ≤ κ) (h : ¬ κ.IsRegular) :
    ∃ C : Set κ.ord.ToType, #C < κ ∧ ∀ a, ∃ c ∈ C, a ≤ c := by
  have h1 : κ.ord.cof < κ := by
    by_contra h2; exact h ⟨hκ, not_lt.1 h2⟩
  obtain ⟨C, hC, hC'⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [cof_toType] at hC'
  exact ⟨C, hC' ▸ h1, hC⟩

/-- The tree property fails at singular cardinals. -/
lemma tp_regular (hκ : ℵ₀ ≤ κ) (h : TP κ) : κ.IsRegular := by
  by_contra hc
  obtain ⟨C, hC, hC'⟩ := singular hκ hc
  let T := {p : κ.ord.ToType × κ.ord.ToType // p.1 ∈ C ∧ p.2 ≤ p.1}
  let r : T → T → Prop := fun p q => p.1.1 = q.1.1 ∧ p.1.2 < q.1.2
  have hT : Tree r := by
    refine ⟨fun a b t h1 h2 => ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩, ?_, fun a b t h1 h2 => ?_⟩
    · exact Subrelation.wf (fun {a b} h => h.2) (InvImage.wf (fun p : T => p.1.2) wellFounded_lt)
    · have h3 := h1.1.trans h2.1.symm
      rcases lt_trichotomy a.1.2 b.1.2 with h4 | h4 | h4
      · exact .inl ⟨h3, h4⟩
      · exact .inr (.inl (Subtype.ext (Prod.ext h3 h4)))
      · exact .inr (.inr ⟨h3.symm, h4⟩)
  have ht : ∀ t : T, height hT t = o t.1.2 := by
    refine ht_unique hT _ (fun s t h => o_lt_o.2 h.2) fun t β hβ => ?_
    obtain ⟨b, rfl⟩ := o_surj (hβ.trans (o_lt _))
    exact ⟨⟨(t.1.1, b), t.2.1, (o_lt_o.1 hβ).le.trans t.2.2⟩, ⟨rfl, o_lt_o.1 hβ⟩, rfl⟩
  obtain ⟨b, hb, hb'⟩ := h T r hT (fun t => by rw [ht]; exact o_lt _) (by
    intro α hα
    obtain ⟨a, rfl⟩ := o_surj hα
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc, hc'⟩ := hC' a
      exact ⟨⟨(c, a), hc, hc'⟩, ht _⟩
    · refine (mk_le_of_injective (f := fun t : {t : T // height hT t = o a} => (⟨t.1.1.1, t.1.2.1⟩ : C)) ?_).trans_lt hC
      intro s t hst
      have h1 : s.1.1.1 = t.1.1.1 := congrArg Subtype.val hst
      have h2 : o s.1.1.2 = o t.1.1.2 := by rw [← ht, ← ht, s.2, t.2]
      exact Subtype.ext (Subtype.ext (Prod.ext h1 (o_inj h2))))
  have h0 : (0 : Ordinal.{u}) < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_zero]; exact aleph0_pos.trans_le hκ
  obtain ⟨t, htb, -⟩ := hb' 0 h0
  obtain ⟨s, hsb, hs⟩ := hb' _ (succ_lt hκ (o_lt t.1.1))
  have h1 : s.1.1 = t.1.1 := by
    rcases hb s hsb t htb with h | h | h
    · exact h.1
    · rw [h]
    · exact h.1.symm
  rw [ht] at hs
  have h2 : o s.1.2 ≤ o t.1.1 := o_le_o.2 (h1 ▸ s.2.2)
  rw [hs] at h2
  exact absurd (Order.lt_succ (o t.1.1)) (not_lt.2 h2)

lemma arrow_regular (hκ : ℵ₀ ≤ κ) (h : Arrow κ) : κ.IsRegular := by
  by_contra hc
  obtain ⟨C, hC, hC'⟩ := singular hκ hc
  choose g hg hg' using hC'
  obtain ⟨H, hH, h1 | h1⟩ := h κ.ord.ToType (fun a b => g a = g b) (mk_ord_toType κ) fun a b h => h.symm
  · have hne : H.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      rw [mk_emptyCollection] at hH
      exact absurd (hH ▸ hκ) (not_le.2 aleph0_pos)
    obtain ⟨a, ha⟩ := hne
    refine absurd hH (small_bdd hκ (a := g a) fun s hs => ?_).ne
    by_cases e : s = a
    · exact e ▸ hg' s
    · exact (h1 s hs a ha e) ▸ hg' s
  · refine absurd hH (ne_of_lt ((mk_le_of_injective (f := fun t : H => (⟨g t.1, hg t.1⟩ : C)) ?_).trans_lt hC))
    intro s t hst
    by_contra e
    exact h1 s.1 s.2 t.1 t.2 (fun h => e (Subtype.ext h)) (congrArg Subtype.val hst)

/-- One step in the proof that lexicographic orders have no long monotone sequences. -/
lemma lex_step (hr : κ.IsRegular) {L : Type u} [LinearOrder L] (hL : #L < κ) (G : κ.ord.ToType → Set L)
    (H : Set κ.ord.ToType) (hH : #H = κ) (U : L → Prop)
    (hU : ∀ a ∈ H, ∀ b ∈ H, a < b → ∃ ξ, U ξ ∧ ξ ∉ G a ∧ ξ ∈ G b ∧ ∀ η < ξ, (η ∈ G a ↔ η ∈ G b)) :
    ∃ ξ, U ξ ∧ ∃ H' : Set κ.ord.ToType, #H' = κ ∧
      ∀ a ∈ H', ∀ b ∈ H', a < b → ∃ ζ, ζ < ξ ∧ ζ ∉ G a ∧ ζ ∈ G b ∧ ∀ η < ζ, (η ∈ G a ↔ η ∈ G b) := by
  classical
  have hκ := hr.aleph0_le
  have next : ∀ a : H, ∃ p : κ.ord.ToType × L, p.1 ∈ H ∧ a.1 < p.1 ∧ (∀ b ∈ H, a.1 < b → p.1 ≤ b) ∧
      U p.2 ∧ p.2 ∉ G a.1 ∧ p.2 ∈ G p.1 ∧ ∀ η < p.2, (η ∈ G a.1 ↔ η ∈ G p.1) := by
    rintro ⟨a, ha⟩
    have hne : {b | b ∈ H ∧ a < b}.Nonempty := by
      by_contra hc
      refine absurd hH (small_bdd hκ (a := a) fun s hs => ?_).ne
      by_contra h
      exact hc ⟨s, hs, not_le.1 h⟩
    have hwf : WellFounded ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) := wellFounded_lt
    have hm := hwf.min_mem _ hne
    obtain ⟨ξ, h1, h2, h3, h4⟩ := hU a ha _ hm.1 hm.2
    exact ⟨(_, ξ), hm.1, hm.2, fun b hb hab => not_lt.1 (hwf.not_lt_min {b | b ∈ H ∧ a < b} (x := b) ⟨hb, hab⟩), h1, h2, h3, h4⟩
  choose p p1 p2 p3 p4 p5 p6 p7 using next
  obtain ⟨ξ, hξ⟩ := pigeon hr hL (S := (Set.univ : Set H)) (by rw [mk_univ, hH]) fun a => (p a).2
  have hne : {a : H | a ∈ (Set.univ : Set H) ∧ (p a).2 = ξ}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, mk_emptyCollection] at hξ
    exact absurd (hξ ▸ hκ) (not_le.2 aleph0_pos)
  obtain ⟨a0, -, ha0⟩ := hne
  refine ⟨ξ, ha0 ▸ p4 a0, Subtype.val '' {a : H | a ∈ (Set.univ : Set H) ∧ (p a).2 = ξ}, ?_, ?_⟩
  · rw [mk_image_eq Subtype.val_injective, hξ]
  · rintro _ ⟨a, ⟨-, ha⟩, rfl⟩ _ ⟨b, ⟨-, hb⟩, rfl⟩ hab
    have q5 := p5 b
    have q6 := p6 a
    have q7 := p7 a
    rw [hb] at q5
    rw [ha] at q6 q7
    have hlt : (p a).1 < b.1 := lt_of_le_of_ne (p3 a b.1 b.2 hab) fun e => q5 (e ▸ q6)
    obtain ⟨ζ, -, h2, h3, h4⟩ := hU _ (p1 a) _ b.2 hlt
    have hζ : ζ < ξ := by
      rcases lt_trichotomy ζ ξ with h | h | h
      · exact h
      · exact absurd (h ▸ q6) h2
      · exact absurd ((h4 ξ h).1 q6) q5
    exact ⟨ζ, hζ, fun h => h2 ((q7 ζ hζ).1 h), h3, fun η hη => (q7 η (hη.trans hζ)).trans (h4 η hη)⟩

lemma no_lex (hr : κ.IsRegular) {L : Type u} [LinearOrder L] [WellFoundedLT L] (hL : #L < κ) (G : κ.ord.ToType → Set L)
    (H : Set κ.ord.ToType) (hH : #H = κ)
    (hU : ∀ a ∈ H, ∀ b ∈ H, a < b → ∃ ξ, ξ ∉ G a ∧ ξ ∈ G b ∧ ∀ η < ξ, (η ∈ G a ↔ η ∈ G b)) : False := by
  have key : ∀ ξ : L, ∀ H : Set κ.ord.ToType, #H = κ → ¬ ∀ a ∈ H, ∀ b ∈ H, a < b →
      ∃ ζ, ζ < ξ ∧ ζ ∉ G a ∧ ζ ∈ G b ∧ ∀ η < ζ, (η ∈ G a ↔ η ∈ G b) := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro H hH h
      obtain ⟨ζ, h1, H', h2, h3⟩ := lex_step hr hL G H hH (fun ζ => ζ < ξ) h
      exact ih ζ h1 H' h2 h3
  obtain ⟨ζ, -, H', h2, h3⟩ := lex_step hr hL G H hH (fun _ => True) fun a ha b hb hab => by
    obtain ⟨ξ, h⟩ := hU a ha b hb hab
    exact ⟨ξ, trivial, h⟩
  exact key ζ H' h2 h3

lemma arrow_strong (hr : κ.IsRegular) (h : Arrow κ) : κ.IsStrongLimit := by
  refine ⟨hr.pos.ne', ?_⟩
  intro l hl
  by_contra hc
  have hL : #l.ord.ToType < κ := by rwa [mk_ord_toType]
  have hle : #κ.ord.ToType ≤ #(Set l.ord.ToType) := by
    rw [mk_set, mk_ord_toType, mk_ord_toType]; exact not_lt.1 hc
  obtain ⟨F⟩ := hle
  let S : κ.ord.ToType → κ.ord.ToType → Prop := fun a b => ∃ ξ, ξ ∉ F a ∧ ξ ∈ F b ∧ ∀ η < ξ, (η ∈ F a ↔ η ∈ F b)
  have tri : ∀ a b, a ≠ b → S a b ∨ S b a := by
    intro a b hab
    have hne : {ξ | ¬ (ξ ∈ F a ↔ ξ ∈ F b)}.Nonempty := by
      by_contra hn
      refine hab (F.injective (Set.ext fun ξ => ?_))
      by_contra h1
      exact hn ⟨ξ, h1⟩
    have hwf : WellFounded ((· < ·) : l.ord.ToType → l.ord.ToType → Prop) := wellFounded_lt
    have hm := hwf.min_mem _ hne
    have hm' : ∀ η < hwf.min _ hne, (η ∈ F a ↔ η ∈ F b) := fun η hη => by
      by_contra h1
      exact hwf.not_lt_min _ (x := η) h1 hη
    by_cases h1 : hwf.min _ hne ∈ F a
    · have h2 : hwf.min _ hne ∉ F b := fun h2 => hm ⟨fun _ => h2, fun _ => h1⟩
      exact .inr ⟨_, h2, h1, fun η hη => (hm' η hη).symm⟩
    · have h2 : hwf.min _ hne ∈ F b := by
        by_contra h2; exact hm ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      exact .inl ⟨_, h1, h2, hm'⟩
  obtain ⟨H, hH, h1 | h1⟩ := h κ.ord.ToType (fun a b => (a < b ∧ S a b) ∨ (b < a ∧ S b a)) (mk_ord_toType κ)
    fun a b h => h.symm
  · refine no_lex hr hL F H hH fun a ha b hb hab => ?_
    rcases h1 a ha b hb hab.ne with h | h
    · exact h.2
    · exact absurd h.1 hab.asymm
  · refine no_lex hr hL (fun a => (F a)ᶜ) H hH fun a ha b hb hab => ?_
    have h2 := h1 a ha b hb hab.ne
    rcases tri a b hab.ne with h | ⟨ξ, h3, h4, h5⟩
    · exact absurd (.inl ⟨hab, h⟩) h2
    · exact ⟨ξ, fun h => h h4, h3, fun η hη => not_congr (h5 η hη).symm⟩

end card

section arrow_tp
variable {κ : Cardinal.{u}} {T : Type u} {r : T → T → Prop}

def le (r : T → T → Prop) (a b : T) : Prop := r a b ∨ a = b

lemma le_trans' (h : Tree r) {a b t : T} (h1 : le r a b) (h2 : le r b t) : le r a t := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact .inl (h.trans _ _ _ h1 h2)
    · exact .inl h1
  · exact h2

lemma le_lin (h : Tree r) {a b t : T} (h1 : le r a t) (h2 : le r b t) : le r a b ∨ le r b a := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · rcases h.lin a b t h1 h2 with h3 | h3 | h3
      · exact .inl (.inl h3)
      · exact .inl (.inr h3)
      · exact .inr (.inl h3)
    · exact .inl (.inl h1)
  · exact .inr h2

lemma le_anti (h : Tree r) {a b : T} (h1 : le r a b) (h2 : le r b a) : a = b := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd ((ht_lt h h1).trans (ht_lt h h2)) (lt_irrefl _)
    · exact h2.symm
  · exact h1

/-- s is the least element below a which is not below b. -/
def M (r : T → T → Prop) (a b s : T) : Prop := le r s a ∧ ¬ le r s b ∧ ∀ x, le r x a → ¬ le r x b → le r s x

lemma M_uniq (h : Tree r) {a b s s' : T} (h1 : M r a b s) (h2 : M r a b s') : s = s' :=
  le_anti h (h1.2.2 _ h2.1 h2.2.1) (h2.2.2 _ h1.1 h1.2.1)

lemma M_ex (h : Tree r) {a b : T} (hab : ¬ le r a b) : ∃ s, M r a b s := by
  have hne : {x | le r x a ∧ ¬ le r x b}.Nonempty := ⟨a, .inr rfl, hab⟩
  have hm := h.wf.min_mem _ hne
  refine ⟨_, hm.1, hm.2, fun x h1 h2 => ?_⟩
  rcases le_lin h hm.1 h1 with h3 | h3 | h3
  · exact h3
  · exact absurd h3 (h.wf.not_lt_min {x | le r x a ∧ ¬ le r x b} (x := x) ⟨h1, h2⟩)
  · exact .inr h3.symm

lemma M_up (h : Tree r) {t t' a b s : T} (h1 : ¬ le r t t') (h2 : ¬ le r t' t) (ha : le r t a) (hb : le r t' b)
    (hs : M r t t' s) : M r a b s := by
  refine ⟨le_trans' h hs.1 ha, fun h3 => ?_, fun x hx hx' => ?_⟩
  · rcases le_lin h h3 hb with h4 | h4
    · exact hs.2.1 h4
    · exact h2 (le_trans' h h4 hs.1)
  · rcases le_lin h hx ha with h4 | h4
    · exact hs.2.2 x h4 fun h5 => hx' (le_trans' h h5 hb)
    · exact le_trans' h hs.1 h4

lemma small_low (hr : κ.IsRegular) (h : Tree r) (hl : ∀ α < κ.ord, #{t // height h t = α} < κ) {α : Ordinal.{u}}
    (hα : α < κ.ord) : #{t | height h t < α} < κ := by
  have hI : #{a : κ.ord.ToType // o a < α} < κ := by
    obtain ⟨a, rfl⟩ := o_surj hα
    refine lt_of_le_of_lt (mk_le_mk_of_subset (s := {b | o b < o a}) (t := Set.Iio a) fun b hb => o_lt_o.1 hb) ?_
    exact mk_Iio_toType_ord_lt a
  have h2 : #(⋃ i : {a : κ.ord.ToType // o a < α}, {t | height h t = o i.1}) < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hr hI).2 fun i => hl (o i.1) (o_lt i.1)
  have h3 : {t | height h t < α} ⊆ ⋃ i : {a : κ.ord.ToType // o a < α}, {t | height h t = o i.1} := by
    intro t ht
    have ht : height h t < α := ht
    obtain ⟨a, ha⟩ := o_surj (lt_trans ht hα)
    exact Set.mem_iUnion.2 ⟨⟨a, by rw [ha]; exact ht⟩, ha.symm⟩
  exact lt_of_le_of_lt (mk_le_mk_of_subset h3) h2

lemma tree_card (hκ : ℵ₀ ≤ κ) (h : Tree r) (hh : ∀ t, height h t < κ.ord)
    (hl : ∀ α < κ.ord, (∃ t, height h t = α) ∧ #{t // height h t = α} < κ) : #T = κ := by
  refine le_antisymm ?_ ?_
  · choose f hf using fun t => o_surj (hh t)
    have h1 : #T ≤ #(Σ a : κ.ord.ToType, {t // height h t = o a}) :=
      mk_le_of_injective (f := fun t => ⟨f t, t, (hf t).symm⟩) fun s t hst => by
        have h2 : f s = f t := congrArg Sigma.fst hst
        have h3 := congrArg (fun p : (Σ a : κ.ord.ToType, {t // height h t = o a}) => p.2.1) hst
        exact h3
    refine h1.trans ?_
    rw [mk_sigma]
    refine (sum_le_sum _ (fun _ => κ) fun a => (hl _ (o_lt a)).2.le).trans ?_
    rw [sum_const', mk_ord_toType, mul_eq_self hκ]
  · choose f hf using fun a : κ.ord.ToType => (hl _ (o_lt a)).1
    rw [← mk_ord_toType κ]
    exact mk_le_of_injective (f := f) fun a b hab => o_inj (by rw [← hf, ← hf, hab])

lemma arrow_tp (hr : κ.IsRegular) (ha : Arrow κ) : TP κ := by
  intro T r h hh hl
  have hκ := hr.aleph0_le
  have hT := tree_card hκ h hh hl
  obtain ⟨e⟩ : Nonempty (T ≃ κ.ord.ToType) := Cardinal.eq.1 (hT.trans (mk_ord_toType κ).symm)
  let c0 : T → T → Prop := fun a b => ∃ s s', M r a b s ∧ M r b a s' ∧ e s < e s'
  obtain ⟨H, hH, hc⟩ := ha T (fun a b => (e a < e b ∧ c0 a b) ∨ (e b < e a ∧ c0 b a)) hT fun a b h => h.symm
  have hc : (∀ a ∈ H, ∀ b ∈ H, e a < e b → c0 a b) ∨ ∀ a ∈ H, ∀ b ∈ H, e a < e b → ¬ c0 a b := by
    rcases hc with h1 | h1
    · refine .inl fun a ha b hb hab => ?_
      rcases h1 a ha b hb (fun h => hab.ne (congrArg e h)) with h2 | h2
      · exact h2.2
      · exact absurd h2.1 hab.asymm
    · exact .inr fun a ha b hb hab h2 => h1 a ha b hb (fun h => hab.ne (congrArg e h)) (.inl ⟨hab, h2⟩)
  have big : ∀ S : Set T, #S = κ → ∀ k, ∃ a ∈ S, k < e a := by
    intro S hS k
    by_contra hn
    push Not at hn
    have := small_bdd hκ (S := e '' S) (a := k) (by rintro _ ⟨a, ha, rfl⟩; exact hn a ha)
    rw [mk_image_eq e.injective, hS] at this
    exact lt_irrefl _ this
  refine ⟨{t | #{a | a ∈ H ∧ le r t a} = κ}, ?_, ?_⟩
  · intro t ht t' ht'
    by_contra hn
    have n1 : ¬ le r t t' := by rintro (h1 | h1); exacts [hn (.inl h1), hn (.inr (.inl h1))]
    have n2 : ¬ le r t' t := by rintro (h1 | h1); exacts [hn (.inr (.inr h1)), hn (.inr (.inl h1.symm))]
    obtain ⟨s, hs⟩ := M_ex h n1
    obtain ⟨s', hs'⟩ := M_ex h n2
    have hss : e s ≠ e s' := fun h1 => hs.2.1 (e.injective h1 ▸ hs'.1)
    have v1 : ∀ a b, le r t a → le r t' b → (c0 a b ↔ e s < e s') := by
      intro a b h1 h2
      constructor
      · rintro ⟨x, y, h3, h4, h5⟩
        rwa [M_uniq h h3 (M_up h n1 n2 h1 h2 hs), M_uniq h h4 (M_up h n2 n1 h2 h1 hs')] at h5
      · exact fun h3 => ⟨s, s', M_up h n1 n2 h1 h2 hs, M_up h n2 n1 h2 h1 hs', h3⟩
    have v2 : ∀ a b, le r t a → le r t' b → (c0 b a ↔ e s' < e s) := by
      intro a b h1 h2
      constructor
      · rintro ⟨x, y, h3, h4, h5⟩
        rwa [M_uniq h h4 (M_up h n1 n2 h1 h2 hs), M_uniq h h3 (M_up h n2 n1 h2 h1 hs')] at h5
      · exact fun h3 => ⟨s', s, M_up h n2 n1 h2 h1 hs', M_up h n1 n2 h1 h2 hs, h3⟩
    obtain ⟨a, ⟨haH, hta⟩, -⟩ := big _ ht (e t)
    obtain ⟨b, ⟨hbH, htb⟩, hab⟩ := big _ ht' (e a)
    obtain ⟨a', ⟨haH', hta'⟩, hab'⟩ := big _ ht (e b)
    rcases hc with h1 | h1
    · have h2 := (v1 a b hta htb).1 (h1 a haH b hbH hab)
      have h3 := (v2 a' b hta' htb).1 (h1 b hbH a' haH' hab')
      exact h2.asymm h3
    · have h2 := fun h3 => h1 a haH b hbH hab ((v1 a b hta htb).2 h3)
      have h3 := fun h3 => h1 b hbH a' haH' hab' ((v2 a' b hta' htb).2 h3)
      rcases lt_or_gt_of_ne hss with h4 | h4
      · exact h2 h4
      · exact h3 h4
  · intro α hα
    have hlow := small_low hr h (fun α hα => (hl α hα).2) hα
    have hS : #{a | a ∈ H ∧ α ≤ height h a} = κ := by
      refine le_antisymm ((mk_le_mk_of_subset fun a ha => ha.1).trans hH.le) ?_
      by_contra hn
      have h1 : #H ≤ #{t | height h t < α} + #{a | a ∈ H ∧ α ≤ height h a} := by
        refine le_trans (mk_le_mk_of_subset fun a ha => ?_) (mk_union_le _ _)
        rcases lt_or_ge (height h a) α with h2 | h2
        · exact .inl h2
        · exact .inr ⟨ha, h2⟩
      exact absurd (h1.trans_lt (add_lt_of_lt hκ hlow (not_le.1 hn))) (by rw [hH]; exact lt_irrefl _)
    have proj : ∀ a : T, ∃ t : {t // height h t = α}, α ≤ height h a → le r t.1 a := by
      intro a
      rcases lt_trichotomy α (height h a) with h1 | h1 | h1
      · obtain ⟨s, h2, h3⟩ := ht_pred h a α h1
        exact ⟨⟨s, h3⟩, fun _ => .inl h2⟩
      · exact ⟨⟨a, h1.symm⟩, fun _ => .inr rfl⟩
      · obtain ⟨t, ht⟩ := (hl α hα).1
        exact ⟨⟨t, ht⟩, fun h2 => absurd h1 (not_lt.2 h2)⟩
    choose g hg using proj
    obtain ⟨t, ht⟩ := pigeon hr (hl α hα).2 hS g
    refine ⟨t.1, le_antisymm ((mk_le_mk_of_subset fun a ha => ha.1).trans hH.le) (ht.symm.le.trans ?_), t.2⟩
    refine mk_le_mk_of_subset ?_
    rintro a ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3 ▸ hg a h2⟩

end arrow_tp

section erdos_rado
variable {κ : Cardinal.{u}}

/-- The tree of Erdos and Rado: a precedes b if a < b and b has the same colours as a over all predecessors of a. -/
def ER {W : Type u} [LinearOrder W] [WellFoundedLT W] (c : W → W → Prop) : W → W → Prop :=
  WellFounded.fix (r := (· < ·)) wellFounded_lt (C := fun _ => W → Prop)
    fun a ih b => a < b ∧ ∀ x (hx : x < a), ih x hx a → (c x a ↔ c x b)

lemma ER_iff {W : Type u} [LinearOrder W] [WellFoundedLT W] (c : W → W → Prop) (a b : W) :
    ER c a b ↔ a < b ∧ ∀ x, ER c x a → (c x a ↔ c x b) := by
  have h : ∀ a b, ER c a b ↔ a < b ∧ ∀ x, x < a → ER c x a → (c x a ↔ c x b) := by
    intro a b
    unfold ER
    rw [WellFounded.fix_eq]
  rw [h]
  refine and_congr_right fun _ => ⟨fun h1 x hx => h1 x ((h x a).1 hx).1 hx, fun h1 x _ hx => h1 x hx⟩

lemma ER_trans {W : Type u} [LinearOrder W] [WellFoundedLT W] (c : W → W → Prop) (x : W) :
    ∀ a b, ER c x a → ER c a b → ER c x b := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro a b h1 h2
    have h1' := (ER_iff c x a).1 h1
    have h2' := (ER_iff c a b).1 h2
    refine (ER_iff c x b).2 ⟨h1'.1.trans h2'.1, fun y hy => ?_⟩
    exact (h1'.2 y hy).trans (h2'.2 y (ih y ((ER_iff c y x).1 hy).1 x a hy h1))

lemma ER_lin {W : Type u} [LinearOrder W] [WellFoundedLT W] (c : W → W → Prop) (d a : W) :
    ∀ b, a < b → ER c a d → ER c b d → ER c a b := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro b hab h1 h2
    refine (ER_iff c a b).2 ⟨hab, fun x hx => ?_⟩
    have hxa := ((ER_iff c x a).1 hx).1
    have hxd := ER_trans c x a d hx h1
    rw [((ER_iff c a d).1 h1).2 x hx, ((ER_iff c b d).1 h2).2 x (ih x hxa b (hxa.trans hab) hxd h2)]

lemma ER_tree {W : Type u} [LinearOrder W] [WellFoundedLT W] (c : W → W → Prop) : Tree (ER c) := by
  refine ⟨fun a b t => ER_trans c a b t, ?_, fun a b t h1 h2 => ?_⟩
  · exact Subrelation.wf (fun {a b} h => ((ER_iff c a b).1 h).1) (wellFounded_lt : WellFounded ((· < ·) : W → W → Prop))
  · rcases lt_trichotomy a b with h | h | h
    · exact .inl (ER_lin c t a b h h1 h2)
    · exact .inr (.inl h)
    · exact .inr (.inr (ER_lin c t b a h h2 h1))

lemma ER_code {W : Type u} [LinearOrder W] [WellFoundedLT W] (c : W → W → Prop) (α : Ordinal.{u}) :
    ∀ u v : W, height (ER_tree c) u = α → height (ER_tree c) v = α →
      (∀ x y, ER c x u → ER c y v → height (ER_tree c) x = height (ER_tree c) y → (c x u ↔ c y v)) → u = v := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro u v hu hv huv
    have h := ER_tree c
    have same : ∀ x y, ER c x u → ER c y v → height h x = height h y → x = y := by
      intro x y hx hy hxy
      refine ih _ (hu ▸ ht_lt h hx) x y rfl hxy.symm fun x' y' hx' hy' he => ?_
      rw [((ER_iff c x u).1 hx).2 x' hx', ((ER_iff c y v).1 hy).2 y' hy']
      exact huv x' y' (h.trans _ _ _ hx' hx) (h.trans _ _ _ hy' hy) he
    have p1 : ∀ x, ER c x u → ER c x v ∧ (c x u ↔ c x v) := by
      intro x hx
      obtain ⟨y, hy, hy'⟩ := ht_pred h v (height h x) (by rw [hv, ← hu]; exact ht_lt h hx)
      have := same x y hx hy hy'.symm
      subst this
      exact ⟨hy, huv x x hx hy rfl⟩
    have p2 : ∀ x, ER c x v → ER c x u ∧ (c x v ↔ c x u) := by
      intro x hx
      obtain ⟨y, hy, hy'⟩ := ht_pred h u (height h x) (by rw [hu, ← hv]; exact ht_lt h hx)
      have := same y x hy hx hy'
      subst this
      exact ⟨hy, (huv y y hy hx rfl).symm⟩
    rcases lt_trichotomy u v with h1 | h1 | h1
    · have := ht_lt h ((ER_iff c u v).2 ⟨h1, fun x hx => (p1 x hx).2⟩)
      exact absurd (hu.trans hv.symm) this.ne
    · exact h1
    · have := ht_lt h ((ER_iff c v u).2 ⟨h1, fun x hx => (p2 x hx).2⟩)
      exact absurd (hv.trans hu.symm) this.ne

lemma ER_ht_le (c : κ.ord.ToType → κ.ord.ToType → Prop) (a : κ.ord.ToType) : height (ER_tree c) a ≤ o a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_contra hn
    obtain ⟨s, hs, hs'⟩ := ht_pred (ER_tree c) a _ (not_le.1 hn)
    have h1 := ((ER_iff c s a).1 hs).1
    exact absurd ((ih s h1).trans_lt (o_lt_o.2 h1)) (by rw [hs']; exact lt_irrefl _)

lemma ER_level (hs : κ.IsStrongLimit) (c : κ.ord.ToType → κ.ord.ToType → Prop) {α : Ordinal.{u}} (hα : α < κ.ord) :
    #{t // height (ER_tree c) t = α} < κ := by
  obtain ⟨a, rfl⟩ := o_surj hα
  have h := ER_tree c
  let f : {t // height (ER_tree c) t = o a} → Set (Set.Iio a) :=
    fun t => {i | ∃ x, ER c x t.1 ∧ height h x = o i.1 ∧ c x t.1}
  have hf : Function.Injective f := by
    intro u v huv
    refine Subtype.ext (ER_code c _ u.1 v.1 u.2 v.2 fun x y hx hy hxy => ?_)
    have h1 : height h x < o a := u.2 ▸ ht_lt h hx
    obtain ⟨i, hi⟩ := o_surj (h1.trans hα)
    have h2 := Set.ext_iff.1 huv ⟨i, o_lt_o.1 (hi ▸ h1)⟩
    constructor
    · intro hc
      obtain ⟨z, hz, hz', hz''⟩ := h2.1 ⟨x, hx, hi.symm, hc⟩
      rwa [ht_inj h hy hz (by rw [← hxy, hz', hi])]
    · intro hc
      obtain ⟨z, hz, hz', hz''⟩ := h2.2 ⟨y, hy, hxy.symm.trans hi.symm, hc⟩
      rwa [ht_inj h hx hz (by rw [hz', hi])]
  refine (mk_le_of_injective hf).trans_lt ?_
  rw [mk_set]
  exact hs.isStrongPrelimit (mk_Iio_toType_ord_lt a)

lemma tp_arrow (hr : κ.IsRegular) (hs : κ.IsStrongLimit) (ht : TP κ) : Arrow κ := by
  intro A c0 hA hsym
  have hκ := hr.aleph0_le
  obtain ⟨e⟩ : Nonempty (κ.ord.ToType ≃ A) := Cardinal.eq.1 ((mk_ord_toType κ).trans hA.symm)
  let c : κ.ord.ToType → κ.ord.ToType → Prop := fun a b => c0 (e a) (e b)
  have h := ER_tree c
  have hh : ∀ t, height h t < κ.ord := fun t => (ER_ht_le c t).trans_lt (o_lt t)
  have hl : ∀ α < κ.ord, #{t // height h t = α} < κ := fun α hα => ER_level hs c hα
  obtain ⟨b, hb, hb'⟩ := ht _ (ER c) h hh fun α hα => ⟨by
    by_contra hn
    push Not at hn
    have h1 := small_low hr h hl hα
    have h2 : {t | height h t < α} = Set.univ := by
      refine Set.eq_univ_of_forall fun t => ?_
      by_contra h3
      have h3 : ¬ height h t < α := h3
      rcases (not_lt.1 h3).eq_or_lt with h4 | h4
      · exact hn t h4.symm
      · obtain ⟨s, -, hs⟩ := ht_pred h t α h4
        exact hn s hs
    rw [h2, mk_univ, mk_ord_toType] at h1
    exact lt_irrefl _ h1, hl α hα⟩
  have hbc : #b = κ := by
    refine le_antisymm ((mk_set_le b).trans (mk_ord_toType κ).le) ?_
    choose f hf hf' using fun a : κ.ord.ToType => hb' _ (o_lt a)
    conv_lhs => rw [← mk_ord_toType κ]
    refine mk_le_of_injective (f := fun a => (⟨f a, hf a⟩ : b)) fun x y hxy => o_inj ?_
    have h1 : f x = f y := congrArg Subtype.val hxy
    rw [← hf', ← hf', h1]
  have dich : ∀ x ∈ b, (∀ y ∈ b, ER c x y → c x y) ∨ ∀ y ∈ b, ER c x y → ¬ c x y := by
    intro x _
    by_contra hn
    push Not at hn
    obtain ⟨⟨y, hy, h1, h2⟩, z, hz, h3, h4⟩ := hn
    rcases hb y hy z hz with h5 | h5 | h5
    · exact h2 ((((ER_iff c y z).1 h5).2 x h1).2 h4)
    · exact h2 (h5 ▸ h4)
    · exact h2 ((((ER_iff c z y).1 h5).2 x h3).1 h4)
  have fin : ∀ S : Set κ.ord.ToType, S ⊆ b → #S = κ → ((∀ x ∈ S, ∀ y ∈ b, ER c x y → c x y) ∨ ∀ x ∈ S, ∀ y ∈ b, ER c x y → ¬ c x y) →
      ∃ H : Set A, #H = κ ∧ ((∀ a ∈ H, ∀ b ∈ H, a ≠ b → c0 a b) ∨ ∀ a ∈ H, ∀ b ∈ H, a ≠ b → ¬ c0 a b) := by
    intro S hS hS' h1
    refine ⟨e '' S, by rw [mk_image_eq e.injective, hS'], ?_⟩
    rcases h1 with h1 | h1
    · left
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rcases hb x (hS hx) y (hS hy) with h2 | h2 | h2
      · exact h1 x hx y (hS hy) h2
      · exact absurd (congrArg e h2) hxy
      · exact hsym _ _ (h1 y hy x (hS hx) h2)
    · right
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rcases hb x (hS hx) y (hS hy) with h2 | h2 | h2
      · exact h1 x hx y (hS hy) h2
      · exact absurd (congrArg e h2) hxy
      · exact fun h3 => h1 y hy x (hS hx) h2 (hsym _ _ h3)
  by_cases h1 : #{x | x ∈ b ∧ ∀ y ∈ b, ER c x y → c x y} = κ
  · exact fin _ (fun x hx => hx.1) h1 (.inl fun x hx => hx.2)
  by_cases h2 : #{x | x ∈ b ∧ ∀ y ∈ b, ER c x y → ¬ c x y} = κ
  · exact fin _ (fun x hx => hx.1) h2 (.inr fun x hx => hx.2)
  exfalso
  have h3 := lt_of_le_of_ne ((mk_le_mk_of_subset fun x hx => hx.1).trans hbc.le) h1
  have h4 := lt_of_le_of_ne ((mk_le_mk_of_subset fun x hx => hx.1).trans hbc.le) h2
  refine absurd ((le_trans (mk_le_mk_of_subset fun x hx => ?_) (mk_union_le _ _)).trans_lt (add_lt_of_lt hκ h3 h4)) (not_lt.2 hbc.symm.le)
  rcases dich x hx with h5 | h5
  · exact .inl ⟨hx, h5⟩
  · exact .inr ⟨hx, h5⟩

end erdos_rado

theorem main :
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → TP κ → κ.IsRegular) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ < κ →
      (Arrow κ ↔ κ.IsStrongLimit ∧ TP κ) ∧ (Arrow κ ↔ κ.IsInaccessible ∧ TP κ) := by
  refine ⟨fun κ hκ h => tp_regular hκ h, fun κ hκ => ?_⟩
  have h1 : Arrow κ ↔ κ.IsStrongLimit ∧ TP κ :=
    ⟨fun h => have hr := arrow_regular hκ.le h; ⟨arrow_strong hr h, arrow_tp hr h⟩,
      fun h => tp_arrow (tp_regular hκ.le h.2) h.1 h.2⟩
  refine ⟨h1, h1.trans ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨⟨?_, h.1.isStrongPrelimit⟩, h.2⟩⟩⟩
  · exact ⟨hκ, (tp_regular hκ.le h.2).le_cof_ord, h.1.isStrongPrelimit⟩
  · exact (aleph0_pos.trans hκ).ne'

end OMA.P_mo_140551

theorem OMA.solution : type_of% @OMA.S_mo_140551.main := by
  exact OMA.P_mo_140551.main
