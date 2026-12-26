import OMAStatements.S_mo_314171

namespace OMA.P_mo_314171

open OMA.S_mo_314171

section
variable {M : Type} {E : M → M → Prop}

def D (E : M → M → Prop) (P : (ℕ → M) → Prop) : Prop := ∃ p : Fm, ∀ v, Sat E v p ↔ P v

lemma D.congr {P Q} (h : D E P) (h' : ∀ v, P v ↔ Q v) : D E Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v => (hp v).trans (h' v)⟩
lemma D.fm (p : Fm) : D E fun v => Sat E v p := ⟨p, fun _ => Iff.rfl⟩
lemma D.mem (i j : ℕ) : D E fun v => E (v i) (v j) := ⟨.mem i j, fun _ => Iff.rfl⟩
lemma D.not {P} (h : D E P) : D E fun v => ¬ P v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v => not_congr (hp v)⟩
lemma D.and {P Q} (h : D E P) (h' : D E Q) : D E fun v => P v ∧ Q v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v => and_congr (hp v) (hq v)⟩
lemma D.or {P Q} (h : D E P) (h' : D E Q) : D E fun v => P v ∨ Q v :=
  (h.not.and h'.not).not.congr fun v => by tauto
lemma D.imp {P Q} (h : D E P) (h' : D E Q) : D E fun v => P v → Q v :=
  (h.and h'.not).not.congr fun v => by tauto
lemma D.all {P} (h : D E P) : D E fun v => ∀ x, P (cons x v) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v => forall_congr' fun x => hp _⟩

lemma D.ord (i : ℕ) : D E fun v => Ord E (v i) :=
  (((D.mem 0 (i + 1)).imp ((D.mem 0 1).imp (D.mem 0 (i + 2))).all).all.and
    ((D.mem 0 (i + 1)).imp ((D.mem 0 1).imp ((D.mem 0 1).imp (D.mem 0 2)).all).all).all).congr fun _ => Iff.rfl

/-- The set of natural numbers of a model of ZF is contained in a set. -/
lemma nat_bound (h : IsZF E) : ∃ w, ∀ n, Nat' E n → E n w := by
  obtain ⟨x, ⟨e, he, he0⟩, hx⟩ := h.infinity
  refine ⟨x, fun n hn => ?_⟩
  by_contra hcon
  -- the elements of n and n itself which are not in x
  obtain ⟨nn, hnn⟩ := h.pair n n
  obtain ⟨p, hp⟩ := h.pair n nn
  obtain ⟨s, hs⟩ := h.union p
  have hs' : ∀ w, E w s ↔ E w n ∨ w = n := by
    intro w
    rw [hs]
    constructor
    · rintro ⟨y, hy, hw⟩
      rcases (hp y).1 hy with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr (by simpa using (hnn w).1 hw)
    · rintro (hw | rfl)
      · exact ⟨n, (hp n).2 (Or.inl rfl), hw⟩
      · exact ⟨nn, (hp nn).2 (Or.inr rfl), (hnn _).2 (Or.inl rfl)⟩
  obtain ⟨b, hb⟩ := h.separation (.neg (.mem 0 1)) (cons x fun _ => x) s
  have hb' : ∀ w, E w b ↔ (E w n ∨ w = n) ∧ ¬ E w x := fun w => by rw [hb, hs']; exact Iff.rfl
  obtain ⟨y, hy, hmin⟩ := h.foundation b ⟨n, (hb' n).2 ⟨Or.inr rfl, hcon⟩⟩
  obtain ⟨hyn, hyx⟩ := (hb' y).1 hy
  rcases hn.2 y (hyn.elim Or.inr Or.inl) with h0 | ⟨k, hk⟩
  · exact hyx (by rw [h.ext y e fun z => ⟨fun a => absurd a (h0 z), fun a => absurd a (he0 z)⟩]; exact he)
  · have hky : E k y := (hk k).2 (Or.inr rfl)
    have hkn : E k n := by
      rcases hyn with hyn | rfl
      · exact hn.1.1 y hyn k hky
      · exact hky
    have hkx : E k x := by
      by_contra hkx
      exact hmin k hky ((hb' k).2 ⟨Or.inl hkn, hkx⟩)
    obtain ⟨s', hs1, hs2⟩ := hx k hkx
    exact hyx (by rw [h.ext y s' fun z => by rw [hk, hs2]]; exact hs1)

lemma D.eq (i j : ℕ) : D E fun v => v i = v j := ⟨.eq i j, fun _ => Iff.rfl⟩
lemma D.iff {P Q} (h : D E P) (h' : D E Q) : D E fun v => (P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v => by tauto
lemma D.ex {P} (h : D E P) : D E fun v => ∃ x, P (cons x v) :=
  h.not.all.not.congr fun v => by push Not; rfl

lemma D.nat (i : ℕ) : D E fun v => Nat' E (v i) :=
  ((D.ord i).and (((D.eq 0 (i + 1)).or (D.mem 0 (i + 1))).imp ((D.mem 0 1).not.all.or
    ((D.mem 0 2).iff ((D.mem 0 1).or (D.eq 0 1))).all.ex)).all).congr fun _ => Iff.rfl

lemma ord_mem {a b : M} (ha : Ord E a) (hb : E b a) : Ord E b :=
  ⟨ha.2 b hb, fun c hc => ha.2 c (ha.1 b hb c hc)⟩

lemma not_allNamed [Nonempty M] (h : IsZF E) {phi : Fm} (hf : Functional E phi) : ¬ AllNamed E phi := by
  intro hall
  obtain ⟨m⟩ := ‹Nonempty M›
  let v : ℕ → M := fun _ => m
  obtain ⟨w, hw⟩ := nat_bound h
  -- the terms which have a value
  obtain ⟨p, hp⟩ := (D.nat (E := E) 0).and ((D.ord (E := E) 0).and (D.fm phi)).ex
  obtain ⟨w', hw'⟩ := h.separation p v w
  -- the set of their values
  obtain ⟨p', hp'⟩ := (D.ord (E := E) 0).and (D.fm phi)
  obtain ⟨b, hb⟩ := h.replacement p' v w' (by
    intro t ht
    obtain ⟨_, a, ha⟩ := (hp _).1 ((hw' t).1 ht).2
    exact ⟨a, (hp' _).2 ha⟩)
  -- all ordinals form a set
  obtain ⟨p'', hp''⟩ := D.ord (E := E) 0
  obtain ⟨X, hX⟩ := h.separation p'' v b
  have hX' : ∀ a, E a X ↔ Ord E a := by
    intro a
    rw [hX, hp'']
    refine ⟨fun h => h.2, fun ha => ⟨?_, ha⟩⟩
    obtain ⟨t, ht, hta⟩ := hall v a ha
    obtain ⟨c, hc, hc'⟩ := hb t ((hw' t).2 ⟨hw t ht, (hp _).2 ⟨ht, a, ha, hta⟩⟩)
    obtain ⟨h1, h2⟩ := (hp' _).1 hc'
    rwa [hf v t a c ht ha h1 hta h2]
  have hXo : Ord E X :=
    ⟨fun y hy z hz => (hX' z).2 (ord_mem ((hX' y).1 hy) hz), fun y hy => ((hX' y).1 hy).1⟩
  have hXX : E X X := (hX' X).2 hXo
  obtain ⟨s, hs⟩ := h.pair X X
  obtain ⟨y, hy, hmin⟩ := h.foundation s ⟨X, (hs X).2 (Or.inl rfl)⟩
  have : y = X := by simpa using (hs y).1 hy
  subst this
  exact hmin y hXX hy

end

/-! ### Recursive order types -/

lemma comp_and {p q : ℕ → Prop} (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun n => p n ∧ q n := by
  obtain ⟨_, hp⟩ := hp
  obtain ⟨_, hq⟩ := hq
  refine ⟨inferInstance, ?_⟩
  refine (Primrec.and.to_comp.comp hp hq).of_eq fun n => ?_
  simp

lemma recursive_le {D : ℕ → Prop} {r : ℕ → ℕ → Prop} (hD : ComputablePred D)
    (hr : ComputablePred fun p : ℕ × ℕ => r p.1 p.2) [wo : IsWellOrder {n // D n} (fun a b => r a.1 b.1)]
    {o : Ordinal.{0}} (ho : o ≤ Ordinal.type (fun a b : {n // D n} => r a.1 b.1)) : Recursive o := by
  rcases ho.lt_or_eq with h | rfl
  · obtain ⟨t, rfl⟩ := Ordinal.typein_surj (fun a b : {n // D n} => r a.1 b.1) h
    have hc : ComputablePred fun n => r n t.1 := by
      obtain ⟨_, hr⟩ := hr
      exact ⟨fun n => inferInstanceAs (Decidable ((fun p : ℕ × ℕ => r p.1 p.2) (n, t.1))),
        hr.comp (Computable.id.pair (Computable.const t.1))⟩
    let f : {n // D n ∧ r n t.1} ≃ {b : {n // D n} | r b.1 t.1} :=
      ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun x => ⟨x.1.1, x.1.2, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    let g : (fun a b : {n // D n ∧ r n t.1} => r a.1 b.1) ≃r
        Subrel (fun a b : {n // D n} => r a.1 b.1) (fun b => r b.1 t.1) := ⟨f, Iff.rfl⟩
    have w2 : IsWellOrder {n // D n ∧ r n t.1} (fun a b => r a.1 b.1) := g.toRelEmbedding.isWellOrder
    refine ⟨_, r, comp_and hD hc, hr, w2, ?_⟩
    exact Ordinal.type_eq.2 ⟨g⟩
  · exact ⟨D, r, hD, hr, wo, rfl⟩

lemma standard {M : Type} {E : M → M → Prop} (has : ∀ x y, E x y → ¬ E y x) {phi : Fm} (hf : Functional E phi)
    (hall : AllNamed E phi) (num : ℕ → M) (hnum : ∀ t, Nat' E t → ∃ n, t = num n) (hnat : ∀ n, Nat' E (num n))
    (D : ℕ → Prop) (r : ℕ → ℕ → Prop) (hD : ComputablePred D) (hr : ComputablePred fun p : ℕ × ℕ => r p.1 p.2)
    [wo : IsWellOrder {n // D n} (fun a b => r a.1 b.1)]
    (hdom : ∀ v n a, Ord E a → Sat E (cons a (cons (num n) v)) phi → D n)
    (hmon : ∀ v m n a b, D m → D n → r m n → Ord E a → Ord E b → Sat E (cons a (cons (num m) v)) phi →
      Sat E (cons b (cons (num n) v)) phi → E a b) (a : M) (ha : Ord E a) :
    ∃ _ : IsWellOrder {b // E b a} (fun b c => E b.1 c.1), Recursive (Ordinal.type fun b c : {b // E b a} => E b.1 c.1) := by
  let v : ℕ → M := fun _ => a
  have h1 : ∀ b : {b // E b a}, ∃ n : {n // D n}, Sat E (cons b.1 (cons (num n.1) v)) phi := by
    intro b
    have hb := ord_mem ha b.2
    obtain ⟨t, ht, h⟩ := hall v b.1 hb
    obtain ⟨n, rfl⟩ := hnum t ht
    exact ⟨⟨n, hdom v n _ hb h⟩, h⟩
  choose T hT using h1
  have inj : Function.Injective T := by
    intro b c h
    refine Subtype.ext (hf v _ _ _ (hnat (T b).1) (ord_mem ha b.2) (ord_mem ha c.2) (hT b) ?_)
    rw [h]; exact hT c
  have key : ∀ b c : {b // E b a}, r (T b).1 (T c).1 ↔ E b.1 c.1 := by
    intro b c
    have h2 : ∀ b c : {b // E b a}, r (T b).1 (T c).1 → E b.1 c.1 := fun b c h =>
      hmon v _ _ _ _ (T b).2 (T c).2 h (ord_mem ha b.2) (ord_mem ha c.2) (hT b) (hT c)
    refine ⟨h2 b c, fun h => ?_⟩
    rcases trichotomous_of (fun a b : {n // D n} => r a.1 b.1) (T b) (T c) with h3 | h3 | h3
    · exact h3
    · rw [inj h3] at h; exact absurd h (has _ _ h)
    · exact absurd (h2 c b h3) (has _ _ h)
  let g : (fun b c : {b // E b a} => E b.1 c.1) ↪r (fun a b : {n // D n} => r a.1 b.1) := ⟨⟨T, inj⟩, key _ _⟩
  have w2 : IsWellOrder {b // E b a} (fun b c => E b.1 c.1) := g.isWellOrder
  exact ⟨w2, recursive_le hD hr (Ordinal.type_le_iff'.2 ⟨g⟩)⟩

theorem main :
    (∀ (T : Set Fm) (phi : Fm),
      (∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → IsZF E ∧ Functional E phi) →
      (∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → ¬ AllNamed E phi) ∧
      ∀ C : Set Fm, Conservative T phi C →
        ∀ p ∈ C, ∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → True' E p) ∧
    (∀ (M : Type) (E : M → M → Prop), (∀ x y, E x y → ¬ E y x) →
      ∀ phi : Fm, Functional E phi → AllNamed E phi →
      ∀ num : ℕ → M, (∀ t, Nat' E t ↔ ∃ n, t = num n) →
      ∀ (D : ℕ → Prop) (r : ℕ → ℕ → Prop), ComputablePred D → ComputablePred (fun p : ℕ × ℕ => r p.1 p.2) →
      IsWellOrder {n // D n} (fun a b => r a.1 b.1) →
      (∀ v n a, Ord E a → Sat E (cons a (cons (num n) v)) phi → D n) →
      (∀ v m n a b, D m → D n → r m n → Ord E a → Ord E b → Sat E (cons a (cons (num m) v)) phi →
        Sat E (cons b (cons (num n) v)) phi → E a b) →
      ∀ a, Ord E a → ∃ _ : IsWellOrder {b // E b a} (fun b c => E b.1 c.1),
        Recursive (Ordinal.type fun b c : {b // E b a} => E b.1 c.1)) := by
  refine ⟨fun T phi h => ?_, fun M E has phi hf hall num hnum D r hD hr wo hdom hmon a ha => ?_⟩
  · have h1 : ∀ (M : Type) (E : M → M → Prop), Nonempty M → Models E T → ¬ AllNamed E phi :=
      fun M E hM hT => not_allNamed (h M E hM hT).1 (h M E hM hT).2
    exact ⟨h1, fun C hC p hp => hC p hp fun M E hM hT ha => absurd ha (h1 M E hM hT)⟩
  · exact standard has hf hall num (fun t ht => (hnum t).1 ht) (fun n => (hnum _).2 ⟨n, rfl⟩) D r hD hr hdom hmon a ha

end OMA.P_mo_314171

theorem OMA.solution : type_of% @OMA.S_mo_314171.main := by
  exact OMA.P_mo_314171.main
