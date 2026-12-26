import OMAStatements.S_mo_501382

namespace OMA.P_mo_501382

open OMA.S_mo_501382 CategoryTheory Relation

section Abstract

variable {X : Type} {s : X → X → Prop}

lemma newman (wf : WellFounded (fun q p => s p q))
    (lc : ∀ p q q', s p q → s p q' → ∃ t, ReflTransGen s q t ∧ ReflTransGen s q' t) (a : X) :
    ∀ b c, ReflTransGen s a b → ReflTransGen s a c → ∃ d, ReflTransGen s b d ∧ ReflTransGen s c d := by
  refine wf.induction (C := fun a => ∀ b c, ReflTransGen s a b → ReflTransGen s a c →
    ∃ d, ReflTransGen s b d ∧ ReflTransGen s c d) a ?_
  intro a ih b c hb hc
  rcases hb.cases_head with h | ⟨b1, h1, h2⟩
  · subst h; exact ⟨c, hc, .refl⟩
  rcases hc.cases_head with h | ⟨c1, k1, k2⟩
  · subst h; exact ⟨b, .refl, hb⟩
  obtain ⟨d, d1, d2⟩ := lc a b1 c1 h1 k1
  obtain ⟨e, e1, e2⟩ := ih b1 h1 _ _ h2 d1
  obtain ⟨f, f1, f2⟩ := ih c1 k1 _ _ k2 (d2.trans e2)
  exact ⟨f, e1.trans f2, f1⟩

lemma join_of_eqv (wf : WellFounded (fun q p => s p q))
    (lc : ∀ p q q', s p q → s p q' → ∃ t, ReflTransGen s q t ∧ ReflTransGen s q' t) {p q : X}
    (h : EqvGen s p q) : ∃ d, ReflTransGen s p d ∧ ReflTransGen s q d := by
  induction h with
  | rel x y h => exact ⟨y, .single h, .refl⟩
  | refl x => exact ⟨x, .refl, .refl⟩
  | symm x y _ ih => obtain ⟨d, h1, h2⟩ := ih; exact ⟨d, h2, h1⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨d, h1, h2⟩ := ih1
    obtain ⟨e, k1, k2⟩ := ih2
    obtain ⟨f, f1, f2⟩ := newman wf lc y d e h2 k1
    exact ⟨f, h1.trans f1, k2.trans f2⟩

lemma eq_of_irred {p d : X} (h : ReflTransGen s p d) (hp : ∀ q, ¬ s p q) : d = p := by
  rcases h.cases_head with h | ⟨c, h1, _⟩
  · exact h.symm
  · exact absurd h1 (hp c)

lemma eqv_of_rtg {p q : X} (h : ReflTransGen s p q) : EqvGen s p q := by
  induction h with
  | refl => exact .refl _
  | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ h)

lemma exists_irred (wf : WellFounded (fun q p => s p q)) (a : X) :
    ∃ b, ReflTransGen s a b ∧ ∀ q, ¬ s b q := by
  refine wf.induction (C := fun a => ∃ b, ReflTransGen s a b ∧ ∀ q, ¬ s b q) a ?_
  intro a ih
  by_cases h : ∃ q, s a q
  · obtain ⟨q, hq⟩ := h
    obtain ⟨b, h1, h2⟩ := ih q hq
    exact ⟨b, .head hq h1, h2⟩
  · exact ⟨a, .refl, fun q hq => h ⟨q, hq⟩⟩

variable [DecidableEq X] {nb : X → Finset X}

lemma search_mono (p : X) {m n : ℕ} (h : m ≤ n) : search nb p m ⊆ search nb p n := by
  induction n, h using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n _ ih => exact ih.trans Finset.subset_union_left

lemma search_step (p : X) {n : ℕ} {x y : X} (hx : x ∈ search nb p n) (hy : y ∈ nb x) :
    y ∈ search nb p (n + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, hy⟩)

lemma search_trans {p x : X} {n : ℕ} (hx : x ∈ search nb p n) {m : ℕ} :
    ∀ y, y ∈ search nb x m → y ∈ search nb p (n + m) := by
  induction m with
  | zero =>
    intro y hy
    rw [show y = x from Finset.mem_singleton.1 hy]; exact hx
  | succ m ih =>
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact Finset.mem_union_left _ (ih y hy)
    · obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.1 hy
      exact search_step p (ih z hz) hyz

lemma mem_search_symm (hs : ∀ x y, y ∈ nb x → x ∈ nb y) {p : X} {n : ℕ} :
    ∀ q, q ∈ search nb p n → p ∈ search nb q n := by
  induction n with
  | zero =>
    intro q hq
    rw [show q = p from Finset.mem_singleton.1 hq]; exact Finset.mem_singleton_self _
  | succ n ih =>
    intro q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · exact Finset.mem_union_left _ (ih q hq)
    · obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.1 hq
      have h1 : z ∈ search nb q 1 := search_step q (Finset.mem_singleton_self q) (hs _ _ hyz)
      have := search_trans h1 p (ih z hz)
      rwa [add_comm] at this

lemma search_iff (hnb : ∀ x y, y ∈ nb x ↔ s x y ∨ s y x) (p q : X) :
    EqvGen s p q ↔ ∃ n, q ∈ search nb p n := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact ⟨1, search_step x (Finset.mem_singleton_self x) ((hnb _ _).2 (.inl h))⟩
    | refl x => exact ⟨0, Finset.mem_singleton_self x⟩
    | symm x y _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n, mem_search_symm (fun x y h => (hnb _ _).2 ((hnb _ _).1 h).symm) _ hn⟩
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨n, hn⟩ := ih1
      obtain ⟨m, hm⟩ := ih2
      exact ⟨n + m, search_trans hn _ hm⟩
  · rintro ⟨n, hn⟩
    induction n generalizing q with
    | zero => rw [show q = p from Finset.mem_singleton.1 hn]; exact .refl _
    | succ n ih =>
      rcases Finset.mem_union.1 hn with hn | hn
      · exact ih q hn
      · obtain ⟨z, hz, hyz⟩ := Finset.mem_biUnion.1 hn
        refine .trans _ _ _ (ih z hz) ?_
        rcases (hnb _ _).1 hyz with h | h
        · exact .rel _ _ h
        · exact .symm _ _ (.rel _ _ h)

lemma search_card {k : ℕ} (hk : ∀ x, (nb x).card ≤ k) (p : X) (n : ℕ) :
    (search nb p n).card ≤ (k + 1) ^ n := by
  induction n with
  | zero => exact le_of_eq (Finset.card_singleton p)
  | succ n ih =>
    calc (search nb p (n + 1)).card
        ≤ (search nb p n).card + ((search nb p n).biUnion nb).card := Finset.card_union_le _ _
      _ ≤ (search nb p n).card + (search nb p n).card * k :=
        Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => hk x) _
      _ = (search nb p n).card * (k + 1) := by ring
      _ ≤ (k + 1) ^ n * (k + 1) := Nat.mul_le_mul_right _ ih
      _ = (k + 1) ^ (n + 1) := (pow_succ _ _).symm

end Abstract

section Strings

variable {V : Type} [Quiver.{0} V] {r : HomRel (Paths V)}

lemma sound {a b : Paths V} {p q : a ⟶ b} (h : EqvGen (Step r) p q) (D : Type) [Category.{0} D]
    (φ : V ⥤q D) (hφ : Holds r φ) : (Paths.lift φ).map p = (Paths.lift φ).map q := by
  induction h with
  | rel x y h =>
    obtain ⟨c, d, f, m₁, m₂, g, h⟩ := h
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, hφ _ _ _ _ h]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma complete {a b : Paths V} {p q : a ⟶ b}
    (h : ∀ (D : Type) [Category.{0} D] (φ : V ⥤q D), Holds r φ → (Paths.lift φ).map p = (Paths.lift φ).map q) :
    EqvGen (Step r) p q := by
  have e : Quotient.functor r = Paths.lift (Paths.of V ⋙q (Quotient.functor r).toPrefunctor) :=
    Paths.lift_unique _ _ rfl
  have key : ∀ F : Paths V ⥤ Quotient r, Quotient.functor r = F → F.map p = F.map q →
      (Quotient.functor r).map p = (Quotient.functor r).map q := by
    rintro F rfl h; exact h
  have key2 : ∀ F : Paths V ⥤ Quotient r, Quotient.functor r = F →
      ∀ (x y : Paths V) (f g : x ⟶ y), r f g → F.map f = F.map g := by
    rintro F rfl x y f g h; exact CategoryTheory.Quotient.sound r h
  exact (Quotient.functor_homRel_eq_compClosure_eqvGen r p q).1
    (key _ e (h (Quotient r) _ (key2 _ e)))

end Strings

lemma step1 : Step Rule (s .F1 ≫ s .αxx ≫ s .δx ≫ s .H2) (s .αyx ≫ s .G1 ≫ s .δx ≫ s .H2) := by
  have := HomRel.CompClosure.intro (r := Rule) _ _ (𝟙 _) _ _ (s .δx ≫ s .H2) Rule.nat1
  simpa only [Category.id_comp, Category.assoc] using this

lemma step2 : Step Rule (s .αyx ≫ s .G1 ≫ s .δx ≫ s .H2) (s .αyx ≫ s .G2 ≫ s .δy ≫ s .H1) := by
  have := HomRel.CompClosure.intro (r := Rule) _ _ (s .αyx) _ _ (𝟙 _) Rule.dinat
  simpa only [Category.comp_id, Category.assoc] using this

lemma step3 : Step Rule (s .F2 ≫ s .αyy ≫ s .δy ≫ s .H1) (s .αyx ≫ s .G2 ≫ s .δy ≫ s .H1) := by
  have := HomRel.CompClosure.intro (r := Rule) _ _ (𝟙 _) _ _ (s .δy ≫ s .H1) Rule.nat2
  simpa only [Category.id_comp, Category.assoc] using this

lemma lift_s {D : Type} [Category.{0} D] (φ : Obj ⥤q D) {a b : Obj} (e : Arr a b) :
    (Paths.lift φ).map (s e) = φ.map e := Paths.lift_toPath φ e

end OMA.P_mo_501382

open OMA.S_mo_501382 OMA.P_mo_501382 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_501382.main := by
  refine ⟨?_, ?_, ?_, step1, step2, step3, ?_⟩
  · intro V _ r a b p q
    exact ⟨fun h D _ φ hφ => sound h D φ hφ, complete⟩
  · intro V _ r a b _ nb hnb
    exact ⟨search_iff hnb, fun k hk p n => search_card hk p n⟩
  · intro V _ r a b wf lc
    refine ⟨exists_irred wf, fun p q p' q' h1 h2 k1 k2 => ⟨fun h => ?_, ?_⟩⟩
    · have h' : Relation.EqvGen (Step r) p' q' :=
        .trans _ _ _ (.symm _ _ (eqv_of_rtg h1)) (.trans _ _ _ h (eqv_of_rtg k1))
      obtain ⟨d, d1, d2⟩ := join_of_eqv wf lc h'
      exact (eq_of_irred d1 h2).symm.trans (eq_of_irred d2 k2)
    · rintro rfl
      exact .trans _ _ _ (eqv_of_rtg h1) (.symm _ _ (eqv_of_rtg k1))
  · intro D _ φ hφ
    have h := sound (.trans _ _ _ (.rel _ _ step1) (.trans _ _ _ (.rel _ _ step2) (.symm _ _ (.rel _ _ step3)))) D φ hφ
    simp only [Functor.map_comp, lift_s] at h
    exact h
