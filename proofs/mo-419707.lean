import OMAStatements.S_mo_419707

/-!
# Indiscernible ordinals as a first order scheme add no consistency strength to KP or to ZFC minus Power Set

Source: https://mathoverflow.net/questions/419707
Credit: @Kay0k1
-/

namespace Mo419707

open OMA.S_mo_419707 FirstOrder Filter

/-! ### Iterated ultrafilter quantifiers -/

/-- A nonprincipal ultrafilter on the natural numbers. -/
noncomputable def U : Ultrafilter ℕ := Ultrafilter.of atTop

lemma U_gt (b : ℕ) : ∀ᶠ x in (U : Filter ℕ), b < x :=
  (Ultrafilter.of_le (atTop : Filter ℕ)) (Ioi_mem_atTop b)

/-- For almost all `x₀`, for almost all `x₁`, and so on, `P` holds. -/
def A : (n : ℕ) → ((Fin n → ℕ) → Prop) → Prop
  | 0, P => P Fin.elim0
  | n + 1, P => ∀ᶠ x in (U : Filter ℕ), A n fun v => P (Fin.cons x v)

lemma A_not : ∀ (n : ℕ) (P : (Fin n → ℕ) → Prop), A n (fun v => ¬ P v) ↔ ¬ A n P
  | 0, _ => Iff.rfl
  | n + 1, P => by
    unfold A
    rw [← Ultrafilter.eventually_not]
    exact eventually_congr (Eventually.of_forall fun x => A_not n _)

lemma A_decide (n : ℕ) (P : (Fin n → ℕ) → Prop) : A n fun v => (P v ↔ A n P) := by
  by_cases h : A n P
  · have : (fun v => (P v ↔ A n P)) = P := by
      funext v
      simp [h]
    rwa [this]
  · have : (fun v => (P v ↔ A n P)) = fun v => ¬ P v := by
      funext v
      simp [h]
    rwa [this, A_not]

/-- Properties of finite sequences of natural numbers. -/
abbrev Pr : Type := Σ n : ℕ, ((Fin n → ℕ) → Prop)

/-- Substitute `x` for the first variable. -/
def sub (x : ℕ) : Pr → Pr
  | ⟨0, P⟩ => ⟨0, P⟩
  | ⟨n + 1, P⟩ => ⟨n, fun v => P (Fin.cons x v)⟩

def Good (Q : Set Pr) : Prop := ∀ p ∈ Q, A p.1 p.2

lemma step (Q : {Q : Set Pr // Q.Finite ∧ Good Q}) (b : ℕ) :
    ∃ x, b < x ∧ Good (Q.1 ∪ sub x '' Q.1) := by
  have h1 : ∀ᶠ x in (U : Filter ℕ), ∀ p ∈ Q.1, A (sub x p).1 (sub x p).2 := by
    rw [Filter.eventually_all_finite Q.2.1]
    rintro ⟨n, P⟩ hp
    have := Q.2.2 _ hp
    cases n with
    | zero => exact Eventually.of_forall fun x => this
    | succ n => exact this
  obtain ⟨x, h2, h3⟩ := ((U_gt b).and h1).exists
  refine ⟨x, h2, ?_⟩
  rintro p (hp | ⟨q, hq, rfl⟩)
  · exact Q.2.2 p hp
  · exact h3 q hq

/-- A sequence along which all properties in a finite good set hold. -/
lemma homog (Q : Set Pr) (hf : Q.Finite) (hg : Good Q) : ∃ x : ℕ → ℕ, StrictMono x ∧
    ∀ p ∈ Q, ∀ s : Fin p.1 → ℕ, StrictMono s → p.2 (x ∘ s) := by
  choose g hg1 hg2 using step
  let nx : {Q : Set Pr // Q.Finite ∧ Good Q} × ℕ → {Q : Set Pr // Q.Finite ∧ Good Q} × ℕ :=
    fun s => ⟨⟨s.1.1 ∪ sub (g s.1 s.2) '' s.1.1, s.1.2.1.union (s.1.2.1.image _), hg2 _ _⟩,
      g s.1 s.2⟩
  let st : ℕ → {Q : Set Pr // Q.Finite ∧ Good Q} × ℕ := fun n =>
    Nat.rec ⟨⟨Q, hf, hg⟩, 0⟩ (fun _ s => nx s) n
  let x : ℕ → ℕ := fun n => (st (n + 1)).2
  have hx : StrictMono x := strictMono_nat_of_lt_succ fun n => hg1 (st (n + 1)).1 (st (n + 1)).2
  have hsub : ∀ n, ∀ p ∈ (st n).1.1, sub (x n) p ∈ (st (n + 1)).1.1 :=
    fun n p hp => Or.inr ⟨p, hp, rfl⟩
  have hmono : ∀ m n, m ≤ n → (st m).1.1 ⊆ (st n).1.1 := by
    intro m n h
    induction h with
    | refl => exact subset_rfl
    | step _ ih => exact ih.trans fun p hp => Or.inl hp
  have key : ∀ (n : ℕ) (P : (Fin n → ℕ) → Prop) (r : ℕ), (⟨n, P⟩ : Pr) ∈ (st r).1.1 →
      ∀ s : Fin n → ℕ, StrictMono s → (∀ i, r ≤ s i) → P (x ∘ s) := by
    intro n
    induction n with
    | zero =>
      intro P r h s _ _
      have h1 : P Fin.elim0 := (st r).1.2.2 _ h
      rwa [show x ∘ s = Fin.elim0 from Subsingleton.elim _ _]
    | succ n ih =>
      intro P r h s hs hr
      have h1 := hsub (s 0) _ (hmono _ _ (hr 0) h)
      have h2 := ih (fun v => P (Fin.cons (x (s 0)) v)) (s 0 + 1) h1 (fun i => s i.succ)
        (hs.comp (Fin.strictMono_succ)) fun i => hs (Fin.succ_pos i)
      have h3 : (Fin.cons (x (s 0)) (x ∘ fun i : Fin n => s i.succ) : Fin (n + 1) → ℕ) = x ∘ s := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · rfl
        · rfl
      rw [← h3]
      exact h2
  exact ⟨x, hx, fun p hp s hs => key p.1 p.2 0 hp s hs fun i => Nat.zero_le _⟩

/-! ### Formulas -/

abbrev memR : memLang.Relations 2 := MemRel.mem

abbrev v0 (n : ℕ) : memLang.Term (Fin 1 ⊕ Fin n) := Language.Term.var (Sum.inl 0)

open scoped FirstOrder

def ordF : memLang.Formula (Fin 1) :=
  ((memR.boundedFormula₂ (&0) (v0 2)).imp ((memR.boundedFormula₂ (&1) (&0)).imp
    (memR.boundedFormula₂ (&1) (v0 2)))).all.all ⊓
  ((memR.boundedFormula₂ (&0) (v0 1)).imp
    ((memR.boundedFormula₂ (&1) (&0)).imp ((memR.boundedFormula₂ (&2) (&1)).imp
      (memR.boundedFormula₂ (&2) (&0)))).all.all).all

def ltF : memLang.Formula (Fin 2) :=
  (memR.formula₂ (Language.Term.var 0) (Language.Term.var 1)) ⊓
    ((Language.Term.var 0 : memLang.Term (Fin 2)).equal (Language.Term.var 1)).not

section

variable {M : Type} [memLang.Structure M]

lemma real_ord (v : Fin 1 → M) : ordF.Realize v ↔ Ord (v 0) := by
  simp only [ordF, Language.Formula.Realize, Language.BoundedFormula.realize_inf,
    Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp,
    Language.BoundedFormula.realize_rel₂]
  exact Iff.rfl

lemma real_lt (v : Fin 2 → M) : ltF.Realize v ↔ Mem (v 0) (v 1) ∧ v 0 ≠ v 1 := by
  simp only [ltF, Language.Formula.realize_inf, Language.Formula.realize_not,
    Language.Formula.realize_rel₂, Language.Formula.realize_equal]
  exact Iff.rfl

/-- The natural numbers of a model. -/
lemma naturals (h : Basic M) : ∃ k : ℕ → M, (∀ n, Ord (k n)) ∧
    ∀ m n, m < n → Mem (k m) (k n) ∧ k m ≠ k n := by
  obtain ⟨⟨z, hz⟩, hs⟩ := h
  choose S hS using hs
  let k : ℕ → M := fun n => Nat.rec z (fun _ a => S a) n
  have hk : ∀ n x, Mem x (k n) ↔ ∃ m < n, x = k m := by
    intro n
    induction n with
    | zero => exact fun x => ⟨fun h => (hz x h).elim, fun ⟨m, hm, _⟩ => absurd hm (Nat.not_lt_zero m)⟩
    | succ n ih =>
      intro x
      refine (hS (k n) x).trans ?_
      rw [ih]
      constructor
      · rintro (⟨m, hm, rfl⟩ | rfl)
        · exact ⟨m, by omega, rfl⟩
        · exact ⟨n, by omega, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
        · exact Or.inl ⟨m, h, rfl⟩
        · exact Or.inr rfl
  have htr : ∀ n, Trans (k n) := by
    intro n b c hb hc
    obtain ⟨m, hm, rfl⟩ := (hk _ _).1 hb
    obtain ⟨l, hl, rfl⟩ := (hk _ _).1 hc
    exact (hk _ _).2 ⟨l, hl.trans hm, rfl⟩
  have hirr : ∀ n, ¬ Mem (k n) (k n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h
      obtain ⟨m, hm, h1⟩ := (hk _ _).1 h
      exact ih m hm (h1 ▸ h)
  refine ⟨k, fun n => ⟨htr n, fun b hb => ?_⟩, fun m n h => ⟨(hk _ _).2 ⟨m, h, rfl⟩, fun h1 => ?_⟩⟩
  · obtain ⟨m, -, rfl⟩ := (hk _ _).1 hb
    exact htr m
  · have h2 := (hk n (k m)).2 ⟨m, h, rfl⟩
    rw [← h1] at h2
    exact hirr m h2

/-- Finitely many formulas can be made homogeneous on a finite subset of `I`. -/
lemma finite_part (k : ℕ → M) {I : Type}
    [LinearOrder I] (F : Finset (Σ n, memLang.Formula (Fin n))) (E : Finset I) :
    ∃ a : I → ℕ, (∀ i ∈ E, ∀ j ∈ E, i < j → a i < a j) ∧
      ∀ p ∈ F, ∀ s : Fin p.1 → I, StrictMono s → (∀ i, s i ∈ E) →
        (p.2.Realize (k ∘ a ∘ s) ↔ A p.1 fun v => p.2.Realize (k ∘ v)) := by
  classical
  let tr : (Σ n, memLang.Formula (Fin n)) → Pr := fun p =>
    ⟨p.1, fun v => (p.2.Realize (k ∘ v) ↔ A p.1 fun v => p.2.Realize (k ∘ v))⟩
  obtain ⟨x, hx, hx'⟩ := homog (tr '' (F : Set (Σ n, memLang.Formula (Fin n))))
    (F.finite_toSet.image _) (by
      rintro _ ⟨p, -, rfl⟩
      exact A_decide p.1 fun v => p.2.Realize (k ∘ v))
  let e : I → ℕ := fun i => (E.filter (· < i)).card
  have he : ∀ i ∈ E, ∀ j, i < j → e i < e j := by
    intro i hi j hij
    refine Finset.card_lt_card ⟨fun l hl => ?_, fun h => ?_⟩
    · rw [Finset.mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans hij⟩
    · exact lt_irrefl i (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨hi, hij⟩))).2
  refine ⟨x ∘ e, fun i hi j _ hij => hx (he i hi j hij), fun p hp s hs hE => ?_⟩
  exact hx' (tr p) ⟨p, hp, rfl⟩ (e ∘ s) fun i j hij => he _ (hE i) _ (hs hij)

theorem exists_indisc (h : Basic M) (I : Type) [LinearOrder I] :
    ∃ (N : Type) (_ : memLang.Structure N), memLang.ElementarilyEquivalent M N ∧ Nonempty N ∧
      ∃ c : I → N, Indiscernibles c := by
  classical
  have hne : Nonempty M := ⟨h.1.choose⟩
  obtain ⟨k, hk1, hk2⟩ := naturals h
  let J : Type := Finset (Σ n, memLang.Formula (Fin n)) × Finset I
  choose a ha1 ha2 using fun j : J => finite_part k j.1 j.2
  let u : Ultrafilter J := Ultrafilter.of atTop
  have hu : ∀ j : J, ∀ᶠ i in (u : Filter J), j ≤ i := fun j =>
    (Ultrafilter.of_le (atTop : Filter J)) (mem_atTop j)
  let N : Type := (u : Filter J).Product fun _ => M
  let _ : Setoid ((j : J) → (fun _ : J => M) j) := (u : Filter J).productSetoid fun _ => M
  let c : I → N := fun i => Quotient.mk' fun j : J => k (a j i)
  have los : ∀ (n : ℕ) (φ : memLang.Formula (Fin n)) (s : Fin n → I),
      φ.Realize (c ∘ s) ↔ ∀ᶠ j in (u : Filter J), φ.Realize fun i => k (a j (s i)) :=
    fun n φ s => Language.Ultraproduct.realize_formula_cast (M := fun _ : J => M) (u := u) φ
      fun i j => k (a j (s i))
  refine ⟨N, inferInstance, ?_, ⟨Quotient.mk' fun _ => k 0⟩, c, ?_, ?_, ?_⟩
  · rw [Language.elementarilyEquivalent_iff]
    intro φ
    rw [Language.Ultraproduct.sentence_realize (M := fun _ : J => M)]
    exact (Filter.eventually_const).symm
  · intro i
    exact (real_ord (c ∘ fun _ => i)).1 ((los 1 ordF fun _ => i).2
      (Eventually.of_forall fun j => (real_ord _).2 (hk1 _)))
  · intro i i' hii
    refine (real_lt (c ∘ ![i, i'])).1 ((los 2 ltF ![i, i']).2 ?_)
    filter_upwards [hu (∅, {i, i'})] with j hj
    refine (real_lt _).2 (hk2 _ _ (ha1 j i (hj.2 ?_) i' (hj.2 ?_) hii)) <;> simp
  · intro n φ s t hs ht
    have key : ∀ s : Fin n → I, StrictMono s →
        (φ.Realize (c ∘ s) ↔ A n fun v => φ.Realize (k ∘ v)) := by
      intro s hs
      have h1 : ∀ᶠ j in (u : Filter J), ((φ.Realize fun i => k (a j (s i))) ↔
          A n fun v => φ.Realize (k ∘ v)) := by
        filter_upwards [hu ({⟨n, φ⟩}, Finset.univ.image s)] with j hj
        exact ha2 j ⟨n, φ⟩ (hj.1 (Finset.mem_singleton_self _)) s hs fun i =>
          hj.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rw [los, eventually_congr h1]
      exact Filter.eventually_const
    rw [key s hs, key t ht]

end

end Mo419707

open OMA.S_mo_419707 Mo419707 FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mo_419707.main := by
  refine ⟨fun M _ h I _ => ?_, fun T hT I _ => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨N, i, h1, -, h2⟩ := exists_indisc h I
    exact ⟨N, i, h1, h2⟩
  · rintro ⟨M⟩
    obtain ⟨N, i, h1, h2, h3⟩ := exists_indisc (hT M inferInstance) I
    exact ⟨N, i, h2, (h1.theory_model_iff).1 inferInstance, h3⟩
  · rintro ⟨N, i, h1, h2, -⟩
    exact Language.Theory.Model.isSatisfiable N
  · rintro N _ I _ _ c ⟨-, h2, h3⟩ i ⟨φ, hφ⟩
    obtain ⟨j, hj⟩ := exists_ne i
    have h4 := h3 1 φ ![i] ![j] (Subsingleton.strictMono _) (Subsingleton.strictMono _)
    have h5 : ∀ l, c ∘ ![l] = ![c l] := fun l => by
      funext m
      fin_cases m
      rfl
    rw [h5, h5, hφ, hφ] at h4
    have h6 := h4.1 rfl
    rcases lt_or_gt_of_ne hj with h | h
    · exact (h2 _ _ h).2 h6
    · exact (h2 _ _ h).2 h6.symm
