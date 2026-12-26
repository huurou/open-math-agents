import OMAStatements.S_mo_439113

/-!
# Choice below the critical point of a Reinhardt embedding

Source: https://mathoverflow.net/questions/439113
Credit: @Kay0k1

The calculus of definable relations and the facts on ordinals are those of the proof for mo-133684 by the
same author.
-/

namespace Mo439113

open OMA.S_mo_439113 Function


/-! ### Uniformly definable relations -/

/-- The assignment with `x` in front of `e`. -/
def cons {M : Type} (x : M) (e : ℕ → M) : ℕ → M
  | 0 => x
  | n + 1 => e n

lemma upd_cons {M : Type} (x q : M) (e : ℕ → M) : update (cons x e) 0 q = cons q e := by
  funext n
  cases n with
  | zero => simp [cons]
  | succ n => simp [cons]

/-- A bound for the variables of a formula. -/
def bd : Fm → ℕ
  | .mem i j => max i j + 1
  | .eq i j => max i j + 1
  | .neg φ => bd φ
  | .and φ ψ => max (bd φ) (bd ψ)
  | .all _ φ => bd φ

lemma sat_congr {M : Type} (E : M → M → Prop) (φ : Fm) :
    ∀ e e' : ℕ → M, (∀ n < bd φ, e n = e' n) → (Sat E φ e ↔ Sat E φ e') := by
  induction φ with
  | mem i j =>
    intro e e' h
    have h1 : bd (.mem i j) = max i j + 1 := rfl
    show E (e i) (e j) ↔ E (e' i) (e' j)
    rw [h _ (by omega), h _ (by omega)]
  | eq i j =>
    intro e e' h
    have h1 : bd (.eq i j) = max i j + 1 := rfl
    show e i = e j ↔ e' i = e' j
    rw [h _ (by omega), h _ (by omega)]
  | neg φ ih => exact fun e e' h => not_congr (ih e e' h)
  | and φ ψ ih ih' =>
    intro e e' h
    have h1 : bd (.and φ ψ) = max (bd φ) (bd ψ) := rfl
    exact and_congr (ih e e' fun n hn => h n (by omega)) (ih' e e' fun n hn => h n (by omega))
  | all i φ ih =>
    intro e e' h
    refine forall_congr' fun x => ih _ _ fun n hn => ?_
    rw [update_apply, update_apply, h n hn]

/-- Substitution of variables. -/
lemma ren (φ : Fm) : ∀ σ : ℕ → ℕ, ∃ φ' : Fm, ∀ (M : Type) (E : M → M → Prop) (e : ℕ → M),
    Sat E φ' e ↔ Sat E φ (e ∘ σ) := by
  induction φ with
  | mem i j => exact fun σ => ⟨.mem (σ i) (σ j), fun _ _ _ => Iff.rfl⟩
  | eq i j => exact fun σ => ⟨.eq (σ i) (σ j), fun _ _ _ => Iff.rfl⟩
  | neg φ ih =>
    intro σ
    obtain ⟨φ', h⟩ := ih σ
    exact ⟨.neg φ', fun M E e => not_congr (h M E e)⟩
  | and φ ψ ih ih' =>
    intro σ
    obtain ⟨φ', h⟩ := ih σ
    obtain ⟨ψ', h'⟩ := ih' σ
    exact ⟨.and φ' ψ', fun M E e => and_congr (h M E e) (h' M E e)⟩
  | all i φ ih =>
    intro σ
    obtain ⟨k, hk⟩ : ∃ k, ∀ n < bd φ, σ n ≠ k := by
      refine ⟨(Finset.range (bd φ)).sup σ + 1, fun n hn h => ?_⟩
      have := Finset.le_sup (f := σ) (Finset.mem_range.2 hn)
      omega
    obtain ⟨φ', h⟩ := ih (update σ i k)
    refine ⟨.all k φ', fun M E e => forall_congr' fun x => (h M E _).trans ?_⟩
    refine sat_congr E φ _ _ fun n hn => ?_
    by_cases hi : n = i
    · subst hi; simp
    · simp [hi, hk n hn]

abbrev Rl := ∀ M : Type, (M → M → Prop) → (ℕ → M) → Prop

/-- The relation is defined by one formula in all structures. -/
def D (R : Rl) : Prop := ∃ φ : Fm, ∀ M E e, Sat E φ e ↔ R M E e

abbrev R1 := ∀ M : Type, (M → M → Prop) → M → Prop
abbrev R2 := ∀ M : Type, (M → M → Prop) → M → M → Prop
abbrev R3 := ∀ M : Type, (M → M → Prop) → M → M → M → Prop

abbrev D1 (P : R1) : Prop := ∀ i, D fun M E e => P M E (e i)
abbrev D2 (P : R2) : Prop := ∀ i j, D fun M E e => P M E (e i) (e j)
abbrev D3 (P : R3) : Prop := ∀ i j k, D fun M E e => P M E (e i) (e j) (e k)

variable {R Q : Rl}

lemma dC (h : D R) (h' : ∀ M E e, R M E e ↔ Q M E e) : D Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun M E e => (hφ M E e).trans (h' M E e)⟩

lemma dR (h : D R) (σ : ℕ → ℕ) : D fun M E e => R M E (e ∘ σ) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', h'⟩ := ren φ σ
  exact ⟨φ', fun M E e => (h' M E e).trans (hφ M E _)⟩

lemma mk1 {P : R1} (h : D fun M E e => P M E (e 0)) : D1 P := fun i =>
  dR h (fun _ => i)
lemma mk2 {P : R2} (h : D fun M E e => P M E (e 0) (e 1)) : D2 P := fun i j =>
  dR h (cons i fun _ => j)
lemma mk3 {P : R3} (h : D fun M E e => P M E (e 0) (e 1) (e 2)) : D3 P := fun i j k =>
  dR h (cons i (cons j fun _ => k))

lemma dMem (i j : ℕ) : D fun _ E e => E (e i) (e j) := ⟨.mem i j, fun _ _ _ => Iff.rfl⟩
lemma dEq (i j : ℕ) : D fun _ _ e => e i = e j := ⟨.eq i j, fun _ _ _ => Iff.rfl⟩

lemma dNot (h : D R) : D fun M E e => ¬ R M E e := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.neg φ, fun M E e => not_congr (hφ M E e)⟩

lemma dAnd (h : D R) (h' : D Q) : D fun M E e => R M E e ∧ Q M E e := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨.and φ ψ, fun M E e => and_congr (hφ M E e) (hψ M E e)⟩

lemma dOr (h : D R) (h' : D Q) : D fun M E e => R M E e ∨ Q M E e :=
  dC (dNot (dAnd (dNot h) (dNot h'))) fun _ _ _ => by tauto

lemma dImp (h : D R) (h' : D Q) : D fun M E e => R M E e → Q M E e :=
  dC (dNot (dAnd h (dNot h'))) fun _ _ _ => by tauto

lemma dIff (h : D R) (h' : D Q) : D fun M E e => (R M E e ↔ Q M E e) :=
  dC (dAnd (dImp h h') (dImp h' h)) fun _ _ _ => by tauto

/-- Quantifiers: the new variable has number `0`, and the other numbers are shifted. -/
lemma dAll (h : D R) : D fun M E e => ∀ x, R M E (cons x e) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', h'⟩ := ren φ (cons (bd φ) id)
  refine ⟨.all (bd φ) φ', fun M E e => forall_congr' fun x => ((h' M E _).trans ?_).trans
    (hφ M E _)⟩
  refine sat_congr E φ _ _ fun n hn => ?_
  cases n with
  | zero => simp [cons]
  | succ n =>
    have h1 : n ≠ bd φ := by omega
    simp [cons, h1]

lemma dEx (h : D R) : D fun M E e => ∃ x, R M E (cons x e) :=
  dC (dNot (dAll (dNot h))) fun _ _ _ => by push Not; rfl

lemma dP : D3 fun _ E x y p => IsP E x y p :=
  mk3 (dC (dAll (dIff (dMem 0 3) (dOr (dEq 0 1) (dEq 0 2)))) fun _ _ _ => Iff.rfl)
lemma dOP : D3 fun _ E x y z => OP E x y z :=
  mk3 (dC (dEx (dEx (dAnd (dP 2 2 1) (dAnd (dP 2 3 0) (dP 1 0 4))))) fun _ _ _ => Iff.rfl)
lemma dIn : D3 fun _ E f i x => In E f i x :=
  mk3 (dC (dEx (dAnd (dOP 2 3 0) (dMem 0 1))) fun _ _ _ => Iff.rfl)

lemma dOrd : D1 fun _ E a => Ord E a :=
  mk1 (dC (dAnd (dAll (dImp (dMem 0 1) (dAll (dImp (dMem 0 1) (dMem 0 2)))))
    (dAll (dAll (dImp (dMem 1 2) (dImp (dMem 0 2) (dOr (dMem 1 0) (dOr (dEq 1 0) (dMem 0 1))))))))
    fun _ _ _ => Iff.rfl)
lemma dStage : D2 fun _ E α x => InStage E α x :=
  mk2 (dC (dEx (dEx (dAnd (dMem 3 1)
    (dAnd (dAll (dImp (dMem 0 2) (dAll (dImp (dMem 0 1) (dMem 0 3)))))
    (dAnd (dAll (dImp (dMem 0 2) (dEx (dAnd (dMem 0 4) (dIn 2 1 0)))))
    (dAll (dAll (dAll (dAll (dImp (dMem 3 5) (dImp (dMem 2 3) (dImp (dIn 4 3 1)
      (dImp (dIn 4 2 0) (dMem 0 1)))))))))))))) fun _ _ _ => Iff.rfl)
lemma dChoice : D1 fun _ E X => HasChoice E X :=
  mk1 (dC (dEx (dAll (dImp (dMem 0 2) (dImp (dEx (dMem 0 1))
    (dEx (dAnd (dMem 0 1) (dAll (dIff (dIn 3 2 0) (dEq 0 1))))))))) fun _ _ _ => Iff.rfl)
lemma dCA : D1 fun _ E α => ChoiceAt E α :=
  mk1 (dC (dAll (dImp (dAll (dImp (dMem 0 1) (dStage 2 0))) (dChoice 0))) fun _ _ _ => Iff.rfl)
/-- Choice holds at all stages below `α`. -/
lemma dBelow : D1 fun _ E α => ∀ β, E β α → ChoiceAt E β :=
  mk1 (dC (dAll (dImp (dMem 0 1) (dCA 0))) fun _ _ _ => Iff.rfl)

/-! ### Set theory in an arbitrary model of ZF -/

/-- The class `X` is definable with parameters. -/
def Cl {M : Type} (E : M → M → Prop) (X : M → Prop) : Prop :=
  ∃ (φ : Fm) (e : ℕ → M), ∀ q, Sat E φ (cons q e) ↔ X q

section

variable {M : Type} {E : M → M → Prop}

lemma cl (h : D R) (e : ℕ → M) : Cl E fun q => R M E (cons q e) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, e, fun q => hφ M E _⟩

variable (h : ZF E)
include h

lemma sep {X : M → Prop} (hX : Cl E X) (a : M) : ∃ b, ∀ q, E q b ↔ E q a ∧ X q := by
  obtain ⟨φ, e, hφ⟩ := hX
  obtain ⟨b, hb⟩ := h.separation φ (cons a e) 0 a
  refine ⟨b, fun q => ?_⟩
  rw [hb, upd_cons, hφ]

lemma minim {X : M → Prop} (hX : Cl E X) (a : M) (ha : ∃ x, E x a ∧ X x) :
    ∃ x, E x a ∧ X x ∧ ∀ y, E y x → E y a → ¬ X y := by
  obtain ⟨b, hb⟩ := sep h hX a
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy, h1⟩ := h.foundation b ⟨x, (hb x).2 hx⟩
  exact ⟨y, ((hb y).1 hy).1, ((hb y).1 hy).2, fun z hz hza hX => h1 z hz ((hb z).2 ⟨hza, hX⟩)⟩

lemma cyc {x y z : M} (h1 : E x y) (h2 : E y z) (h3 : E z x) : False := by
  obtain ⟨p, hp⟩ := h.pairing x y
  obtain ⟨s, hs⟩ := h.pairing z z
  obtain ⟨t, ht⟩ := h.pairing p s
  obtain ⟨u, hu⟩ := h.union t
  have hU : ∀ q, E q u ↔ q = x ∨ q = y ∨ q = z := by
    intro q
    rw [hu]
    constructor
    · rintro ⟨w, hw, hq⟩
      rcases (ht w).1 hw with rfl | rfl
      · rcases (hp q).1 hq with rfl | rfl <;> simp
      · rcases (hs q).1 hq with rfl | rfl <;> simp
    · rintro (hq | hq | hq)
      · exact ⟨p, (ht p).2 (Or.inl rfl), (hp q).2 (Or.inl hq)⟩
      · exact ⟨p, (ht p).2 (Or.inl rfl), (hp q).2 (Or.inr hq)⟩
      · exact ⟨s, (ht s).2 (Or.inr rfl), (hs q).2 (Or.inl hq)⟩
  obtain ⟨w, hw, hmin⟩ := h.foundation u ⟨x, (hU x).2 (Or.inl rfl)⟩
  rcases (hU w).1 hw with rfl | rfl | rfl
  · exact hmin z h3 ((hU z).2 (Or.inr (Or.inr rfl)))
  · exact hmin x h1 ((hU x).2 (Or.inl rfl))
  · exact hmin y h2 ((hU y).2 (Or.inr (Or.inl rfl)))

lemma irr (x : M) : ¬ E x x := fun hx => cyc h hx hx hx

lemma asym {x y : M} (h1 : E x y) (h2 : E y x) : False := by
  obtain ⟨p, hp⟩ := h.pairing x y
  obtain ⟨w, hw, hmin⟩ := h.foundation p ⟨x, (hp x).2 (Or.inl rfl)⟩
  rcases (hp w).1 hw with rfl | rfl
  · exact hmin y h2 ((hp y).2 (Or.inr rfl))
  · exact hmin x h1 ((hp x).2 (Or.inl rfl))

lemma ord_mem {a b : M} (ha : Ord E a) (hb : E b a) : Ord E b := by
  refine ⟨fun c hc d hd => ?_, fun c d hc hd => ha.2 c d (ha.1 b hb c hc) (ha.1 b hb d hd)⟩
  have hc' := ha.1 b hb c hc
  rcases ha.2 d b (ha.1 c hc' d hd) hb with h1 | rfl | h1
  · exact h1
  · exact (asym h hd hc).elim
  · exact (cyc h hd hc h1).elim

lemma ord_ss {a c : M} (ha : Ord E a) (hc : ∀ x, E x c → ∀ y, E y x → E y c)
    (hs : ∀ x, E x c → E x a) (hne : c ≠ a) : E c a := by
  have hX : Cl E fun q => ¬ E q c := cl (dNot (dMem 0 1)) (fun _ => c)
  obtain ⟨d, hd, hdc, hmin⟩ := minim h hX a (by
    by_contra h1
    push Not at h1
    exact hne (h.ext _ _ fun x => ⟨hs x, h1 x⟩))
  have h1 : d = c := by
    refine h.ext _ _ fun y => ⟨fun hy => not_not.1 (hmin y hy (ha.1 d hd y hy)), fun hy => ?_⟩
    rcases ha.2 y d (hs y hy) hd with h2 | rfl | h2
    · exact h2
    · exact (hdc hy).elim
    · exact (hdc (hc y hy d h2)).elim
  exact h1 ▸ hd

lemma ord_tri {a b : M} (ha : Ord E a) (hb : Ord E b) : E a b ∨ a = b ∨ E b a := by
  obtain ⟨c, hc⟩ := sep h (cl (dMem 0 1) (fun _ => b) : Cl E fun q => E q b) a
  have ht : ∀ x, E x c → ∀ y, E y x → E y c := fun x hx y hy =>
    (hc y).2 ⟨ha.1 x ((hc x).1 hx).1 y hy, hb.1 x ((hc x).1 hx).2 y hy⟩
  by_cases h1 : c = a
  · subst h1
    by_cases h2 : c = b
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (ord_ss h hb ht (fun x hx => ((hc x).1 hx).2) h2)
  · by_cases h2 : c = b
    · subst h2
      exact Or.inr (Or.inr (ord_ss h ha ht (fun x hx => ((hc x).1 hx).1) h1))
    · have h3 := ord_ss h ha ht (fun x hx => ((hc x).1 hx).1) h1
      have h4 := ord_ss h hb ht (fun x hx => ((hc x).1 hx).2) h2
      exact (irr h c ((hc c).2 ⟨h3, h4⟩)).elim

end

/-! ### Elementary embeddings -/

section

variable {M : Type} {E : M → M → Prop} {j : M → M} (hj : Elementary E j)
include hj

lemma el (hR : D R) (e : ℕ → M) : R M E (j ∘ e) ↔ R M E e := by
  obtain ⟨φ, hφ⟩ := hR
  rw [← hφ, ← hφ]
  exact hj φ e

lemma el1 {P : R1} (hP : D1 P) (x : M) : P M E (j x) ↔ P M E x := el hj (hP 0) fun _ => x

lemma el_mem (x y : M) : E (j x) (j y) ↔ E x y := el hj (dMem 0 1) (cons x fun _ => y)

lemma el_inj {x y : M} (h : j x = j y) : x = y :=
  (el hj (dEq 0 1) (cons x fun _ => y)).1 h

lemma crit_mem (h : ZF E) {κ : M} (hκ : Critical E j κ) : E κ (j κ) := by
  obtain ⟨h1, h2, h3⟩ := hκ
  rcases ord_tri h h1 ((el1 hj dOrd κ).2 h1) with h4 | h4 | h4
  · exact h4
  · exact absurd h4.symm h2
  · exact absurd (el_inj hj (h3 _ h4)) h2

lemma up_choice (h : ZF E) {κ : M} (hκ : Critical E j κ) (hc : ∀ α, E α κ → ChoiceAt E α) (n : ℕ) :
    ChoiceAt E (j^[n] κ) ∧ ∀ α, E α (j^[n] κ) → ChoiceAt E α := by
  have h0 : ChoiceAt E κ := (el1 hj dBelow κ).2 hc κ (crit_mem hj h hκ)
  induction n with
  | zero => exact ⟨h0, hc⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ⟨(el1 hj dCA _).2 ih.1, (el1 hj dBelow _).2 ih.2⟩

lemma fixed (h : ZF E) {η : M} (hη : Ord E η) (h1 : ¬ ChoiceAt E η)
    (h2 : ∀ β, E β η → ChoiceAt E β) : j η = η := by
  have h1' : ¬ ChoiceAt E (j η) := fun hc => h1 ((el1 hj dCA η).1 hc)
  have h2' : ∀ β, E β (j η) → ChoiceAt E β := (el1 hj dBelow η).2 h2
  rcases ord_tri h hη ((el1 hj dOrd η).2 hη) with h4 | h4 | h4
  · exact absurd (h2' η h4) h1
  · exact h4.symm
  · exact absurd (h2 _ h4) h1'

lemma above (h : ZF E) {κ η : M} (hκ : Critical E j κ) (hη : Ord E η) (hf : j η = η) :
    E η κ ∨ ∀ n : ℕ, E (j^[n] κ) η := by
  rcases ord_tri h hη hκ.1 with h4 | h4 | h4
  · exact Or.inl h4
  · exact absurd (h4 ▸ hf) hκ.2.1
  · refine Or.inr fun n => ?_
    induction n with
    | zero => exact h4
    | succ n ih =>
      rw [iterate_succ_apply', ← hf]
      exact (el_mem hj _ _).2 ih

end

end Mo439113

open OMA.S_mo_439113 Mo439113 in
theorem OMA.solution : type_of% @OMA.S_mo_439113.main :=
  fun _ _ h _ _ hj hκ => ⟨up_choice hj h hκ, fun _ h1 h2 h3 =>
    ⟨fixed hj h h1 h2 h3, above hj h hκ h1 (fixed hj h h1 h2 h3)⟩⟩
