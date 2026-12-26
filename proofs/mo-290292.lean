import OMAStatements.S_mo_290292

/-!
# Well-orderability along the critical sequence of an embedding of V_{λ+2}

Source: https://mathoverflow.net/questions/290292
Credit: @Kay0k1

The calculus of definable relations and the facts on ordered pairs are those of the proof for mo-133684 by
the same author.
-/

namespace Mo290292

open OMA.S_mo_290292 Function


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

/-! ### Well-orders given by chains of initial segments -/

/-- `c` is a family of subsets of `u` that separates points, such that each nonempty subset of `u` has
a least element for the order given by `c`. -/
def Ch {M : Type} (E : M → M → Prop) (c u : M) : Prop :=
  ((∀ a, E a c → ∀ x, E x a → E x u) ∧ ∀ x, E x u → ∃ a, E a c ∧ E x a) ∧
  (∀ x y, E x u → E y u → ¬ x = y → ∃ a, E a c ∧ (E x a ∧ ¬ E y a ∨ E y a ∧ ¬ E x a)) ∧
  ∀ s, (∃ x, E x s) → (∀ x, E x s → E x u) →
    ∃ x, E x s ∧ ∀ y, E y s → ∀ a, E a c → E y a → E x a

def Tr {M : Type} (E : M → M → Prop) (v : M) : Prop := ∀ x, E x v → ∀ y, E y x → E y v

/-- The universe of the well-order `x` contains `z`. -/
def At {M : Type} (E : M → M → Prop) (x z : M) : Prop := ∃ a, Ch E x a ∧ E z a

/-- The universe of `x` is an element of the universe of `y`. -/
def Comp {M : Type} (E : M → M → Prop) (N x y : M) : Prop :=
  ∃ a b, E a N ∧ E b N ∧ Ch E x a ∧ Ch E y b ∧ E a b

/-- `x` is the first element of `O` whose universe contains `z`. -/
def Lev {M : Type} (E : M → M → Prop) (N O x z : M) : Prop :=
  E x O ∧ At E x z ∧ ∀ y, E y O → Comp E N y x → ¬ At E y z

/-- The order on the union of the universes. -/
def LT' {M : Type} (E : M → M → Prop) (N O z z' : M) : Prop :=
  ∃ x x', Lev E N O x z ∧ Lev E N O x' z' ∧
    (Comp E N x x' ∨ x = x' ∧ ∃ a, E a x ∧ E z a ∧ ¬ E z' a)

lemma dCh : D2 fun _ E c u => Ch E c u :=
  mk2 (dC (dAnd
    (dAnd (dAll (dImp (dMem 0 1) (dAll (dImp (dMem 0 1) (dMem 0 3)))))
      (dAll (dImp (dMem 0 2) (dEx (dAnd (dMem 0 2) (dMem 1 0))))))
    (dAnd
      (dAll (dAll (dImp (dMem 1 3) (dImp (dMem 0 3) (dImp (dNot (dEq 1 0)) (dEx (dAnd (dMem 0 3)
        (dOr (dAnd (dMem 2 0) (dNot (dMem 1 0))) (dAnd (dMem 1 0) (dNot (dMem 2 0)))))))))))
      (dAll (dImp (dEx (dMem 0 1)) (dImp (dAll (dImp (dMem 0 1) (dMem 0 3)))
        (dEx (dAnd (dMem 0 1) (dAll (dImp (dMem 0 2) (dAll (dImp (dMem 0 4)
          (dImp (dMem 1 0) (dMem 2 0)))))))))))))
    fun _ _ _ => Iff.rfl)
lemma dTr : D1 fun _ E v => Tr E v :=
  mk1 (dC (dAll (dImp (dMem 0 1) (dAll (dImp (dMem 0 1) (dMem 0 2))))) fun _ _ _ => Iff.rfl)
lemma dAt : D2 fun _ E x z => At E x z :=
  mk2 (dC (dEx (dAnd (dCh 1 0) (dMem 2 0))) fun _ _ _ => Iff.rfl)
lemma dComp : D3 fun _ E N x y => Comp E N x y :=
  mk3 (dC (dEx (dEx (dAnd (dMem 1 2) (dAnd (dMem 0 2) (dAnd (dCh 3 1) (dAnd (dCh 4 0)
    (dMem 1 0))))))) fun _ _ _ => Iff.rfl)
lemma dLev (i j k l : ℕ) : D fun _ E e => Lev E (e i) (e j) (e k) (e l) := by
  have h : D fun _ E e => Lev E (e 0) (e 1) (e 2) (e 3) :=
    dC (dAnd (dMem 2 1) (dAnd (dAt 2 3) (dAll (dImp (dMem 0 2) (dImp (dComp 1 0 3)
      (dNot (dAt 0 4))))))) fun _ _ _ => Iff.rfl
  exact dR h (cons i (cons j (cons k fun _ => l)))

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
omit h in
lemma op_inj {x y x' y' z : M} (h1 : OP E x y z) (h2 : OP E x' y' z) : x = x' ∧ y = y' := by
  obtain ⟨u, v, hu, hv, hz⟩ := h1
  obtain ⟨u', v', hu', hv', hz'⟩ := h2
  have a1 := (hz' u).1 ((hz u).2 (Or.inl rfl))
  have a2 := (hz' v).1 ((hz v).2 (Or.inr rfl))
  have a3 := (hz v').1 ((hz' v').2 (Or.inr rfl))
  have hx : x' = x := by
    rcases a1 with rfl | rfl
    · simpa using (hu x').1 ((hu' x').2 (Or.inl rfl))
    · simpa using (hu x').1 ((hv' x').2 (Or.inl rfl))
  subst hx
  have b1 : y = x' ∨ y = y' := by
    have hy := (hv y).2 (Or.inr rfl)
    rcases a2 with rfl | rfl
    · left; simpa using (hu' y).1 hy
    · exact (hv' y).1 hy
  have b2 : y' = x' ∨ y' = y := by
    have hy := (hv' y').2 (Or.inr rfl)
    rcases a3 with rfl | rfl
    · left; simpa using (hu y').1 hy
    · exact (hv y').1 hy
  refine ⟨rfl, ?_⟩
  rcases b1 with b1 | b1
  · rcases b2 with b2 | b2
    · rw [b1, b2]
    · exact b2.symm
  · exact b1

lemma op_ex (x y : M) : ∃ z, OP E x y z := by
  obtain ⟨u, hu⟩ := h.pairing x x
  obtain ⟨v, hv⟩ := h.pairing x y
  obtain ⟨z, hz⟩ := h.pairing u v
  exact ⟨z, u, v, hu, hv, hz⟩

lemma op_uniq {x y z z' : M} (h1 : OP E x y z) (h2 : OP E x y z') : z = z' := by
  obtain ⟨u, v, hu, hv, hz⟩ := h1
  obtain ⟨u', v', hu', hv', hz'⟩ := h2
  obtain rfl : u = u' := h.ext _ _ fun q => (hu q).trans (hu' q).symm
  obtain rfl : v = v' := h.ext _ _ fun q => (hv q).trans (hv' q).symm
  exact h.ext _ _ fun q => (hz q).trans (hz' q).symm

/-- A definable relation on a set is given by a set of ordered pairs. -/
lemma relset {R : M → M → Prop} (hR : Cl E fun p => ∃ x y, OP E x y p ∧ R x y) (U : M) :
    ∃ r, ∀ x y, E x U → E y U → (In E r x y ↔ R x y) := by
  obtain ⟨P, hP⟩ := h.power U
  obtain ⟨Q, hQ⟩ := h.power P
  obtain ⟨r, hr⟩ := sep h hR Q
  refine ⟨r, fun x y hx hy => ⟨?_, fun hxy => ?_⟩⟩
  · rintro ⟨p, hp, hpr⟩
    obtain ⟨-, x', y', hp', h'⟩ := (hr p).1 hpr
    obtain ⟨rfl, rfl⟩ := op_inj hp hp'
    exact h'
  · obtain ⟨p, hp⟩ := op_ex h x y
    refine ⟨p, hp, (hr p).2 ⟨(hQ p).2 fun q hq => (hP q).2 fun z hz => ?_, x, y, hp, hxy⟩⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hp
    rcases (hab q).1 hq with rfl | rfl
    · rcases (ha z).1 hz with rfl | rfl <;> exact hx
    · rcases (hb z).1 hz with rfl | rfl
      · exact hx
      · exact hy

lemma mk_wo {R : M → M → Prop} (hR : Cl E fun p => ∃ x y, OP E x y p ∧ R x y) {U : M}
    (h1 : ∀ x, E x U → ¬ R x x)
    (h2 : ∀ x y z, E x U → E y U → E z U → R x y → R y z → R x z)
    (h3 : ∀ x y, E x U → E y U → R x y ∨ x = y ∨ R y x)
    (h4 : ∀ s, (∃ x, E x s) → (∀ x, E x s → E x U) → ∃ x, E x s ∧ ∀ y, E y s → ¬ R y x) :
    WellOrderable E U := by
  obtain ⟨r, hr⟩ := relset h hR U
  refine ⟨r, fun x hx => ?_, fun x y z hx hy hz => ?_, fun x y hx hy => ?_, fun s hs hsU => ?_⟩
  · rw [hr x x hx hx]
    exact h1 x hx
  · rw [hr x y hx hy, hr y z hy hz, hr x z hx hz]
    exact h2 x y z hx hy hz
  · rw [hr x y hx hy, hr y x hy hx]
    exact h3 x y hx hy
  · obtain ⟨x, hx, hm⟩ := h4 s hs hsU
    refine ⟨x, hx, fun y hy => ?_⟩
    rw [hr y x (hsU y hy) (hsU x hx)]
    exact hm y hy

lemma ch_eq {c u u' : M} (h1 : Ch E c u) (h2 : Ch E c u') : u = u' := by
  refine h.ext _ _ fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨a, ha, hxa⟩ := h1.1.2 x hx
    exact h2.1.1 a ha x hxa
  · obtain ⟨a, ha, hxa⟩ := h2.1.2 x hx
    exact h1.1.1 a ha x hxa

omit h in
lemma ch_tot {c u x y : M} (hc : Ch E c u) (hx : E x u) (hy : E y u) :
    (∃ a, E a c ∧ E x a ∧ ¬ E y a) ∨ x = y ∨ ∃ a, E a c ∧ E y a ∧ ¬ E x a := by
  by_cases hxy : x = y
  · exact Or.inr (Or.inl hxy)
  · obtain ⟨a, ha, h1 | h1⟩ := hc.2.1 x y hx hy hxy
    · exact Or.inl ⟨a, ha, h1⟩
    · exact Or.inr (Or.inr ⟨a, ha, h1⟩)

lemma ch_tr {c u x y z : M} (hc : Ch E c u) (hx : E x u) (hy : E y u)
    (h1 : ∃ a, E a c ∧ E x a ∧ ¬ E y a) (h2 : ∃ a, E a c ∧ E y a ∧ ¬ E z a) :
    ∃ a, E a c ∧ E x a ∧ ¬ E z a := by
  obtain ⟨a, ha, hxa, hya⟩ := h1
  obtain ⟨b, hb, hyb, hzb⟩ := h2
  obtain ⟨p, hp⟩ := h.pairing x y
  obtain ⟨m, hm, hmin⟩ := hc.2.2 p ⟨x, (hp x).2 (Or.inl rfl)⟩ fun q hq => by
    rcases (hp q).1 hq with rfl | rfl
    · exact hx
    · exact hy
  rcases (hp m).1 hm with rfl | rfl
  · exact ⟨b, hb, hmin y ((hp y).2 (Or.inr rfl)) b hb hyb, hzb⟩
  · exact absurd (hmin x ((hp x).2 (Or.inl rfl)) a ha hxa) hya

lemma ch_wo {c u : M} (hc : Ch E c u) : WellOrderable E u := by
  refine mk_wo h (R := fun x y => ∃ a, E a c ∧ E x a ∧ ¬ E y a)
    (cl (dEx (dEx (dAnd (dOP 1 0 2) (dEx (dAnd (dMem 0 4) (dAnd (dMem 2 0) (dNot (dMem 1 0))))))))
      fun _ => c) ?_ ?_ ?_ ?_
  · rintro x - ⟨a, -, h1, h2⟩
    exact h2 h1
  · exact fun x y z hx hy _ h1 h2 => ch_tr h hc hx hy h1 h2
  · exact fun x y hx hy => ch_tot hc hx hy
  · intro s hs hsu
    obtain ⟨m, hm, hmin⟩ := hc.2.2 s hs hsu
    refine ⟨m, hm, ?_⟩
    rintro y hy ⟨a, ha, h1, h2⟩
    exact h2 (hmin y hy a ha h1)

/-- Each well-orderable set has a well-order given by initial segments. -/
lemma wo_ch {u : M} (hu : WellOrderable E u) : ∃ c, Ch E c u := by
  obtain ⟨r, irr, tr, tot, wf⟩ := hu
  obtain ⟨P, hP⟩ := h.power u
  obtain ⟨c, hc⟩ := sep h (X := fun q => ∀ x y, E x q → E y u → In E r y x → E y q)
      (cl (dAll (dAll (dImp (dMem 1 2) (dImp (dMem 0 3) (dImp (dIn 4 0 1)
    (dMem 0 2)))))) (cons u fun _ => r)) P
  have seg : ∀ x, E x u → ∃ a, E a c ∧ ∀ z, E z a ↔ E z u ∧ (z = x ∨ In E r z x) := by
    intro x hx
    obtain ⟨a, ha⟩ := sep h (X := fun z => z = x ∨ In E r z x)
      (cl (dOr (dEq 0 1) (dIn 2 0 1)) (cons x fun _ => r)) u
    refine ⟨a, (hc a).2 ⟨(hP a).2 fun z hz => ((ha z).1 hz).1, fun z y hz hy hyz => ?_⟩, ha⟩
    obtain ⟨hzu, h1 | h1⟩ := (ha z).1 hz
    · subst h1
      exact (ha y).2 ⟨hy, Or.inr hyz⟩
    · exact (ha y).2 ⟨hy, Or.inr (tr y z x hy hzu hx hyz h1)⟩
  have sep' : ∀ x y, E x u → E y u → In E r x y → ∃ a, E a c ∧ E x a ∧ ¬ E y a := by
    intro x y hx hy hxy
    obtain ⟨a, ha, ha'⟩ := seg x hx
    refine ⟨a, ha, (ha' x).2 ⟨hx, Or.inl rfl⟩, fun hya => ?_⟩
    obtain ⟨-, h1 | h1⟩ := (ha' y).1 hya
    · subst h1
      exact irr y hy hxy
    · exact irr x hx (tr x y x hx hy hx hxy h1)
  refine ⟨c, ⟨fun a ha => (hP a).1 ((hc a).1 ha).1, fun x hx => ?_⟩, fun x y hx hy hxy => ?_,
    fun s hs hsu => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := seg x hx
    exact ⟨a, ha, (ha' x).2 ⟨hx, Or.inl rfl⟩⟩
  · rcases tot x y hx hy with h1 | h1 | h1
    · obtain ⟨a, ha, h2⟩ := sep' x y hx hy h1
      exact ⟨a, ha, Or.inl h2⟩
    · exact absurd h1 hxy
    · obtain ⟨a, ha, h2⟩ := sep' y x hy hx h1
      exact ⟨a, ha, Or.inr h2⟩
  · obtain ⟨m, hm, hmin⟩ := wf s hs hsu
    refine ⟨m, hm, fun y hy a ha hya => ?_⟩
    rcases tot m y (hsu m hm) (hsu y hy) with h1 | h1 | h1
    · exact ((hc a).1 ha).2 y m hya (hsu m hm) h1
    · exact h1 ▸ hya
    · exact absurd h1 (hmin y hy)

/-! ### Orbits -/

lemma orbit_ex {N J v : M} (hJ : ∀ x y, In E J x y → E y N) (hv : E v N) :
    ∃ O, Orbit E J v O ∧ ∀ x, E x O → E x N := by
  obtain ⟨O, hO⟩ := sep h (X := fun x => ∀ A, E v A → (∀ x y, E x A → In E J x y → E y A) → E x A)
      (cl (dAll (dImp (dMem 2 0) (dImp (dAll (dAll (dImp (dMem 1 2)
    (dImp (dIn 5 1 0) (dMem 0 2))))) (dMem 1 0)))) (cons v fun _ => J)) N
  refine ⟨O, ⟨(hO v).2 ⟨hv, fun A hA _ => hA⟩, fun x y hx hxy => ?_, fun A hA hA' x hx =>
    ((hO x).1 hx).2 A hA hA'⟩, fun x hx => ((hO x).1 hx).1⟩
  exact (hO y).2 ⟨hJ x y hxy, fun A hA hA' => hA' x y (((hO x).1 hx).2 A hA hA') hxy⟩

lemma orbit_ind {J v O : M} (hO : Orbit E J v O) {X : M → Prop} (hX : Cl E X) (h0 : X v)
    (h1 : ∀ x y, E x O → X x → In E J x y → X y) : ∀ x, E x O → X x := by
  obtain ⟨A, hA⟩ := sep h hX O
  intro x hx
  exact ((hA x).1 (hO.2.2 A ((hA v).2 ⟨hO.1, h0⟩) (fun x y hx hxy =>
    (hA y).2 ⟨hO.2.1 x y ((hA x).1 hx).1 hxy, h1 x y ((hA x).1 hx).1 ((hA x).1 hx).2 hxy⟩) x hx)).2

end

/-! ### The structure formed by the elements of `N` -/

lemma el {M : Type} {E : M → M → Prop} {j : M → M} (hj : Elementary E j) (hR : D R) (e : ℕ → M) :
    R M E (j ∘ e) ↔ R M E e := by
  obtain ⟨φ, hφ⟩ := hR
  rw [← hφ, ← hφ]
  exact hj φ e

section

variable {M : Type} {E : M → M → Prop} {N : M} (hN : ∀ x, E x N → ∀ y, E y x → E y N)
include hN

lemma ch_abs (hS : ∀ x y, E x N → (∀ z, E z y → E z x) → E y N) (c u : {x // E x N}) :
    Ch (Rel E N) c u ↔ Ch E c.1 u.1 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨fun a ha x hx => ?_, fun x hx => ?_⟩, fun x y hx hy hxy => ?_, fun s hs hsu => ?_⟩
    · have haN := hN _ c.2 a ha
      exact h1 ⟨a, haN⟩ ha ⟨x, hN _ haN x hx⟩ hx
    · obtain ⟨a, ha, hxa⟩ := h2 ⟨x, hN _ u.2 x hx⟩ hx
      exact ⟨a.1, ha, hxa⟩
    · obtain ⟨a, ha, h'⟩ := h3 ⟨x, hN _ u.2 x hx⟩ ⟨y, hN _ u.2 y hy⟩ hx hy
        fun e => hxy (congrArg Subtype.val e)
      exact ⟨a.1, ha, h'⟩
    · obtain ⟨x0, hx0⟩ := hs
      obtain ⟨x, hx, hm⟩ := h4 ⟨s, hS u.1 s u.2 hsu⟩ ⟨⟨x0, hN _ u.2 x0 (hsu x0 hx0)⟩, hx0⟩
        fun x hx => hsu x.1 hx
      exact ⟨x.1, hx, fun y hy a ha hya =>
        hm ⟨y, hN _ u.2 y (hsu y hy)⟩ hy ⟨a, hN _ c.2 a ha⟩ ha hya⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨fun a ha x hx => h1 a.1 ha x.1 hx, fun x hx => ?_⟩, fun x y hx hy hxy => ?_,
      fun s hs hsu => ?_⟩
    · obtain ⟨a, ha, hxa⟩ := h2 x.1 hx
      exact ⟨⟨a, hN _ c.2 a ha⟩, ha, hxa⟩
    · obtain ⟨a, ha, h'⟩ := h3 x.1 y.1 hx hy fun e => hxy (Subtype.ext e)
      exact ⟨⟨a, hN _ c.2 a ha⟩, ha, h'⟩
    · obtain ⟨x0, hx0⟩ := hs
      obtain ⟨x, hx, hm⟩ := h4 s.1 ⟨x0.1, hx0⟩ fun x hx => hsu ⟨x, hN _ s.2 x hx⟩ hx
      exact ⟨⟨x, hN _ s.2 x hx⟩, hx, fun y hy a ha hya => hm y.1 hy a.1 ha hya⟩

lemma tr_abs (v : {x // E x N}) : Tr (Rel E N) v ↔ Tr E v.1 := by
  constructor
  · intro h x hx y hy
    have hxN := hN _ v.2 x hx
    exact h ⟨x, hxN⟩ hx ⟨y, hN _ hxN y hy⟩ hy
  · exact fun h x hx y hy => h x.1 hx y.1 hy

end

/-! ### The union of the critical sequence -/

section

variable {M : Type} {E : M → M → Prop} (h : ZF E) {N J : M} {j : {x // E x N} → {x // E x N}}
  (hN : ∀ x, E x N → ∀ y, E y x → E y N)
  (hS : ∀ x y, E x N → (∀ z, E z y → E z x) → E y N)
  (hJ : ∀ x y, In E J x y ↔ ∃ (hx : E x N) (hy : E y N), j ⟨x, hx⟩ = ⟨y, hy⟩)
  (hj : Elementary (Rel E N) j)

include hj in
lemma el_mem (x y : {x // E x N}) : E (j x).1 (j y).1 ↔ E x.1 y.1 :=
  el hj (dMem 0 1) (cons x fun _ => y)

include hN hS hj in
lemma el_ch (c u : {x // E x N}) : Ch E (j c).1 (j u).1 ↔ Ch E c.1 u.1 := by
  rw [← ch_abs hN hS, ← ch_abs hN hS]
  exact el hj (dCh 0 1) (cons c fun _ => u)

include hN hj in
lemma el_tr (v : {x // E x N}) : Tr E (j v).1 ↔ Tr E v.1 := by
  rw [← tr_abs hN, ← tr_abs hN]
  exact el hj (dTr 0) fun _ => v

include hJ in
lemma graph_j (x : {x // E x N}) : In E J x.1 (j x).1 := (hJ _ _).2 ⟨x.2, (j x).2, rfl⟩

include hJ in
lemma of_graph {x y : M} (hxy : In E J x y) : ∃ hx : E x N, y = (j ⟨x, hx⟩).1 := by
  obtain ⟨hx, hy, e⟩ := (hJ x y).1 hxy
  exact ⟨hx, by rw [e]⟩

variable {v w : {x // E x N}} (hvt : Tr E v.1) (hvj : E v.1 (j v).1) (hw : Ch E w.1 v.1)
  {O : M} (hO : Orbit E J w.1 O)

include h hN hS hJ hj hvt hvj hw hO

/-- Each element of the orbit is a well-order of a transitive set, which contains `v` as an element
except for the first one. -/
lemma good : ∀ x, E x O → ∃ a, E a N ∧ Ch E x a ∧ Tr E a ∧ (x = w.1 ∨ E v.1 a) := by
  refine orbit_ind h hO (cl (dEx (dAnd (dMem 0 4) (dAnd (dCh 1 0) (dAnd (dTr 0)
    (dOr (dEq 1 2) (dMem 3 0)))))) (cons w.1 (cons v.1 fun _ => N)))
    ⟨v.1, v.2, hw, hvt, Or.inl rfl⟩ ?_
  rintro x y - ⟨a, haN, hxa, hat, hc⟩ hxy
  obtain ⟨hx, rfl⟩ := of_graph hJ hxy
  have hat' : Tr E (j ⟨a, haN⟩).1 := (el_tr hN hj ⟨a, haN⟩).2 hat
  refine ⟨(j ⟨a, haN⟩).1, (j ⟨a, haN⟩).2, (el_ch hN hS hj ⟨x, hx⟩ ⟨a, haN⟩).2 hxa, hat',
    Or.inr ?_⟩
  rcases hc with rfl | hc
  · have e : (⟨a, haN⟩ : {x // E x N}) = v := Subtype.ext (ch_eq h hxa hw)
    rw [e]
    exact hvj
  · exact hat' _ ((el_mem hj v ⟨a, haN⟩).2 hc) _ hvj

lemma first {y : M} (hy : E y O) : w.1 = y ∨ Comp E N w.1 y := by
  obtain ⟨a, haN, hya, -, hc⟩ := good h hN hS hJ hj hvt hvj hw hO y hy
  rcases hc with rfl | hc
  · exact Or.inl rfl
  · exact Or.inr ⟨v.1, a, v.2, haN, hw, hya, hc⟩

omit h hN hS hvt hvj hw hO in
lemma comp_j (hN : ∀ x, E x N → ∀ y, E y x → E y N)
    (hS : ∀ x y, E x N → (∀ z, E z y → E z x) → E y N) {x y x' y' : M} (hx : In E J x x')
    (hy : In E J y y') (hxy : Comp E N x y) : Comp E N x' y' := by
  obtain ⟨hxN, rfl⟩ := of_graph hJ hx
  obtain ⟨hyN, rfl⟩ := of_graph hJ hy
  obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := hxy
  exact ⟨(j ⟨a, ha⟩).1, (j ⟨b, hb⟩).1, (j ⟨a, ha⟩).2, (j ⟨b, hb⟩).2,
    (el_ch hN hS hj ⟨x, hxN⟩ ⟨a, ha⟩).2 h1, (el_ch hN hS hj ⟨y, hyN⟩ ⟨b, hb⟩).2 h2,
    (el_mem hj ⟨a, ha⟩ ⟨b, hb⟩).2 h3⟩

lemma tri : ∀ x, E x O → ∀ y, E y O → Comp E N x y ∨ x = y ∨ Comp E N y x := by
  have hpred : ∀ y, E y O → y = w.1 ∨ ∃ x, E x O ∧ In E J x y :=
    orbit_ind h hO (cl (dOr (dEq 0 1) (dEx (dAnd (dMem 0 3) (dIn 4 0 1))))
      (cons w.1 (cons O fun _ => J))) (Or.inl rfl) fun x y hx _ hxy => Or.inr ⟨x, hx, hxy⟩
  have hf := fun {y : M} (hy : E y O) => first h hN hS hJ hj hvt hvj hw hO hy
  refine orbit_ind h hO (cl (dAll (dImp (dMem 0 2) (dOr (dComp 3 1 0) (dOr (dEq 1 0)
    (dComp 3 0 1))))) (cons O fun _ => N)) ?_ ?_
  · intro y hy
    rcases hf hy with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
  · intro x x' hx ih hxx' y hy
    rcases hpred y hy with rfl | ⟨y', hy', hyy'⟩
    · rcases hf (hO.2.1 x x' hx hxx') with h1 | h1
      · exact Or.inr (Or.inl h1.symm)
      · exact Or.inr (Or.inr h1)
    · rcases ih y' hy' with h1 | h1 | h1
      · exact Or.inl (comp_j hJ hj hN hS hxx' hyy' h1)
      · subst h1
        obtain ⟨h1, rfl⟩ := of_graph hJ hxx'
        obtain ⟨h2, rfl⟩ := of_graph hJ hyy'
        exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (comp_j hJ hj hN hS hyy' hxx' h1))

lemma comp_tr {x y z : M} (hz : E z O) (h1 : Comp E N x y) (h2 : Comp E N y z) : Comp E N x z := by
  obtain ⟨a, b, ha, hb, hxa, hyb, hab⟩ := h1
  obtain ⟨b', c, hb', hc, hyb', hzc, hbc⟩ := h2
  obtain ⟨c', hc', hzc', hct, -⟩ := good h hN hS hJ hj hvt hvj hw hO z hz
  obtain rfl := ch_eq h hyb hyb'
  obtain rfl := ch_eq h hzc hzc'
  exact ⟨a, c, ha, hc, hxa, hzc, hct b hbc a hab⟩

omit hN hS hJ hj hvt hvj hw hO in
lemma comp_irr {x : M} (h1 : Comp E N x x) : False := by
  obtain ⟨a, b, -, -, hxa, hxb, hab⟩ := h1
  obtain rfl := ch_eq h hxa hxb
  exact irr h a hab

lemma lev_ex {x z : M} (hx : E x O) (hz : At E x z) : ∃ y, Lev E N O y z := by
  obtain ⟨a, haN, hxa, -, -⟩ := good h hN hS hJ hj hvt hvj hw hO x hx
  obtain ⟨a', hxa', hza⟩ := hz
  obtain rfl := ch_eq h hxa hxa'
  obtain ⟨b, hbN, ⟨y, hy, hyb, hzb⟩, hmin⟩ := minim h (X := fun a => ∃ y, E y O ∧ Ch E y a ∧ E z a)
      (cl (dEx (dAnd (dMem 0 2) (dAnd (dCh 0 1)
    (dMem 3 1)))) (cons O fun _ => z)) N
    ⟨a, haN, x, hx, hxa, hza⟩
  refine ⟨y, hy, ⟨b, hyb, hzb⟩, ?_⟩
  rintro y' hy' ⟨c, d, hcN, hdN, h1, h2, h3⟩ ⟨c', h4, h5⟩
  obtain rfl := ch_eq h hyb h2
  obtain rfl := ch_eq h h1 h4
  exact hmin c h3 hcN ⟨y', hy', h1, h5⟩

lemma lev_uniq {x y z : M} (hx : Lev E N O x z) (hy : Lev E N O y z) : x = y := by
  rcases tri h hN hS hJ hj hvt hvj hw hO x hx.1 y hy.1 with h1 | h1 | h1
  · exact absurd hx.2.1 (hy.2.2 x hx.1 h1)
  · exact h1
  · exact absurd hy.2.1 (hx.2.2 y hy.1 h1)

lemma union_wo {U : M} (hU : ∀ z, E z U → ∃ x, E x O ∧ At E x z) : WellOrderable E U := by
  have hlev : ∀ z, E z U → ∃ x, Lev E N O x z := fun z hz => by
    obtain ⟨x, hx, hxz⟩ := hU z hz
    exact lev_ex h hN hS hJ hj hvt hvj hw hO hx hxz
  have hun := fun {x y z : M} (h1 : Lev E N O x z) (h2 : Lev E N O y z) =>
    lev_uniq h hN hS hJ hj hvt hvj hw hO h1 h2
  refine mk_wo h (R := LT' E N O) (cl (dEx (dEx (dAnd (dOP 1 0 2) (dEx (dEx (dAnd (dLev 5 6 1 3)
    (dAnd (dLev 5 6 0 2) (dOr (dComp 5 1 0) (dAnd (dEq 1 0) (dEx (dAnd (dMem 0 2)
      (dAnd (dMem 4 0) (dNot (dMem 3 0)))))))))))))) (cons N fun _ => O)) ?_ ?_ ?_ ?_
  · rintro z - ⟨x, x', h1, h2, h3⟩
    obtain rfl := hun h1 h2
    rcases h3 with h3 | ⟨-, a, -, h3, h4⟩
    · exact comp_irr h h3
    · exact h4 h3
  · rintro z1 z2 z3 - - - ⟨x1, x2, l1, l2, h1⟩ ⟨x2', x3, l2', l3, h2⟩
    obtain rfl := hun l2 l2'
    refine ⟨x1, x3, l1, l3, ?_⟩
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨rfl, -⟩
      · exact Or.inl (comp_tr h hN hS hJ hj hvt hvj hw hO l3.1 h1 h2)
      · exact Or.inl h1
    · rcases h2 with h2 | ⟨rfl, h2⟩
      · exact Or.inl h2
      · obtain ⟨a, ha, hz1⟩ := l1.2.1
        obtain ⟨b, hb, hz2⟩ := l2.2.1
        obtain rfl := ch_eq h ha hb
        exact Or.inr ⟨rfl, ch_tr h ha hz1 hz2 h1 h2⟩
  · intro z z' hz hz'
    obtain ⟨x, hx⟩ := hlev z hz
    obtain ⟨x', hx'⟩ := hlev z' hz'
    rcases tri h hN hS hJ hj hvt hvj hw hO x hx.1 x' hx'.1 with h1 | h1 | h1
    · exact Or.inl ⟨x, x', hx, hx', Or.inl h1⟩
    · subst h1
      obtain ⟨a, ha, hza⟩ := hx.2.1
      obtain ⟨b, hb, hzb⟩ := hx'.2.1
      obtain rfl := ch_eq h ha hb
      rcases ch_tot ha hza hzb with h2 | h2 | h2
      · exact Or.inl ⟨x, x, hx, hx', Or.inr ⟨rfl, h2⟩⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨x, x, hx', hx, Or.inr ⟨rfl, h2⟩⟩)
    · exact Or.inr (Or.inr ⟨x', x, hx', hx, Or.inl h1⟩)
  · rintro s ⟨z0, hz0⟩ hsU
    have hchN : ∀ x a, E x O → Ch E x a → E a N := fun x a hx hxa => by
      obtain ⟨a', ha', hxa', -, -⟩ := good h hN hS hJ hj hvt hvj hw hO x hx
      exact ch_eq h hxa hxa' ▸ ha'
    obtain ⟨x0, hx0⟩ := hlev z0 (hsU z0 hz0)
    obtain ⟨a0, ha0, -⟩ := hx0.2.1
    obtain ⟨a, haN, ⟨z, x, hzs, hxz, hxa⟩, hmin⟩ := minim h (X := fun a => ∃ z x, E z s ∧ Lev E N O x z ∧ Ch E x a)
      (cl (dEx (dEx (dAnd (dMem 1 3)
      (dAnd (dLev 4 5 0 1) (dCh 0 2))))) (cons s (cons N fun _ => O))) N
      ⟨a0, hchN x0 a0 hx0.1 ha0, z0, x0, hz0, hx0, ha0⟩
    obtain ⟨s', hs'⟩ := sep h (X := fun z => Lev E N O x z)
      (cl (dLev 1 2 3 0) (cons N (cons O fun _ => x))) s
    obtain ⟨m, hm, hmm⟩ := hxa.2.2 s' ⟨z, (hs' z).2 ⟨hzs, hxz⟩⟩ fun q hq => by
      obtain ⟨b, hb, hqb⟩ := ((hs' q).1 hq).2.2.1
      exact ch_eq h hb hxa ▸ hqb
    obtain ⟨hms, hxm⟩ := (hs' m).1 hm
    refine ⟨m, hms, ?_⟩
    rintro y hy ⟨x1, x2, l1, l2, h1⟩
    obtain rfl := hun hxm l2
    rcases h1 with ⟨c, d, hcN, -, h2, h3, h4⟩ | ⟨rfl, b, hb, h2, h3⟩
    · obtain rfl := ch_eq h hxa h3
      exact hmin c h4 hcN ⟨y, x1, hy, l1, h2⟩
    · exact h3 (hmm y ((hs' y).2 ⟨hy, l1⟩) b hb h2)

end

end Mo290292

open OMA.S_mo_290292 Mo290292 in
theorem OMA.solution : type_of% @OMA.S_mo_290292.main := by
  intro M E h N J j hN hS hJ hj v hvt hvc hvj hwo
  have h1 : ∀ u : {x // E x N}, Rel E N u v → ∃ c, Ch (Rel E N) c u := by
    intro u hu
    obtain ⟨c, hc⟩ := wo_ch h (hwo u.1 hu)
    exact ⟨⟨c, hN _ v.2 c (hvc u.1 c hu hc.1.1)⟩, (ch_abs hN hS _ u).2 hc⟩
  have hD : D fun _ E e => ∀ u, E u (e 0) → ∃ c, Ch E c u :=
    dAll (dImp (dMem 0 1) (dEx (dCh 0 1)))
  obtain ⟨w, hw⟩ := (el hj hD fun _ => v).2 h1 v hvj
  have hw' : Ch E w.1 v.1 := (ch_abs hN hS w v).1 hw
  refine ⟨ch_wo h hw', ?_⟩
  have hJN : ∀ x y, In E J x y → E y N := fun x y hxy => by
    obtain ⟨-, hy, -⟩ := (hJ x y).1 hxy
    exact hy
  obtain ⟨O, hO, hON⟩ := orbit_ex h hJN w.2
  obtain ⟨O', hO', hON'⟩ := orbit_ex h hJN v.2
  obtain ⟨U, hU⟩ := h.union O'
  refine ⟨O', U, hO', hU, union_wo h hN hS hJ hj hvt hvj hw' hO fun z hz => ?_⟩
  obtain ⟨y, hy, hzy⟩ := (hU z).1 hz
  have key : ∀ y, E y O' → ∃ x, E x O ∧ Ch E x y := by
    refine orbit_ind h hO' (cl (dEx (dAnd (dMem 0 2) (dCh 0 1))) fun _ => O) ⟨w.1, hO.1, hw'⟩ ?_
    rintro y y' - ⟨x, hx, hxy⟩ hyy'
    obtain ⟨hyN, rfl⟩ := of_graph hJ hyy'
    exact ⟨(j ⟨x, hON x hx⟩).1, hO.2.1 _ _ hx (graph_j hJ ⟨x, hON x hx⟩),
      (el_ch hN hS hj ⟨x, hON x hx⟩ ⟨y, hyN⟩).2 hxy⟩
  obtain ⟨x, hx, hxy⟩ := key y hy
  exact ⟨x, hx, y, hxy, hzy⟩
