import OMAStatements.S_mo_378618

/-!
Source: https://mathoverflow.net/questions/378618
Credit: @Kay0k1

The restriction of j to V is a subset of V, so V_(λ+1) sees that j A has the required property,
with the embedding j itself.  By elementarity A has it.
-/

namespace OMA.S_mo_378618

open FirstOrder

/-! ### Definability toolkit -/

section Tool

variable {L : FirstOrder.Language.{0, 0}} {M : Type*} [L.Structure M] {α : Type}

def D (P : (α → M) → Prop) : Prop := ∃ φ : L.Formula α, ∀ v, φ.Realize v ↔ P v

def T (f : (α → M) → M) : Prop := ∃ t : L.Term α, ∀ v, t.realize v = f v

lemma D_imp {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => P v → Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ.imp ψ, fun v => by rw [Language.Formula.realize_imp, h, k]⟩

lemma D_and {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => P v ∧ Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ ⊓ ψ, fun v => by rw [Language.Formula.realize_inf, h, k]⟩

lemma D_or {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => P v ∨ Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ ⊔ ψ, fun v => by rw [Language.Formula.realize_sup, h, k]⟩

lemma D_iff {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => (P v ↔ Q v) := by
  simp only [iff_iff_implies_and_implies]
  exact D_and (D_imp hP hQ) (D_imp hQ hP)

lemma D_not {P : (α → M) → Prop} (hP : D (L := L) P) : D (L := L) fun v => ¬ P v := by
  obtain ⟨φ, h⟩ := hP
  exact ⟨∼φ, fun v => by rw [Language.Formula.realize_not, h]⟩

lemma D_eq {f g : (α → M) → M} (hf : T (L := L) f) (hg : T (L := L) g) :
    D (L := L) fun v => f v = g v := by
  obtain ⟨t, h⟩ := hf; obtain ⟨u, k⟩ := hg
  exact ⟨t.equal u, fun v => by rw [Language.Formula.realize_equal, h, k]⟩

lemma D_allF {β : Type} [Finite β] {P : (α → M) → (β → M) → Prop}
    (hP : D (L := L) (α := α ⊕ β) fun w => P (w ∘ Sum.inl) (w ∘ Sum.inr)) :
    D (L := L) fun v => ∀ x, P v x := by
  obtain ⟨φ, h⟩ := hP
  refine ⟨φ.iAlls β, fun v => ?_⟩
  rw [Language.Formula.realize_iAlls]
  exact forall_congr' fun x => h _

lemma D_exF {β : Type} [Finite β] {P : (α → M) → (β → M) → Prop}
    (hP : D (L := L) (α := α ⊕ β) fun w => P (w ∘ Sum.inl) (w ∘ Sum.inr)) :
    D (L := L) fun v => ∃ x, P v x := by
  have := D_not (D_allF (P := fun v x => ¬ P v x) (D_not hP))
  simpa using this

lemma D_all {P : (α → M) → M → Prop}
    (hP : D (L := L) (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    D (L := L) fun v => ∀ x, P v x := by
  have := D_allF (β := Unit) (P := fun v x => P v (x ())) hP
  convert this using 2 with v
  exact ⟨fun h x => h _, fun h x => h fun _ => x⟩

lemma D_ex {P : (α → M) → M → Prop}
    (hP : D (L := L) (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    D (L := L) fun v => ∃ x, P v x := by
  have := D_not (D_all (P := fun v x => ¬ P v x) (D_not hP))
  simpa using this

lemma D_rel2 (r : L.Relations 2) {f g : (α → M) → M} (hf : T (L := L) f) (hg : T (L := L) g) :
    D (L := L) fun v => Language.Structure.RelMap r ![f v, g v] := by
  obtain ⟨t, h⟩ := hf; obtain ⟨u, k⟩ := hg
  refine ⟨r.formula₂ t u, fun v => ?_⟩
  rw [Language.Formula.realize_rel₂, h, k]

lemma T_var (a : α) : T (L := L) (M := M) fun v => v a := ⟨.var a, fun _ => rfl⟩

lemma T_wk {β : Type} {f : (α → M) → M} (h : T (L := L) f) :
    T (L := L) (α := α ⊕ β) fun w => f (w ∘ Sum.inl) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t.relabel Sum.inl, fun w => by rw [Language.Term.realize_relabel, h]⟩

lemma D_sub {β : Type} {P : (α → M) → Prop} (h : D (L := L) P) (f : α → β) :
    D (L := L) (α := β) fun w => P (w ∘ f) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ.relabel f, fun w => by rw [Language.Formula.realize_relabel, h]⟩

end Tool


section Atoms

variable {M : Type*} [Lset.Structure M] {α : Type}

def me (x y : M) : Prop := FirstOrder.Language.Structure.RelMap (L := Lset) MemRel.mem ![x, y]

def UP (z x y : M) : Prop := ∀ w, me w z ↔ w = x ∨ w = y

def OP (p x y : M) : Prop := ∀ z, me z p ↔ UP z x x ∨ UP z x y

def PI (f x y : M) : Prop := ∃ p, OP p x y ∧ me p f

lemma D_me (a b : α) : D (L := Lset) fun v : α → M => me (v a) (v b) :=
  D_rel2 (L := Lset) (M := M) MemRel.mem (T_var a) (T_var b)

lemma D_eqv (a b : α) : D (L := Lset) fun v : α → M => v a = v b := D_eq (T_var a) (T_var b)

lemma D_UP (z a b : α) : D (L := Lset) fun v : α → M => UP (v z) (v a) (v b) := by
  unfold UP
  repeat' first
    | exact D_me _ _
    | exact D_eqv _ _
    | refine D_ex ?_
    | refine D_all ?_
    | refine D_and ?_ ?_
    | refine D_iff ?_ ?_
    | refine D_or ?_ ?_
    | refine D_not ?_
    | refine D_imp ?_ ?_

lemma D_OP (z a b : α) : D (L := Lset) fun v : α → M => OP (v z) (v a) (v b) := by
  unfold OP
  repeat' first
    | exact D_me _ _
    | exact D_eqv _ _
    | exact D_UP _ _ _
    | refine D_ex ?_
    | refine D_all ?_
    | refine D_and ?_ ?_
    | refine D_iff ?_ ?_
    | refine D_or ?_ ?_
    | refine D_not ?_
    | refine D_imp ?_ ?_

lemma D_PI (z a b : α) : D (L := Lset) fun v : α → M => PI (v z) (v a) (v b) := by
  unfold PI
  repeat' first
    | exact D_me _ _
    | exact D_eqv _ _
    | exact D_OP _ _ _
    | refine D_ex ?_
    | refine D_all ?_
    | refine D_and ?_ ?_
    | refine D_iff ?_ ?_
    | refine D_or ?_ ?_
    | refine D_not ?_
    | refine D_imp ?_ ?_

end Atoms

lemma D_finset {M : Type*} [Lset.Structure M] {α ι : Type} (S : Finset ι) (P : ι → (α → M) → Prop)
    (h : ∀ i, D (L := Lset) (P i)) : D (L := Lset) fun v => ∀ i ∈ S, P i v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤, fun v => by simp⟩
  | insert a S _ ih =>
    have := D_and (h a) ih
    simpa only [Finset.forall_mem_insert] using this

lemma D_fin {M : Type*} [Lset.Structure M] {α : Type} : ∀ (n : ℕ) (P : Fin n → (α → M) → Prop),
    (∀ i, D (L := Lset) (P i)) → D (L := Lset) fun v => ∀ i, P i v := by
  intro n
  induction n with
  | zero => exact fun P _ => ⟨⊤, fun v => by simp⟩
  | succ n ih =>
    intro P h
    have := D_and (h 0) (ih (fun i => P i.succ) fun i => h _)
    simpa only [Fin.forall_fin_succ] using this

section Main

variable {V : ZFSet.{0}} (htr : ∀ x ∈ V, ∀ y ∈ x, y ∈ V)

/-- an element of V as a subset of V -/
def up (x : El V) : SubV V := ⟨x.1, fun y hy => htr x.1 x.2 y hy⟩

/-- satisfaction in (V, B) is first-order over the subsets of V -/
lemma translate : ∀ {n m : ℕ} (φ : Lpred.BoundedFormula (Fin n) m),
    ∃ P : (Fin 2 ⊕ (Fin n ⊕ Fin m) → SubV V) → Prop, D (L := Lset) P ∧
      ∀ (B : SubV V) (v : Fin n → El V) (xs : Fin m → El V),
        @Language.BoundedFormula.Realize _ _ (strP V B.1) _ _ φ v xs ↔
          P (Sum.elim ![⟨V, fun _ h => h⟩, B] (up htr ∘ Sum.elim v xs)) := by
  intro n m φ
  induction φ with
  | falsum => exact ⟨fun _ => False, ⟨⊥, fun _ => Iff.rfl⟩, fun _ _ _ => Iff.rfl⟩
  | equal s t =>
    rcases s with s | ⟨f, _⟩
    swap
    · exact Empty.elim f
    rcases t with t | ⟨f, _⟩
    swap
    · exact Empty.elim f
    refine ⟨fun w => w (Sum.inr s) = w (Sum.inr t), D_eqv _ _, fun B v xs => ?_⟩
    show Sum.elim v xs s = Sum.elim v xs t ↔ up htr (Sum.elim v xs s) = up htr (Sum.elim v xs t)
    constructor
    · intro e; rw [e]
    · intro e; exact Subtype.ext (congrArg (fun a : SubV V => a.1) e)
  | rel r ts =>
    have hv : ∀ i, ∃ s, ts i = .var s := by
      intro i
      rcases ts i with s | ⟨f, _⟩
      · exact ⟨s, rfl⟩
      · exact Empty.elim f
    choose s hs using hv
    have hr : ∀ (B : SubV V) (v : Fin n → El V) xs i,
        @Language.Term.realize _ _ (strP V B.1) _ (Sum.elim v xs) (ts i) = Sum.elim v xs (s i) := by
      intro B v xs i
      rw [hs]; rfl
    cases r with
    | mem =>
      refine ⟨fun w => me (w (Sum.inr (s 0))) (w (Sum.inr (s 1))), D_me _ _, fun B v xs => ?_⟩
      show (@Language.Term.realize _ _ (strP V B.1) _ (Sum.elim v xs) (ts 0)).1 ∈
        (@Language.Term.realize _ _ (strP V B.1) _ (Sum.elim v xs) (ts 1)).1 ↔ _
      rw [hr, hr]
      exact Iff.rfl
    | pred =>
      refine ⟨fun w => me (w (Sum.inr (s 0))) (w (Sum.inl 1)), D_me _ _, fun B v xs => ?_⟩
      show (@Language.Term.realize _ _ (strP V B.1) _ (Sum.elim v xs) (ts 0)).1 ∈ B.1 ↔ _
      rw [hr]
      exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    obtain ⟨P, hP, hP'⟩ := ih1
    obtain ⟨Q, hQ, hQ'⟩ := ih2
    exact ⟨_, D_imp hP hQ, fun B v xs => imp_congr (hP' B v xs) (hQ' B v xs)⟩
  | @all m φ ih =>
    obtain ⟨P, hP, hP'⟩ := ih
    let g : Fin 2 ⊕ (Fin n ⊕ Fin (m + 1)) → (Fin 2 ⊕ (Fin n ⊕ Fin m)) ⊕ Unit :=
      Sum.elim (fun i => Sum.inl (Sum.inl i))
        (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i)))
          (Fin.lastCases (Sum.inr ()) fun i => Sum.inl (Sum.inr (Sum.inr i))))
    refine ⟨fun w => ∀ x, me x (w (Sum.inl 0)) → P (Sum.elim w (fun _ => x) ∘ g), ?_, ?_⟩
    · refine D_all (D_imp (D_me (Sum.inr ()) (Sum.inl (Sum.inl 0))) ?_)
      have := D_sub hP g
      convert this using 3 with w
      funext i
      show Sum.elim (w ∘ Sum.inl) (fun _ => w (Sum.inr ())) (g i) = w (g i)
      rcases g i with i | i <;> rfl
    · intro B v xs
      have key : ∀ x : El V, Sum.elim (Sum.elim ![⟨V, fun _ h => h⟩, B] (up htr ∘ Sum.elim v xs))
          (fun _ : Unit => up htr x) ∘ g =
          Sum.elim ![⟨V, fun _ h => h⟩, B] (up htr ∘ Sum.elim v (Fin.snoc xs x : Fin (m + 1) → _)) := by
        intro x
        funext i
        rcases i with i | i | i
        · rfl
        · rfl
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simp [g]
          · simp [g]
      constructor
      · intro H x hx
        have hx' : x.1 ∈ V := hx
        have := (hP' B v _).1 (H ⟨x.1, hx'⟩)
        rw [← key] at this
        exact this
      · intro H x
        have := H (up htr x) x.2
        rw [key] at this
        exact (hP' B v _).2 this

variable (hpr : ∀ x ∈ V, ∀ y ∈ V, ({x, y} : ZFSet.{0}) ∈ V)

lemma me_iff (x y : SubV V) : me x y ↔ x.1 ∈ y.1 := Iff.rfl

include htr in
lemma sub_ext {x y : SubV V} (h : ∀ z, me z x ↔ me z y) : x = y := by
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  exact ⟨fun hz => (h (up htr ⟨z, x.2 hz⟩)).1 hz, fun hz => (h (up htr ⟨z, y.2 hz⟩)).2 hz⟩

include htr in
lemma UP_iff (z x y : SubV V) (hx : x.1 ∈ V) (hy : y.1 ∈ V) : UP z x y ↔ z.1 = {x.1, y.1} := by
  constructor
  · intro h
    apply ZFSet.ext
    intro w
    rw [ZFSet.mem_pair]
    constructor
    · intro hw
      have hwV := z.2 hw
      by_cases hs : w ⊆ V
      · rcases (h ⟨w, hs⟩).1 hw with e | e
        · exact Or.inl (congrArg Subtype.val e)
        · exact Or.inr (congrArg Subtype.val e)
      · exact absurd (fun a ha => htr w hwV a ha) hs
    · rintro (rfl | rfl)
      · exact (h x).2 (Or.inl rfl)
      · exact (h y).2 (Or.inr rfl)
  · intro h w
    rw [me_iff, h, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]

include htr hpr in
lemma OP_ex (x y : SubV V) (hx : x.1 ∈ V) (hy : y.1 ∈ V) : ∃ p : SubV V, p.1 ∈ V ∧ OP p x y := by
  have h1 := hpr _ hx _ hx
  have h2 := hpr _ hx _ hy
  have h3 := hpr _ h1 _ h2
  refine ⟨up htr ⟨_, h3⟩, h3, fun z => ?_⟩
  rw [UP_iff htr _ _ _ hx hx, UP_iff htr _ _ _ hx hy, me_iff]
  exact ZFSet.mem_pair

include htr hpr in
lemma OP_inj {p x y x' y' : SubV V} (hx : x.1 ∈ V) (hy : y.1 ∈ V) (hx' : x'.1 ∈ V) (hy' : y'.1 ∈ V)
    (h1 : OP p x y) (h2 : OP p x' y') : x = x' ∧ y = y' := by
  have ex : ∀ a b : SubV V, a.1 ∈ V → b.1 ∈ V → ∃ s : SubV V, UP s a b := fun a b ha hb =>
    ⟨up htr ⟨_, hpr _ ha _ hb⟩, (UP_iff htr _ _ _ ha hb).2 rfl⟩
  obtain ⟨s, hs⟩ := ex x x hx hx
  obtain ⟨t, ht⟩ := ex x y hx hy
  obtain ⟨t', ht'⟩ := ex x' y' hx' hy'
  have a1 := (h2 s).1 ((h1 s).2 (Or.inl hs))
  have a2 := (h2 t).1 ((h1 t).2 (Or.inr ht))
  have a3 := (h1 t').1 ((h2 t').2 (Or.inr ht'))
  have ha : x = x' := by
    rcases a1 with a1 | a1
    · have := (hs x').1 ((a1 x').2 (Or.inl rfl)); tauto
    · have := (hs x').1 ((a1 x').2 (Or.inl rfl)); tauto
  subst ha
  refine ⟨rfl, ?_⟩
  have hb : y = x ∨ y = y' := by
    rcases a2 with a2 | a2
    · have := (a2 y).1 ((ht y).2 (Or.inr rfl)); tauto
    · exact (a2 y).1 ((ht y).2 (Or.inr rfl))
  have hb' : y' = x ∨ y' = y := by
    rcases a3 with a3 | a3
    · have := (a3 y').1 ((ht' y').2 (Or.inr rfl)); tauto
    · exact (a3 y').1 ((ht' y').2 (Or.inr rfl))
  rcases hb with hb | hb
  · rcases hb' with hb' | hb'
    · rw [hb, hb']
    · exact hb'.symm
  · exact hb

/-- K codes a map from V to V that is as required for A, κ and u -/
def Theta {ι : Type} (S : Finset ι) {n : ℕ} (P : ι → (Fin 2 → SubV V) → (Fin n → SubV V) → Prop)
    (W A κ u B K : SubV V) : Prop :=
  (∀ x, me x W → ∃ y, me y W ∧ PI K x y) ∧
  (∀ v w : Fin n → SubV V, (∀ i, me (v i) W ∧ me (w i) W ∧ PI K (v i) (w i)) →
    ∀ i ∈ S, (P i ![W, B] v ↔ P i ![W, A] w)) ∧
  (∀ x y y', me x W → me y W → me y' W → PI K x y → PI K x y' → y = y') ∧
  PI K u u ∧ (∀ x, me x u → PI K x x) ∧ ∃ x y, me x κ ∧ me x W ∧ me y W ∧ PI K x y ∧ me x y

lemma D_Theta {ι : Type} (S : Finset ι) {n : ℕ} {P : ι → (Fin 2 → SubV V) → (Fin n → SubV V) → Prop}
    (hP : ∀ i, D (L := Lset) fun w : Fin 2 ⊕ Fin n → SubV V => P i (w ∘ Sum.inl) (w ∘ Sum.inr)) :
    D (L := Lset) fun w : Fin 4 → SubV V => ∃ B K, Theta S P (w 0) (w 1) (w 2) (w 3) B K := by
  unfold Theta
  have hsub : ∀ (i : ι) {α : Type} (a b : α) (f : Fin n → α),
      D (L := Lset) fun w : α → SubV V => P i ![w a, w b] (w ∘ f) := by
    intro i α a b f
    have := D_sub (hP i) (Sum.elim ![a, b] f)
    have e : ∀ w : α → SubV V, ![w a, w b] = (w ∘ Sum.elim ![a, b] f) ∘ Sum.inl := by
      intro w; funext i; fin_cases i <;> rfl
    simp only [e]
    exact this
  refine D_ex (D_ex (D_and ?_ (D_and ?_ (D_and ?_ (D_and ?_ (D_and ?_ ?_))))))
  · exact D_all (D_imp (D_me _ _) (D_ex (D_and (D_me _ _) (D_PI _ _ _))))
  · refine D_allF (D_allF (D_imp (D_fin n _ fun i => ?_) (D_finset S _ fun i => D_iff ?_ ?_)))
    · exact D_and (D_me (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0)))))
        (D_and (D_me (Sum.inr i) (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0)))))
          (D_PI (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inl (Sum.inr i)) (Sum.inr i)))
    · exact hsub i (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0))))
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) fun i => Sum.inl (Sum.inr i)
    · exact hsub i (Sum.inl (Sum.inl (Sum.inl (Sum.inl 0))))
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl 1)))) fun i => Sum.inr i
  · exact D_all (D_all (D_all (D_imp (D_me _ _) (D_imp (D_me _ _) (D_imp (D_me _ _)
      (D_imp (D_PI _ _ _) (D_imp (D_PI _ _ _) (D_eqv _ _))))))))
  · exact D_PI _ _ _
  · exact D_all (D_imp (D_me _ _) (D_PI _ _ _))
  · exact D_ex (D_ex (D_and (D_me _ _) (D_and (D_me _ _) (D_and (D_me _ _)
      (D_and (D_PI _ _ _) (D_me _ _))))))

lemma D_j (j : SubV V ↪ₑ[Lset] SubV V) {α : Type} {P : (α → SubV V) → Prop} (hP : D (L := Lset) P)
    (v : α → SubV V) : P (j ∘ v) ↔ P v := by
  obtain ⟨φ, h⟩ := hP
  rw [← h, ← h]; exact j.map_formula φ v

end Main

end OMA.S_mo_378618

open OMA.S_mo_378618 FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mo_378618.main := by
  classical
  intro V htr hpr j κ hκ hκj u hu hju hfix A n Φ
  let W : SubV V := ⟨V, fun _ h => h⟩
  choose P hP hP' using fun φ : Lpred.Formula (Fin n) => translate (V := V) htr φ
  let f : Fin 2 ⊕ (Fin n ⊕ Fin 0) → Fin 2 ⊕ Fin n := Sum.elim Sum.inl (Sum.elim Sum.inr Fin.elim0)
  let Q : Lpred.Formula (Fin n) → (Fin 2 → SubV V) → (Fin n → SubV V) → Prop :=
    fun φ a b => P φ (Sum.elim a b ∘ f)
  have hQ : ∀ φ, D (L := Lset) fun w : Fin 2 ⊕ Fin n → SubV V =>
      Q φ (w ∘ Sum.inl) (w ∘ Sum.inr) := by
    intro φ
    have := D_sub (hP φ) f
    simpa only [Q, Sum.elim_comp_inl_inr] using this
  have hsat : ∀ φ (B : SubV V) (v : Fin n → El V), SatP V B.1 φ v ↔ Q φ ![W, B] (up htr ∘ v) := by
    intro φ B v
    refine (hP' φ B v default).trans (iff_of_eq (congrArg (P φ) ?_))
    funext i
    rcases i with i | i | i
    · rfl
    · rfl
    · exact i.elim0
  -- elementarity
  have jW : j W = W := by
    have h1 := (D_j j (α := Fin 1) (P := fun w => ∀ x z, me z x → me z (w 0))
      (D_all (D_all (D_imp (D_me _ _) (D_me _ _)))) (fun _ => W)).2 fun x z hz => x.2 hz
    exact sub_ext htr fun z => ⟨fun hz => (j W).2 hz, fun hz => h1 W z hz⟩
  have jme : ∀ x y, me (j x) (j y) ↔ me x y := fun x y =>
    D_j j (α := Fin 2) (P := fun w => me (w 0) (w 1)) (D_me _ _) ![x, y]
  have jV : ∀ x : SubV V, x.1 ∈ V → (j x).1 ∈ V := fun x hx => by
    have : me (j x) (j W) := (jme x W).2 hx
    rwa [jW] at this
  let K : SubV V := ⟨ZFSet.sep (fun p => ∃ x q : SubV V, q.1 = p ∧ x.1 ∈ V ∧ OP q x (j x)) V,
    fun p hp => (ZFSet.mem_sep.1 hp).1⟩
  have hKm : ∀ p : SubV V, me p K ↔ p.1 ∈ V ∧ ∃ x q : SubV V, q.1 = p.1 ∧ x.1 ∈ V ∧ OP q x (j x) := by
    intro p
    show p.1 ∈ ZFSet.sep (fun p => ∃ x q : SubV V, q.1 = p ∧ x.1 ∈ V ∧ OP q x (j x)) V ↔ _
    exact ZFSet.mem_sep
  have hK : ∀ x y : SubV V, x.1 ∈ V → y.1 ∈ V → (PI K x y ↔ y = j x) := by
    intro x y hx hy
    constructor
    · rintro ⟨p, hp, hpK⟩
      obtain ⟨-, x', q, hqp, hx', hq⟩ := (hKm p).1 hpK
      have : q = p := Subtype.ext hqp
      subst this
      obtain ⟨rfl, rfl⟩ := OP_inj htr hpr hx hy hx' (jV x' hx') hp hq
      rfl
    · rintro rfl
      obtain ⟨p, hpV, hp⟩ := OP_ex htr hpr x (j x) hx hy
      exact ⟨p, hp, (hKm p).2 ⟨hpV, x, p, rfl, hx, hp⟩⟩
  have T1 : Theta Φ Q W (j A) (j κ) u A K := by
    refine ⟨fun x hx => ⟨j x, jV x hx, (hK _ _ hx (jV x hx)).2 rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro v w hvw φ _
      have e : w = j ∘ v := funext fun i => (hK _ _ (hvw i).1 (hvw i).2.1).1 (hvw i).2.2
      have := D_j j (hQ φ) (Sum.elim ![W, A] v)
      have e1 : (j ∘ Sum.elim ![W, A] v) ∘ Sum.inl = ![W, j A] := by
        funext i
        fin_cases i
        · exact jW
        · rfl
      rw [e1] at this
      rw [e]
      exact this.symm
    · intro x y y' hx hy hy' h1 h2
      exact ((hK _ _ hx hy).1 h1).trans ((hK _ _ hx hy').1 h2).symm
    · exact (hK _ _ hu hu).2 hju.symm
    · intro x hx
      have hx' : x.1 ∈ V := htr _ hu _ hx
      exact (hK _ _ hx' hx').2 (hfix x hx).symm
    · exact ⟨κ, j κ, hκj, hκ, jV κ hκ, (hK _ _ hκ (jV κ hκ)).2 rfl, hκj⟩
  have T2 := D_j j (D_Theta Φ hQ) ![W, A, κ, u]
  have e0 : (j ∘ ![W, A, κ, u]) 0 = W := jW
  have e3 : (j ∘ ![W, A, κ, u]) 3 = u := hju
  beta_reduce at T2
  rw [e0, e3] at T2
  obtain ⟨B, K', h1, h2, h3, h4, h5, x, y, hxκ, hx, hy, hxy, hxy'⟩ := T2.1 ⟨A, K, T1⟩
  have hk : ∀ x : El V, ∃ y : El V, PI K' (up htr x) (up htr y) := by
    intro x
    obtain ⟨y, hy, h⟩ := h1 (up htr x) x.2
    exact ⟨⟨y.1, hy⟩, h⟩
  choose k hk using hk
  have huniq : ∀ x y : El V, PI K' (up htr x) (up htr y) → k x = y := by
    intro x y h
    have := h3 (up htr x) (up htr (k x)) (up htr y) x.2 (k x).2 y.2 (hk x) h
    exact Subtype.ext (congrArg (fun a : SubV V => a.1) this)
  refine ⟨B, k, fun φ hφ v => ?_, huniq _ _ h4, fun x hx => huniq _ _ (h5 (up htr x) hx),
    ⟨x.1, hx⟩, hxκ, ?_⟩
  · rw [hsat, hsat]
    exact h2 (up htr ∘ v) (up htr ∘ (k ∘ v)) (fun i => ⟨(v i).2, (k (v i)).2, hk (v i)⟩) φ hφ
  · rw [huniq ⟨x.1, hx⟩ ⟨y.1, hy⟩ hxy]
    exact hxy'
