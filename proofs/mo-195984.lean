import OMAStatements.S_mo_195984

open OMA.S_mo_195984 Cardinal FirstOrder

namespace JonssonAux

universe u

theorem not_jonsson_of_finite {κ : Cardinal.{u}} (h : κ < ℵ₀) : ¬ IsJonsson κ := by
  intro hJ
  let L : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, fun _ => Empty⟩
  let str : L.Structure κ.out := { funMap := fun f _ => f.elim, RelMap := fun r _ => r.elim }
  obtain ⟨S, hS, hc⟩ := hJ κ.out (mk_out κ) L (fun _ => inferInstanceAs (Countable Empty)) str
  apply hS
  have hfin : Finite κ.out := by
    rw [← lt_aleph0_iff_finite, mk_out]
    exact h
  have he : #κ.out = #(S : Set κ.out) := by rw [hc, mk_out]
  obtain ⟨e⟩ := Cardinal.eq.1 he
  have hinj : Function.Injective (fun x : κ.out => ((e x : (S : Set κ.out)) : κ.out)) :=
    Subtype.val_injective.comp e.injective
  have hsurj := Finite.surjective_of_injective hinj
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨x, hx⟩ := hsurj y
  rw [← hx]
  exact (e x).2

theorem not_jonsson_aleph0 : ¬ IsJonsson (ℵ₀ : Cardinal.{u}) := by
  intro hJ
  let L : FirstOrder.Language.{0, 0} := ⟨fun _ => Unit, fun _ => Empty⟩
  let str : L.Structure (ULift.{u} ℕ) :=
    { funMap := fun {n} _ x => if h : 0 < n then ⟨(x ⟨0, h⟩).down - 1⟩ else ⟨0⟩
      RelMap := fun r _ => r.elim }
  obtain ⟨S, hS, hc⟩ := hJ (ULift.{u} ℕ) (by simp) L (fun _ => inferInstanceAs (Countable Unit)) str
  apply hS
  have hpred : ∀ m : ℕ, (⟨m⟩ : ULift.{u} ℕ) ∈ S → (⟨m - 1⟩ : ULift.{u} ℕ) ∈ S := by
    intro m hm
    have := S.fun_mem (n := 1) () (fun _ => ⟨m⟩) (fun _ => hm)
    exact this
  have hsub : ∀ k m : ℕ, (⟨m⟩ : ULift.{u} ℕ) ∈ S → (⟨m - k⟩ : ULift.{u} ℕ) ∈ S := by
    intro k
    induction k with
    | zero => intro m hm; exact hm
    | succ k ih =>
      intro m hm
      have := hpred _ (ih m hm)
      rwa [Nat.sub_sub] at this
  have hinf : (S : Set (ULift.{u} ℕ)).Infinite := by
    rw [← Set.infinite_coe_iff, infinite_iff, hc]
  ext ⟨y⟩
  simp only [Set.mem_univ, iff_true]
  have hex : ∃ x ∈ (S : Set (ULift.{u} ℕ)), y ≤ x.down := by
    by_contra hcon
    push Not at hcon
    apply hinf
    apply Set.Finite.subset ((Set.finite_Iio y).image (ULift.up : ℕ → ULift.{u} ℕ))
    intro x hx
    exact ⟨x.down, hcon x hx, rfl⟩
  obtain ⟨⟨x⟩, hx, hxy⟩ := hex
  have := hsub (x - y) x hx
  have h2 : x - (x - y) = y := by
    have : y ≤ x := hxy
    omega
  rw [h2] at this
  exact this

/-- Shift the arity of the function symbols by one. -/
def shiftF (F : ℕ → Type) : ℕ → Type
  | 0 => Empty
  | n + 1 => F n

/-- The language with one more argument in each function symbol. -/
def shiftL (L : FirstOrder.Language.{0, 0}) : FirstOrder.Language.{0, 0} := ⟨shiftF L.Functions, fun _ => Empty⟩

open Classical in
/-- The first argument selects a copy of the algebra on the initial segment below it. -/
noncomputable def shiftFun (L : FirstOrder.Language.{0, 0}) (A B : Type u) [L.Structure A] [LinearOrder B] :
    ∀ {n : ℕ}, shiftF L.Functions n → (Fin n → B) → B
  | 0, f, _ => f.elim
  | n + 1, f, x =>
    if h : Nonempty (Set.Iio (x 0) ≃ A) ∧ ∀ i : Fin n, x i.succ < x 0 then
      ((Classical.choice h.1).symm
        (FirstOrder.Language.Structure.funMap (L := L) (M := A) (n := n) f
          (fun i => Classical.choice h.1 ⟨x i.succ, h.2 i⟩))).1
    else x 0

theorem shiftFun_pos (L : FirstOrder.Language.{0, 0}) (A B : Type u) [L.Structure A] [LinearOrder B] {n : ℕ}
    (f : L.Functions n) (x : Fin (n + 1) → B)
    (h : Nonempty (Set.Iio (x 0) ≃ A) ∧ ∀ i : Fin n, x i.succ < x 0) :
    shiftFun L A B (n := n + 1) f x =
      ((Classical.choice h.1).symm
        (FirstOrder.Language.Structure.funMap (L := L) (M := A) (n := n) f
          (fun i => Classical.choice h.1 ⟨x i.succ, h.2 i⟩))).1 :=
  dif_pos h

theorem jonsson_of_succ {κ : Cardinal.{u}} (hJ : IsJonsson (Order.succ κ)) : IsJonsson κ := by
  classical
  rcases lt_or_ge κ ℵ₀ with hfin | hinf
  · exact absurd hJ (not_jonsson_of_finite (isSuccLimit_aleph0.succ_lt hfin))
  intro A hA L hL str
  by_contra hno
  have hno' : ∀ S : L.Substructure A, #(S : Set A) = κ → (S : Set A) = Set.univ := by
    intro S hS
    by_contra hne
    exact hno ⟨S, hne, hS⟩
  have hB : #(Order.succ κ).ord.ToType = Order.succ κ := mk_ord_toType _
  generalize hBdef : (Order.succ κ).ord.ToType = B at hB
  obtain ⟨lo, wo, hord⟩ : ∃ (_ : LinearOrder B) (_ : WellFoundedLT B), ord #B = Ordinal.type (α := B) (· < ·) := by
    subst hBdef
    exact ⟨inferInstance, inferInstance, by simp⟩
  have hIio : ∀ b : B, #(Set.Iio b) ≤ κ := by
    intro b
    have := mk_Iio_lt b hord
    rw [hB] at this
    exact Order.lt_succ_iff.1 this
  have hIic : ∀ b : B, #(Set.Iic b) ≤ κ := by
    intro b
    have := mk_Iic_lt b hord (by rw [hB]; exact hinf.trans (Order.le_succ κ))
    rw [hB] at this
    exact Order.lt_succ_iff.1 this
  let str' : (shiftL L).Structure B :=
    { funMap := fun {n} f x => shiftFun L A B (n := n) f x
      RelMap := fun r _ => r.elim }
  have hcount : ∀ n, Countable ((shiftL L).Functions n) := by
    intro n
    cases n with
    | zero => exact inferInstanceAs (Countable Empty)
    | succ n => exact hL n
  obtain ⟨X, hX, hXc⟩ := hJ B hB (shiftL L) hcount str'
  apply hX
  ext y
  simp only [Set.mem_univ, iff_true]
  -- choose a large element of X above y
  obtain ⟨T, hTX, hTc⟩ := (le_mk_iff_exists_subset (c := κ) (s := (X : Set B))).1
    (by rw [hXc]; exact Order.le_succ κ)
  have hUc : #((⋃ t ∈ T, Set.Iic t) ∪ Set.Iic y : Set B) ≤ κ := by
    refine (mk_union_le _ _).trans ?_
    have h1 : #(⋃ t ∈ T, Set.Iic t : Set B) ≤ κ := by
      refine (mk_biUnion_le (fun t : B => Set.Iic t) T).trans ?_
      calc #T * ⨆ x : T, #(Set.Iic x.1) ≤ κ * κ := by
            refine mul_le_mul' hTc.le ?_
            exact ciSup_le' (fun x => hIic x.1)
        _ = κ := mul_eq_self hinf
    calc _ ≤ κ + κ := add_le_add h1 (hIic y)
      _ = κ := add_eq_self hinf
  have hex : ∃ a ∈ (X : Set B), a ∉ ((⋃ t ∈ T, Set.Iic t) ∪ Set.Iic y : Set B) := by
    by_contra hcon
    push Not at hcon
    have := (mk_le_mk_of_subset hcon).trans hUc
    rw [hXc] at this
    exact absurd this (not_le.2 (Order.lt_succ κ))
  obtain ⟨a, haX, haU⟩ := hex
  have hya : y < a := by
    by_contra hcon
    exact haU (Or.inr (not_lt.1 hcon))
  have hTa : ∀ t ∈ T, t < a := by
    intro t ht
    by_contra hcon
    exact haU (Or.inl (Set.mem_biUnion ht (not_lt.1 hcon)))
  have hcard : #((X : Set B) ∩ Set.Iio a : Set B) = κ := by
    apply le_antisymm
    · exact (mk_le_mk_of_subset Set.inter_subset_right).trans (hIio a)
    · rw [← hTc]
      exact mk_le_mk_of_subset (fun t ht => ⟨hTX ht, hTa t ht⟩)
  have hne : Nonempty (Set.Iio a ≃ A) := by
    apply Cardinal.eq.1
    rw [hA]
    apply le_antisymm (hIio a)
    conv_lhs => rw [← hcard]
    exact mk_le_mk_of_subset Set.inter_subset_right
  let e : Set.Iio a ≃ A := Classical.choice hne
  let S : L.Substructure A :=
    { carrier := {z : A | (e.symm z).1 ∈ X}
      fun_mem := by
        intro n f x hx
        have hx' : ∀ i, (e.symm (x i)).1 ∈ X := hx
        have key := X.fun_mem (n := n + 1) (show (shiftL L).Functions (n + 1) from f)
          (Fin.cons a (fun i => (e.symm (x i)).1)) (by
            intro i
            refine Fin.cases ?_ ?_ i
            · exact haX
            · intro j; exact hx' j)
        have hval : shiftFun L A B (n := n + 1) f (Fin.cons a (fun i => (e.symm (x i)).1)) =
            (e.symm (FirstOrder.Language.Structure.funMap f x)).1 := by
          have hcond : Nonempty (Set.Iio ((Fin.cons a (fun i => (e.symm (x i)).1) : Fin (n + 1) → B) 0) ≃ A) ∧
              ∀ i : Fin n, (Fin.cons a (fun i => (e.symm (x i)).1) : Fin (n + 1) → B) i.succ <
                (Fin.cons a (fun i => (e.symm (x i)).1) : Fin (n + 1) → B) 0 :=
            ⟨hne, fun i => (e.symm (x i)).2⟩
          refine (shiftFun_pos L A B f _ hcond).trans ?_
          change (e.symm (FirstOrder.Language.Structure.funMap f (fun i => e ⟨(e.symm (x i)).1, _⟩))).1 = _
          congr 3
          funext i
          exact e.apply_symm_apply (x i)
        have key' : shiftFun L A B (n := n + 1) f (Fin.cons a (fun i => (e.symm (x i)).1)) ∈ X := key
        rw [hval] at key'
        exact key' }
  have hScard : #(S : Set A) = κ := by
    rw [← hcard]
    apply Cardinal.mk_congr
    exact
      { toFun := fun z => ⟨(e.symm z.1).1, z.2, (e.symm z.1).2⟩
        invFun := fun b => ⟨e ⟨b.1, b.2.2⟩, by
          change (e.symm (e ⟨b.1, b.2.2⟩)).1 ∈ X
          rw [e.symm_apply_apply]
          exact b.2.1⟩
        left_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
        right_inv := fun b => by
          apply Subtype.ext
          change (e.symm (e ⟨b.1, b.2.2⟩)).1 = b.1
          rw [e.symm_apply_apply] }
  have hSu := hno' S hScard
  have hmem : e ⟨y, hya⟩ ∈ (S : Set A) := by rw [hSu]; trivial
  have hmem' : (e.symm (e ⟨y, hya⟩)).1 ∈ X := hmem
  rw [e.symm_apply_apply] at hmem'
  exact hmem'

theorem singular_of_limit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) (hfix : ¬ IsAlephFixedPoint (ℵ_ α)) :
    (ℵ_ α).IsSingular ∧ ℵ_ α < ℵ_ (ℵ_ α).ord := by
  have hlt : ℵ_ α < ℵ_ (ℵ_ α).ord := lt_of_le_of_ne (le_aleph_ord _) (fun h => hfix h.symm)
  refine ⟨isSingular_aleph_iff.2 ⟨hα, lt_of_le_of_lt (Ordinal.cof_le_card α) ?_⟩, hlt⟩
  by_contra hcon
  have h1 : (ℵ_ α).ord ≤ α := ord_le.2 (not_lt.1 hcon)
  exact absurd (aleph_le_aleph.2 h1) (not_le.2 hlt)

theorem star_of_jonsson (α : Ordinal.{u}) : IsJonsson (ℵ_ α) →
    (∀ μ : Cardinal.{u}, IsAlephFixedPoint μ → ∀ n : ℕ, ℵ_ α ≠ Order.succ^[n] μ) → ∃ κ : Cardinal.{u}, Star κ := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hJ hfix
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with h0 | ⟨β, hβ⟩ | hlim
    · subst h0
      rw [aleph_zero] at hJ
      exact absurd hJ not_jonsson_aleph0
    · have hs : ℵ_ α = Order.succ (ℵ_ β) := by
        rw [succ_aleph, ← hβ, Order.succ_eq_add_one]
      rw [hs] at hJ hfix
      refine ih β (by rw [← hβ]; exact Order.lt_succ β) (jonsson_of_succ hJ) ?_
      intro μ hμ n hn
      apply hfix μ hμ (n + 1)
      rw [Function.iterate_succ_apply', hn]
    · obtain ⟨h1, h2⟩ := singular_of_limit hlim (fun h => hfix _ h 0 rfl)
      exact ⟨_, h1, hJ, h2⟩

theorem aleph_of_jonsson {κ : Cardinal.{u}} (hJ : IsJonsson κ) : ∃ α : Ordinal.{u}, ℵ_ α = κ := by
  have h : ℵ₀ ≤ κ := by
    by_contra hcon
    exact not_jonsson_of_finite (not_le.1 hcon) hJ
  exact mem_range_aleph_iff.2 h

end JonssonAux

open JonssonAux in
theorem OMA.solution : type_of% @OMA.S_mo_195984.main := by
  refine ⟨⟨?_, ?_⟩, fun κ => jonsson_of_succ, ?_, ?_⟩
  · rintro ⟨κ, hs, hJ, hlt⟩
    refine ⟨κ, hJ, ?_⟩
    intro μ hμ n hn
    cases n with
    | zero =>
      have h : κ = μ := hn
      rw [h] at hlt
      exact absurd hμ hlt.ne'
    | succ n =>
      rw [Function.iterate_succ_apply'] at hn
      rw [hn] at hs
      exact not_isSingular_succ _ hs
  · rintro ⟨κ, hJ, hfix⟩
    obtain ⟨α, rfl⟩ := aleph_of_jonsson hJ
    exact star_of_jonsson α hJ hfix
  · intro κ hJ hmin
    obtain ⟨α, rfl⟩ := aleph_of_jonsson hJ
    by_cases hfix : IsAlephFixedPoint (ℵ_ α)
    · exact Or.inr hfix
    left
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with h0 | ⟨β, hβ⟩ | hlim
    · subst h0
      rw [aleph_zero] at hJ
      exact absurd hJ not_jonsson_aleph0
    · have hs : ℵ_ α = Order.succ (ℵ_ β) := by
        rw [succ_aleph, ← hβ, Order.succ_eq_add_one]
      rw [hs] at hJ
      refine absurd (jonsson_of_succ hJ) (hmin _ ?_)
      rw [hs]
      exact Order.lt_succ _
    · obtain ⟨h1, h2⟩ := singular_of_limit hlim hfix
      exact ⟨h1, hJ, h2⟩
  · intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, aleph_zero]
      exact not_jonsson_aleph0
    | succ n ih =>
      intro hJ
      rw [Nat.cast_succ, ← succ_aleph] at hJ
      exact ih (jonsson_of_succ hJ)
