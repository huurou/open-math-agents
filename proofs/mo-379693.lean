import OMAStatements.S_mo_379693

open OMA.S_mo_379693

namespace P379693

open FirstOrder FirstOrder.Language Cardinal Ordinal

/-! Combinatorics: a family of increasing sequences that no nontrivial increasing map preserves -/

theorem exists_card (d : Ordinal.{0}) :
    ∃ m : Cardinal.{0}, d < m.ord ∧ ℵ₀ ≤ m ∧ 2 ^ m ≤ m ^ ℵ₀ := by
  let b : ℕ → Cardinal.{0} := fun n => ℶ_ (d + (n : ℕ))
  have hle : ∀ n, b n ≤ ⨆ n, b n := fun n => le_ciSup Cardinal.bddAbove_of_small n
  refine ⟨⨆ n, b n, ?_, ?_, ?_⟩
  · rw [Cardinal.lt_ord]
    refine lt_of_lt_of_le ?_ (hle 1)
    refine (Ordinal.card_le_beth d).trans_lt (Cardinal.beth_lt_beth.2 ?_)
    simp
  · exact (Cardinal.aleph0_le_beth _).trans (hle 0)
  · calc (2 : Cardinal.{0}) ^ (⨆ n, b n) ≤ 2 ^ (Cardinal.sum b) :=
          Cardinal.power_le_power_left two_ne_zero (Cardinal.iSup_le_sum b)
      _ = Cardinal.prod fun n => 2 ^ b n := Cardinal.power_sum 2 b
      _ ≤ Cardinal.prod fun _ : ℕ => ⨆ n, b n := by
          refine Cardinal.prod_le_prod _ _ fun n => ?_
          have h : 2 ^ b n = b (n + 1) := by
            show 2 ^ ℶ_ _ = ℶ_ _
            rw [← Cardinal.beth_add_one, add_assoc]
            norm_num
          rw [h]
          exact hle _
      _ = (⨆ n, b n) ^ ℵ₀ := by rw [Cardinal.prod_const', Cardinal.mk_nat]

theorem separate {G T : Type 1} (S : G → Set T) (act : G → T → T)
    (hinj : ∀ g, Function.Injective (act g)) (hmov : ∀ g, ∀ s ∈ S g, act g s ≠ s)
    (k : Cardinal.{1}) (hk : ℵ₀ ≤ k) (hG : #G ≤ k) (hS : ∀ g, k ≤ #(S g)) :
    ∃ I : Set T, ∀ g, ∃ s ∈ S g, s ∈ I ∧ act g s ∉ I := by
  have e : (#G).ord.ToType ≃ G := by
    refine Classical.choice (Cardinal.eq.1 ?_)
    rw [Cardinal.mk_ord_toType]
  have hstep : ∀ (i : (#G).ord.ToType) (p : ∀ h, h < i → T),
      ∃ s ∈ S (e i), ∀ h hh, s ≠ act (e h) (p h hh) ∧ act (e i) s ≠ p h hh := by
    intro i p
    by_contra hcon
    push Not at hcon
    let A : Set T := Set.range fun h : Set.Iio i => act (e h.1) (p h.1 h.2)
    let B : Set T := Set.range fun h : Set.Iio i => p h.1 h.2
    have h1 : S (e i) ⊆ A ∪ act (e i) ⁻¹' B := by
      intro s hs
      obtain ⟨h, hh, h2⟩ := hcon s hs
      by_cases h3 : s = act (e h) (p h hh)
      · exact Or.inl ⟨⟨h, hh⟩, h3.symm⟩
      · exact Or.inr ⟨⟨h, hh⟩, (h2 h3).symm⟩
    have hI : #(Set.Iio i) < k := (Cardinal.mk_Iio_ord_toType i).trans_le hG
    have h4 : #(A ∪ act (e i) ⁻¹' B : Set T) < k := by
      refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hk ?_ ?_)
      · exact Cardinal.mk_range_le.trans_lt hI
      · exact (Cardinal.mk_preimage_of_injective _ _ (hinj _)).trans_lt
          (Cardinal.mk_range_le.trans_lt hI)
    exact absurd ((hS (e i)).trans (Cardinal.mk_le_mk_of_subset h1)) (not_le.2 h4)
  choose F hF1 hF2 using hstep
  have wf : WellFounded (fun a b : (#G).ord.ToType => a < b) := wellFounded_lt
  let s : (#G).ord.ToType → T := wf.fix F
  have hs : ∀ i, s i = F i fun h _ => s h := fun i => wf.fix_eq F i
  refine ⟨Set.range s, fun g => ⟨s (e.symm g), ?_, ⟨_, rfl⟩, ?_⟩⟩
  · rw [hs]
    have := hF1 (e.symm g) fun h _ => s h
    rwa [e.apply_symm_apply] at this
  · rintro ⟨h, hh⟩
    rcases lt_trichotomy h (e.symm g) with h1 | h1 | h1
    · have := (hF2 (e.symm g) (fun h _ => s h) h h1).2
      rw [← hs, e.apply_symm_apply] at this
      exact this hh.symm
    · have h2 := hF1 (e.symm g) fun h _ => s h
      rw [← hs, e.apply_symm_apply] at h2
      rw [h1] at hh
      exact hmov g _ h2 hh.symm
    · have := (hF2 h (fun h _ => s h) (e.symm g) h1).1
      rw [← hs, e.apply_symm_apply] at this
      exact this hh

/-- Partial sums. -/
noncomputable def psum (c : Ordinal.{0}) (x : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => c
  | n + 1 => psum c x n + (x n + 1)

theorem psum_inj {c : Ordinal.{0}} {x y : ℕ → Ordinal.{0}} (h : psum c x = psum c y) : x = y := by
  funext n
  have h1 := congrFun h (n + 1)
  have h2 := congrFun h n
  simp only [psum] at h1
  rw [h2] at h1
  have h3 := add_left_cancel h1
  exact Order.succ_injective (by simpa [Order.succ_eq_add_one] using h3)

theorem exists_family (m : Cardinal.{0}) (hm : ℵ₀ ≤ m) (h2m : 2 ^ m ≤ m ^ ℵ₀) :
    ∃ I : Set (ℕ → Set.Iio m.ord), (∀ s ∈ I, StrictMono s ∧ 0 < (s 0).1) ∧ I.Nonempty ∧
      ∀ g : Set.Iio m.ord → Set.Iio m.ord, StrictMono g → g ≠ id →
        ∃ s ∈ I, (g ∘ s) ∉ I := by
  have hlim : Order.IsSuccLimit m.ord := Cardinal.isSuccLimit_ord hm
  have hsucc : ∀ a < m.ord, a + 1 < m.ord := fun a ha => by
    have := hlim.succ_lt ha
    rwa [Order.succ_eq_add_one] at this
  have hadd := Ordinal.isPrincipal_add_ord hm
  have hpos : 0 < m.ord := hlim.bot_lt
  let Q := Set.Iio m.ord
  let G := {g : Q → Q // StrictMono g ∧ g ≠ id}
  let T := {s : ℕ → Q // StrictMono s}
  have hQ : #Q = Cardinal.lift.{1} m := by
    show #(Set.Iio m.ord) = _
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
  have hQinf : ℵ₀ ≤ #Q := by
    rw [hQ]
    exact Cardinal.aleph0_le_lift.2 hm
  have hmoved : ∀ g : G, ∃ c : Q, c < g.1 c ∧ 0 < c.1 := by
    rintro ⟨g, hg, hne⟩
    have h1 : ∃ c, g c ≠ c := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    obtain ⟨c, hc⟩ := h1
    have h2 : c < g c := lt_of_le_of_ne hg.le_apply (Ne.symm hc)
    refine ⟨⟨c.1 + 1, hsucc _ c.2⟩, ?_, ?_⟩
    · have h3 : g c < g ⟨c.1 + 1, hsucc _ c.2⟩ := hg (lt_add_one c.1)
      have h4 : c.1 + 1 ≤ (g c).1 := Order.add_one_le_of_lt h2
      exact lt_of_le_of_lt h4 h3
    · exact lt_of_le_of_lt zero_le (lt_add_one c.1)
  choose c hc hc0 using hmoved
  let S : G → Set T := fun g => {s | s.1 0 = c g}
  have hcardG : #G ≤ 2 ^ #Q := by
    refine (Cardinal.mk_subtype_le _).trans ?_
    rw [← Cardinal.power_def, Cardinal.power_self_eq hQinf]
  have hcardS : ∀ g, 2 ^ #Q ≤ #(S g) := by
    intro g
    have h1 : 2 ^ #Q ≤ #(ℕ → Q) := by
      rw [← Cardinal.lift_id'.{0, 1} #(ℕ → Q)]
      have h2 : #(ℕ → Q) = (#Q) ^ (ℵ₀ : Cardinal.{1}) := by simp
      rw [h2, hQ]
      have h3 := Cardinal.lift_le.{1}.2 h2m
      simpa using h3
    refine h1.trans ?_
    have hlt : ∀ (x : ℕ → Q) n, psum (c g).1 (fun k => (x k).1) n < m.ord := by
      intro x n
      induction n with
      | zero => exact (c g).2
      | succ n ih => exact hadd ih (hsucc _ (x n).2)
    refine Cardinal.mk_le_of_injective
      (f := fun x : ℕ → Q => (⟨⟨fun n => ⟨psum (c g).1 (fun k => (x k).1) n, hlt x n⟩, ?_⟩, ?_⟩ :
        S g)) ?_
    · refine strictMono_nat_of_lt_succ fun n => ?_
      show psum (c g).1 (fun k => (x k).1) n < psum (c g).1 (fun k => (x k).1) n + ((x n).1 + 1)
      exact lt_add_of_pos_right _ (lt_of_le_of_lt zero_le (lt_add_one _))
    · rfl
    · intro x y hxy
      have h2 : psum (c g).1 (fun k => (x k).1) = psum (c g).1 (fun k => (y k).1) := by
        funext n
        have h3 := congrArg (fun s : S g => (s.1.1 n).1) hxy
        exact h3
      have h4 := psum_inj h2
      funext n
      exact Subtype.ext (congrFun h4 n)
  obtain ⟨I, hI⟩ := separate S (fun g s => ⟨g.1 ∘ s.1, g.2.1.comp s.2⟩)
    (by
      intro g s t hst
      have h1 : g.1 ∘ s.1 = g.1 ∘ t.1 := congrArg Subtype.val hst
      exact Subtype.ext (g.2.1.injective.comp_left h1))
    (by
      intro g s hs hst
      have h1 : g.1 (s.1 0) = s.1 0 := congrFun (congrArg Subtype.val hst) 0
      have h2 : s.1 0 = c g := hs
      rw [h2] at h1
      exact absurd (hc g) (by rw [h1]; exact lt_irrefl _))
    (2 ^ #Q) (hQinf.trans (Cardinal.cantor _).le) hcardG hcardS
  have hmain : ∀ g : Q → Q, StrictMono g → g ≠ id →
      ∃ s ∈ {s : ℕ → Q | ∃ h : StrictMono s, ⟨s, h⟩ ∈ I ∧ 0 < (s 0).1},
        (g ∘ s) ∉ {s : ℕ → Q | ∃ h : StrictMono s, ⟨s, h⟩ ∈ I ∧ 0 < (s 0).1} := by
    intro g hg hne
    obtain ⟨s, hs, hsI, hgs⟩ := hI ⟨g, hg, hne⟩
    have h1 : s.1 0 = c ⟨g, hg, hne⟩ := hs
    refine ⟨s.1, ⟨s.2, hsI, ?_⟩, ?_⟩
    · rw [h1]
      exact hc0 _
    · rintro ⟨h, h2, -⟩
      exact hgs h2
  refine ⟨{s | ∃ h : StrictMono s, ⟨s, h⟩ ∈ I ∧ 0 < (s 0).1}, ?_, ?_, hmain⟩
  · rintro s ⟨h, -, h0⟩
    exact ⟨h, h0⟩
  · let g : Q → Q := fun a => ⟨a.1 + 1, hsucc _ a.2⟩
    have hg : StrictMono g := by
      intro a b hab
      show a.1 + 1 < b.1 + 1
      exact lt_of_le_of_lt (Order.add_one_le_of_lt hab) (lt_add_one _)
    have hne : g ≠ id := by
      intro h
      have h1 := congrArg Subtype.val (congrFun h ⟨0, hpos⟩)
      exact absurd h1 (lt_add_one (0 : Ordinal.{0})).ne'
    obtain ⟨s, hs, -⟩ := hmain g hg hne
    exact ⟨s, hs⟩

/-! The formulas -/

def memS : setLang.Relations 2 := MemSymb.mem

def vf {n k : ℕ} (i : Fin n) : setLang.Term (Fin n ⊕ Fin k) := Term.var (Sum.inl i)

def vb {n k : ℕ} (i : Fin k) : setLang.Term (Fin n ⊕ Fin k) := Term.var (Sum.inr i)

def m2 {n k : ℕ} (s t : setLang.Term (Fin n ⊕ Fin k)) : setLang.BoundedFormula (Fin n) k :=
  memS.boundedFormula₂ s t

/-- `x ∈ y` -/
def fMem : setLang.Formula (Fin 2) := m2 (vf 0) (vf 1)

/-- `x ∉ y` -/
def fNot : setLang.Formula (Fin 2) := (m2 (vf 0) (vf 1)).not

/-- `x` is not an element of any set -/
def fTop : setLang.Formula (Fin 1) := (m2 (k := 1) (vf 0) (vb 0)).not.all

/-- `x` is the least element of `t` -/
def fMin : setLang.Formula (Fin 2) :=
  m2 (vf 0) (vf 1) ⊓ ((m2 (k := 1) (vb 0) (vf 1)).imp (m2 (vb 0) (vf 0)).not).all

/-- `y` is the successor of `x` in `t`; the variables are `t, x, y` -/
def fSuc : setLang.Formula (Fin 3) :=
  m2 (vf 1) (vf 0) ⊓ (m2 (vf 2) (vf 0) ⊓ (m2 (vf 1) (vf 2) ⊓
    ((m2 (k := 1) (vb 0) (vf 0)).imp ((m2 (vb 0) (vf 2)).imp
      (m2 (vb 0) (vf 1) ⊔ (vb 0).bdEqual (vf 1)))).all))

/-- each element of `t` is the least one or the successor in `t` of an element of `t` -/
def fSeq : setLang.Formula (Fin 1) :=
  ((m2 (k := 1) (vb 0) (vf 0)).imp
    (((m2 (k := 2) (vb 1) (vf 0)).imp (m2 (vb 1) (vb 0)).not).all ⊔
      (m2 (k := 2) (vb 1) (vf 0) ⊓ (m2 (vb 1) (vb 0) ⊓
        ((m2 (k := 3) (vb 2) (vf 0)).imp ((m2 (vb 2) (vb 0)).imp
          (m2 (vb 2) (vb 1) ⊔ (vb 2).bdEqual (vb 1)))).all)).ex)).all

variable {M : ZFSet.{0}}

theorem r_m2 {n k : ℕ} (s t : setLang.Term (Fin n ⊕ Fin k)) (v : Fin n → {x // x ∈ M})
    (xs : Fin k → {x // x ∈ M}) : (m2 s t).Realize v xs ↔
      (s.realize (Sum.elim v xs)).1 ∈ (t.realize (Sum.elim v xs)).1 := by
  unfold m2
  rw [BoundedFormula.realize_rel₂]
  exact Iff.rfl

theorem r_vf {n k : ℕ} (i : Fin n) (v : Fin n → {x // x ∈ M}) (xs : Fin k → {x // x ∈ M}) :
    (vf (k := k) i).realize (Sum.elim v xs) = v i := rfl

theorem r_vb {n k : ℕ} (i : Fin k) (v : Fin n → {x // x ∈ M}) (xs : Fin k → {x // x ∈ M}) :
    (vb (n := n) i).realize (Sum.elim v xs) = xs i := rfl

theorem r_eq {n k : ℕ} (s t : setLang.Term (Fin n ⊕ Fin k)) (v : Fin n → {x // x ∈ M})
    (xs : Fin k → {x // x ∈ M}) : (s.bdEqual t).Realize v xs ↔
      s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs) := Iff.rfl

theorem r_mem (v : Fin 2 → {x // x ∈ M}) : fMem.Realize v ↔ (v 0).1 ∈ (v 1).1 :=
  r_m2 _ _ _ _

theorem r_not (v : Fin 2 → {x // x ∈ M}) : fNot.Realize v ↔ (v 0).1 ∉ (v 1).1 := by
  unfold fNot Formula.Realize
  rw [BoundedFormula.realize_not, r_m2, r_vf, r_vf]

theorem r_top (v : Fin 1 → {x // x ∈ M}) :
    fTop.Realize v ↔ ∀ y : {x // x ∈ M}, (v 0).1 ∉ y.1 := by
  unfold fTop Formula.Realize
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_not, r_m2, r_vf, r_vb]
  exact Iff.rfl

theorem r_min (v : Fin 2 → {x // x ∈ M}) :
    fMin.Realize v ↔ (v 0).1 ∈ (v 1).1 ∧ ∀ y : {x // x ∈ M}, y.1 ∈ (v 1).1 → y.1 ∉ (v 0).1 := by
  unfold fMin Formula.Realize
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_not, r_m2, r_vf, r_vb]
  exact Iff.rfl

theorem r_suc (v : Fin 3 → {x // x ∈ M}) :
    fSuc.Realize v ↔ (v 1).1 ∈ (v 0).1 ∧ (v 2).1 ∈ (v 0).1 ∧ (v 1).1 ∈ (v 2).1 ∧
      ∀ y : {x // x ∈ M}, y.1 ∈ (v 0).1 → y.1 ∈ (v 2).1 → y.1 ∈ (v 1).1 ∨ y = v 1 := by
  unfold fSuc Formula.Realize
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, r_m2, r_vf, r_vb, r_eq]
  exact Iff.rfl

theorem r_seq (v : Fin 1 → {x // x ∈ M}) :
    fSeq.Realize v ↔ ∀ x : {x // x ∈ M}, x.1 ∈ (v 0).1 →
      (∀ y : {x // x ∈ M}, y.1 ∈ (v 0).1 → y.1 ∉ x.1) ∨
      ∃ y : {x // x ∈ M}, y.1 ∈ (v 0).1 ∧ y.1 ∈ x.1 ∧
        ∀ z : {x // x ∈ M}, z.1 ∈ (v 0).1 → z.1 ∈ x.1 → z.1 ∈ y.1 ∨ z = y := by
  unfold fSeq Formula.Realize
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_not, r_m2, r_vf,
    r_vb, r_eq]
  exact Iff.rfl

def formulas : Set (Σ n : ℕ, setLang.Formula (Fin n)) :=
  {⟨2, fMem⟩, ⟨2, fNot⟩, ⟨1, fTop⟩, ⟨2, fMin⟩, ⟨3, fSuc⟩, ⟨1, fSeq⟩}

/-! The rigid set -/

/-- The set of the values of a sequence. -/
noncomputable def ran (o : Ordinal.{0}) (s : ℕ → Set.Iio o) : ZFSet.{0} :=
  o.toZFSet.sep fun x => ∃ n, (s n).1.toZFSet = x

theorem mem_ran {o : Ordinal.{0}} {s : ℕ → Set.Iio o} {x : ZFSet.{0}} :
    x ∈ ran o s ↔ ∃ n, (s n).1.toZFSet = x := by
  unfold ran
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨n, rfl⟩
    exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 (s n).2, n, rfl⟩

theorem ran_inj {o : Ordinal.{0}} {s t : ℕ → Set.Iio o} (hs : StrictMono s) (ht : StrictMono t)
    (h : ran o s = ran o t) : s = t := by
  rw [← hs.range_inj ht]
  ext x
  have h1 : x.1.toZFSet ∈ ran o s ↔ x.1.toZFSet ∈ ran o t := by rw [h]
  rw [mem_ran, mem_ran] at h1
  simp only [Set.mem_range]
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := h1.1 ⟨n, rfl⟩
    exact ⟨k, Subtype.ext (Ordinal.toZFSet_injective hk)⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := h1.2 ⟨n, rfl⟩
    exact ⟨k, Subtype.ext (Ordinal.toZFSet_injective hk)⟩

noncomputable def fam (o : Ordinal.{0}) (I : Set (ℕ → Set.Iio o)) : ZFSet.{0} :=
  (ZFSet.powerset o.toZFSet).sep fun x => ∃ s ∈ I, ran o s = x

theorem mem_fam {o : Ordinal.{0}} {I : Set (ℕ → Set.Iio o)} {x : ZFSet.{0}} :
    x ∈ fam o I ↔ ∃ s ∈ I, ran o s = x := by
  unfold fam
  rw [ZFSet.mem_sep]
  constructor
  · exact fun h => h.2
  · rintro ⟨s, hs, rfl⟩
    exact ⟨ZFSet.mem_powerset.2 (ZFSet.sep_subset), s, hs, rfl⟩

noncomputable def big (o : Ordinal.{0}) (I : Set (ℕ → Set.Iio o)) : ZFSet.{0} :=
  insert (fam o I) (fam o I ∪ o.toZFSet)

theorem mem_big {o : Ordinal.{0}} {I : Set (ℕ → Set.Iio o)} {x : ZFSet.{0}} :
    x ∈ big o I ↔ x = fam o I ∨ x ∈ fam o I ∨ ∃ a < o, a.toZFSet = x := by
  unfold big
  rw [ZFSet.mem_insert_iff, ZFSet.mem_union, Ordinal.mem_toZFSet_iff]

theorem ord_mem {o a : Ordinal.{0}} {I : Set (ℕ → Set.Iio o)} (h : a < o) :
    a.toZFSet ∈ big o I := mem_big.2 (Or.inr (Or.inr ⟨a, h, rfl⟩))

theorem big_trans {o : Ordinal.{0}} {I : Set (ℕ → Set.Iio o)} : (big o I).IsTransitive := by
  intro x hx y hy
  rcases mem_big.1 hx with rfl | h | ⟨a, ha, rfl⟩
  · exact mem_big.2 (Or.inr (Or.inl hy))
  · obtain ⟨s, -, rfl⟩ := mem_fam.1 h
    obtain ⟨n, rfl⟩ := mem_ran.1 hy
    exact ord_mem (s n).2
  · obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.1 hy
    exact ord_mem (hb.trans ha)

theorem rigid {o : Ordinal.{0}} (hsucc : ∀ a < o, a + 1 < o) {I : Set (ℕ → Set.Iio o)}
    (h1 : ∀ s ∈ I, StrictMono s ∧ 0 < (s 0).1) (h2 : I.Nonempty)
    (h3 : ∀ g : Set.Iio o → Set.Iio o, StrictMono g → g ≠ id → ∃ s ∈ I, (g ∘ s) ∉ I)
    (j : {x // x ∈ big o I} → {x // x ∈ big o I})
    (hj : ∀ φ ∈ formulas, ∀ v, φ.2.Realize v → φ.2.Realize (j ∘ v))
    (a : Ordinal.{0}) (ha : a < o) : j ⟨a.toZFSet, ord_mem ha⟩ = ⟨a.toZFSet, ord_mem ha⟩ := by
  -- the elements of the family are neither empty nor do they contain the empty set
  have hne : ∀ x ∈ fam o I, ∃ y, y ∈ x := by
    intro x hx
    obtain ⟨s, -, rfl⟩ := mem_fam.1 hx
    exact ⟨_, mem_ran.2 ⟨0, rfl⟩⟩
  have hem : ∀ x ∈ fam o I, ∅ ∉ x := by
    intro x hx h
    obtain ⟨s, hs, rfl⟩ := mem_fam.1 hx
    obtain ⟨n, hn⟩ := mem_ran.1 h
    rw [← Ordinal.toZFSet_zero] at hn
    have h4 := Ordinal.toZFSet_injective hn
    have h5 := (h1 s hs).1.monotone (Nat.zero_le n)
    have h6 : 0 < (s n).1 := lt_of_lt_of_le (h1 s hs).2 h5
    exact h6.ne' h4
  have hord : ∀ b : Ordinal.{0}, b.toZFSet ∉ fam o I := by
    intro b hb
    obtain ⟨y, hy⟩ := hne _ hb
    obtain ⟨c, hc, -⟩ := Ordinal.mem_toZFSet_iff.1 hy
    refine hem _ hb ?_
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
    exact lt_of_le_of_lt zero_le hc
  have hempty : ∅ ∉ fam o I := by
    have := hord 0
    rwa [Ordinal.toZFSet_zero] at this
  obtain ⟨s0, hs0⟩ := h2
  have hfamne : ran o s0 ∈ fam o I := mem_fam.2 ⟨s0, hs0, rfl⟩
  have hfamord : ∀ b : Ordinal.{0}, b.toZFSet ≠ fam o I := by
    intro b hb
    rw [← hb] at hfamne hempty
    obtain ⟨c, hc, -⟩ := Ordinal.mem_toZFSet_iff.1 hfamne
    refine hempty ?_
    rw [← Ordinal.toZFSet_zero, Ordinal.toZFSet_mem_toZFSet_iff]
    exact lt_of_le_of_lt zero_le hc
  -- the family is the only element that is not an element of an element
  let top : {x // x ∈ big o I} := ⟨fam o I, mem_big.2 (Or.inl rfl)⟩
  have htop : ∀ y : {x // x ∈ big o I}, top.1 ∉ y.1 := by
    rintro ⟨y, hy⟩ h
    rcases mem_big.1 hy with rfl | h4 | ⟨b, hb, rfl⟩
    · exact ZFSet.mem_irrefl _ h
    · obtain ⟨s, -, rfl⟩ := mem_fam.1 h4
      obtain ⟨n, hn⟩ := mem_ran.1 h
      exact hfamord _ hn
    · obtain ⟨c, -, hc⟩ := Ordinal.mem_toZFSet_iff.1 h
      exact hfamord _ hc
  have htopu : ∀ x : {x // x ∈ big o I}, (∀ y : {x // x ∈ big o I}, x.1 ∉ y.1) → x = top := by
    rintro ⟨x, hx⟩ h
    rcases mem_big.1 hx with h4 | h4 | ⟨b, hb, rfl⟩
    · exact Subtype.ext h4
    · exact absurd h4 (h top)
    · exact absurd (Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one b))
        (h ⟨(b + 1).toZFSet, ord_mem (hsucc b hb)⟩)
  -- preservation
  have pMem : ∀ x y : {x // x ∈ big o I}, x.1 ∈ y.1 → (j x).1 ∈ (j y).1 := fun x y h =>
    (r_mem _).1 (hj ⟨2, fMem⟩ (by simp [formulas]) ![x, y] ((r_mem _).2 h))
  have pNot : ∀ x y : {x // x ∈ big o I}, x.1 ∉ y.1 → (j x).1 ∉ (j y).1 := fun x y h =>
    (r_not _).1 (hj ⟨2, fNot⟩ (by simp [formulas]) ![x, y] ((r_not _).2 h))
  have pTop : j top = top := htopu _
    ((r_top _).1 (hj ⟨1, fTop⟩ (by simp [formulas]) ![top] ((r_top _).2 htop)))
  have pMin : ∀ x t : {x // x ∈ big o I}, x.1 ∈ t.1 →
      (∀ y : {x // x ∈ big o I}, y.1 ∈ t.1 → y.1 ∉ x.1) →
      ∀ y : {x // x ∈ big o I}, y.1 ∈ (j t).1 → y.1 ∉ (j x).1 := fun x t h h' =>
    ((r_min _).1 (hj ⟨2, fMin⟩ (by simp [formulas]) ![x, t] ((r_min _).2 ⟨h, h'⟩))).2
  have pSuc : ∀ t x y : {x // x ∈ big o I}, x.1 ∈ t.1 → y.1 ∈ t.1 → x.1 ∈ y.1 →
      (∀ z : {x // x ∈ big o I}, z.1 ∈ t.1 → z.1 ∈ y.1 → z.1 ∈ x.1 ∨ z = x) →
      ∀ z : {x // x ∈ big o I}, z.1 ∈ (j t).1 → z.1 ∈ (j y).1 → z.1 ∈ (j x).1 ∨ z = j x :=
    fun t x y h4 h5 h6 h7 =>
      ((r_suc _).1 (hj ⟨3, fSuc⟩ (by simp [formulas]) ![t, x, y]
        ((r_suc _).2 ⟨h4, h5, h6, h7⟩))).2.2.2
  have pSeq := fun t : {x // x ∈ big o I} => hj ⟨1, fSeq⟩ (by simp [formulas]) ![t]
  -- the action on the ordinals
  have hact : ∀ b : Set.Iio o, ∃ c : Set.Iio o, (j ⟨b.1.toZFSet, ord_mem b.2⟩).1 = c.1.toZFSet := by
    intro b
    rcases mem_big.1 (j ⟨b.1.toZFSet, ord_mem b.2⟩).2 with h4 | h4 | ⟨c, hc, h4⟩
    · exfalso
      have h5 := pMem ⟨b.1.toZFSet, ord_mem b.2⟩
        ⟨(b.1 + 1).toZFSet, ord_mem (hsucc _ b.2)⟩
        (Ordinal.toZFSet_mem_toZFSet_iff.2 (lt_add_one b.1))
      rw [h4] at h5
      exact htop _ h5
    · exfalso
      have h5 := pNot ⟨b.1.toZFSet, ord_mem b.2⟩ top (hord b.1)
      rw [pTop] at h5
      exact h5 h4
    · exact ⟨⟨c, hc⟩, h4.symm⟩
  choose g hg using hact
  have hgm : StrictMono g := by
    intro b c hbc
    have h4 := pMem ⟨b.1.toZFSet, ord_mem b.2⟩ ⟨c.1.toZFSet, ord_mem c.2⟩
      (Ordinal.toZFSet_mem_toZFSet_iff.2 hbc)
    rw [hg, hg, Ordinal.toZFSet_mem_toZFSet_iff] at h4
    exact h4
  by_cases hid : g = id
  · refine Subtype.ext ?_
    rw [hg ⟨a, ha⟩, hid]
    rfl
  exfalso
  obtain ⟨s, hs, hgs⟩ := h3 g hgm hid
  have hsm := (h1 s hs).1
  let t : {x // x ∈ big o I} := ⟨ran o s, mem_big.2 (Or.inr (Or.inl (mem_fam.2 ⟨s, hs, rfl⟩)))⟩
  let e : ℕ → {x // x ∈ big o I} := fun n => ⟨(s n).1.toZFSet, ord_mem (s n).2⟩
  have he : ∀ n, (e n).1 ∈ t.1 := fun n => mem_ran.2 ⟨n, rfl⟩
  have he' : ∀ x : {x // x ∈ big o I}, x.1 ∈ t.1 → ∃ n, x = e n := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_ran.1 hx
    exact ⟨n, Subtype.ext hn.symm⟩
  have hee : ∀ k n, (e k).1 ∈ (e n).1 ↔ k < n := by
    intro k n
    show (s k).1.toZFSet ∈ (s n).1.toZFSet ↔ _
    rw [Ordinal.toZFSet_mem_toZFSet_iff]
    exact hsm.lt_iff_lt
  have hje : ∀ n, (j (e n)).1 = (g (s n)).1.toZFSet := fun n => hg (s n)
  have hmin : ∀ y : {x // x ∈ big o I}, y.1 ∈ t.1 → y.1 ∉ (e 0).1 := by
    intro y hy
    obtain ⟨n, rfl⟩ := he' y hy
    rw [hee]
    exact Nat.not_lt_zero n
  have hsuc : ∀ n, ∀ z : {x // x ∈ big o I}, z.1 ∈ t.1 → z.1 ∈ (e (n + 1)).1 →
      z.1 ∈ (e n).1 ∨ z = e n := by
    intro n z hz hz'
    obtain ⟨k, rfl⟩ := he' z hz
    rw [hee] at hz' ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hz' with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [h])
  have hseq := (r_seq _).1 (pSeq t ((r_seq _).2 (by
    intro x hx
    obtain ⟨n, rfl⟩ := he' x hx
    cases n with
    | zero => exact Or.inl hmin
    | succ n => exact Or.inr ⟨e n, he n, (hee _ _).2 (Nat.lt_succ_self n), hsuc n⟩)))
  -- the image of `t` belongs to the family
  have hjt : (j t).1 ∈ fam o I := by
    have h4 := pMem t top (mem_fam.2 ⟨s, hs, rfl⟩)
    rw [pTop] at h4
    exact h4
  obtain ⟨r, hr, hrt⟩ := mem_fam.1 hjt
  -- each element of the image is the image of an element
  have key : ∀ x : ZFSet.{0}, x ∈ (j t).1 → ∃ n, x = (j (e n)).1 := by
    intro x
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      intro hx
      have hxb : x ∈ big o I := big_trans _ (j t).2 hx
      have hordx : ∃ c : Ordinal.{0}, c.toZFSet = x := by
        rw [← hrt] at hx
        obtain ⟨n, hn⟩ := mem_ran.1 hx
        exact ⟨_, hn⟩
      obtain ⟨c, rfl⟩ := hordx
      rcases hseq ⟨c.toZFSet, hxb⟩ hx with h4 | ⟨y, hy, hyx, h4⟩
      · refine ⟨0, ?_⟩
        have h5 := h4 (j (e 0)) (pMem _ _ (he 0))
        have h6 := pMin (e 0) t (he 0) hmin ⟨c.toZFSet, hxb⟩ hx
        rw [hje] at h5 h6 ⊢
        simp only [Ordinal.toZFSet_mem_toZFSet_iff, not_lt] at h5 h6
        rw [le_antisymm h5 h6]
      · obtain ⟨n, hn⟩ := ih y.1 hyx hy
        refine ⟨n + 1, ?_⟩
        have hyn : y = j (e n) := Subtype.ext hn
        subst hyn
        have h5 := pMem _ _ (he (n + 1))
        have h6 := pMem _ _ ((hee n (n + 1)).2 (Nat.lt_succ_self n))
        have h7 := pSuc t (e n) (e (n + 1)) (he n) (he _) ((hee _ _).2 (Nat.lt_succ_self n))
          (hsuc n) ⟨c.toZFSet, hxb⟩ hx
        have h8 := h4 (j (e (n + 1))) h5
        simp only [Subtype.ext_iff] at h7 h8
        rw [hje, hje] at h6 h7 h8
        rw [hje] at hyx ⊢
        simp only [Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.toZFSet_injective.eq_iff] at h6 h7 h8 hyx
        rcases lt_trichotomy c (g (s (n + 1))).1 with h | h | h
        · rcases h7 h with h9 | h9
          · exact absurd (h9.trans hyx) (lt_irrefl _)
          · exact absurd hyx (by rw [h9]; exact lt_irrefl _)
        · rw [h]
        · rcases h8 h with h9 | h9
          · exact absurd (h9.trans h6) (lt_irrefl _)
          · exact absurd h6 (by rw [h9]; exact lt_irrefl _)
  have hran : ran o (g ∘ s) = ran o r := by
    rw [hrt]
    ext x
    rw [mem_ran]
    constructor
    · rintro ⟨n, rfl⟩
      have h4 := pMem _ _ (he n)
      rw [hje] at h4
      exact h4
    · intro hx
      obtain ⟨n, rfl⟩ := key x hx
      exact ⟨n, (hje n).symm⟩
  have h4 := ran_inj (hgm.comp hsm) (h1 r hr).1 hran
  rw [h4] at hgs
  exact hgs hr

theorem fixed : ∀ d : Ordinal.{0}, ∃ M : ZFSet.{0}, M.IsTransitive ∧ d.toZFSet ∈ M ∧
    ∀ j : {x // x ∈ M} → {x // x ∈ M},
      (∀ φ ∈ formulas, ∀ v, φ.2.Realize v → φ.2.Realize (j ∘ v)) →
        ∀ a ≤ d, ∀ h : a.toZFSet ∈ M, j ⟨a.toZFSet, h⟩ = ⟨a.toZFSet, h⟩ := by
  intro d
  obtain ⟨m, hd, hm, h2m⟩ := exists_card d
  obtain ⟨I, h1, h2, h3⟩ := exists_family m hm h2m
  have hsucc : ∀ a < m.ord, a + 1 < m.ord := fun a ha => by
    have := (Cardinal.isSuccLimit_ord hm).succ_lt ha
    rwa [Order.succ_eq_add_one] at this
  exact ⟨big m.ord I, big_trans, ord_mem hd, fun j hj a ha _ =>
    rigid hsucc h1 h2 h3 j hj a (lt_of_le_of_lt ha hd)⟩

theorem no_crit : ∀ d : Ordinal.{0}, ∃ M : ZFSet.{0}, M.IsTransitive ∧ d.toZFSet ∈ M ∧
    ∀ (j : {x // x ∈ M} ↪ₑ[setLang] {x // x ∈ M}) (k : Ordinal.{0}), IsCrit j k → ¬ k < d := by
  intro d
  obtain ⟨M, h1, h2, h3⟩ := fixed d
  refine ⟨M, h1, h2, ?_⟩
  rintro j k ⟨⟨h, h4⟩, -⟩ hk
  exact h4 (h3 j (fun φ _ v hv => (j.map_formula φ.2 v).2 hv) k hk.le h)

end P379693

open P379693 in
theorem OMA.solution : type_of% @OMA.S_mo_379693.main := by
  refine ⟨⟨formulas, ?_, fixed⟩, ?_, ?_⟩
  · unfold formulas
    exact Set.toFinite _
  · rintro ⟨d, hd, h⟩
    obtain ⟨M, h1, h2, h3⟩ := no_crit d
    obtain ⟨j, k, hj, -, hk⟩ := h 0 hd M h1 h2
    exact h3 j k hj hk
  · rintro ⟨d, h⟩
    obtain ⟨M, h1, h2, h3⟩ := no_crit d
    obtain ⟨j, k, hj, -⟩ := h Set.univ IsClub.univ M h1 h2
    exact h3 j k.1 hj k.2
