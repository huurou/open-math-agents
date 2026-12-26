import OMAStatements.S_mo_432492

open OMA.S_mo_432492

namespace P432492

open Function

variable {M : Type} {E : M → M → Prop} {τ : ℕ → ℕ}

/-- Properties of valuations given by formulas with the stratification `τ`. -/
def SD (E : M → M → Prop) (τ : ℕ → ℕ) (P : (ℕ → M) → Prop) : Prop :=
  ∃ φ, Typed τ φ ∧ ∀ w, Sat E w φ ↔ P w

theorem SD.congr {P Q : (ℕ → M) → Prop} (h : SD E τ P) (hPQ : ∀ w, P w ↔ Q w) : SD E τ Q := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨φ, h1, fun w => (h2 w).trans (hPQ w)⟩

theorem SD.mem (i j : ℕ) (h : τ j = τ i + 1) : SD E τ fun w => E (w i) (w j) :=
  ⟨.mem i j, h, fun _ => Iff.rfl⟩

theorem SD.eq (i j : ℕ) (h : τ i = τ j) : SD E τ fun w => w i = w j :=
  ⟨.eq i j, h, fun _ => Iff.rfl⟩

theorem SD.not {P : (ℕ → M) → Prop} (h : SD E τ P) : SD E τ fun w => ¬ P w := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨.neg φ, h1, fun w => not_congr (h2 w)⟩

theorem SD.and {P Q : (ℕ → M) → Prop} (h : SD E τ P) (h' : SD E τ Q) :
    SD E τ fun w => P w ∧ Q w := by
  obtain ⟨φ, h1, h2⟩ := h
  obtain ⟨ψ, h3, h4⟩ := h'
  exact ⟨.and φ ψ, ⟨h1, h3⟩, fun w => and_congr (h2 w) (h4 w)⟩

theorem SD.all (i : ℕ) {P : (ℕ → M) → Prop} (h : SD E τ P) :
    SD E τ fun w => ∀ x, P (update w i x) := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨.all i φ, h1, fun w => forall_congr' fun x => h2 _⟩

theorem SD.or {P Q : (ℕ → M) → Prop} (h : SD E τ P) (h' : SD E τ Q) :
    SD E τ fun w => P w ∨ Q w :=
  (h.not.and h'.not).not.congr fun w => by tauto

theorem SD.imp {P Q : (ℕ → M) → Prop} (h : SD E τ P) (h' : SD E τ Q) :
    SD E τ fun w => P w → Q w :=
  (h.and h'.not).not.congr fun w => by tauto

theorem SD.iff {P Q : (ℕ → M) → Prop} (h : SD E τ P) (h' : SD E τ Q) :
    SD E τ fun w => (P w ↔ Q w) :=
  ((h.imp h').and (h'.imp h)).congr fun w => by tauto

theorem SD.ex (i : ℕ) {P : (ℕ → M) → Prop} (h : SD E τ P) :
    SD E τ fun w => ∃ x, P (update w i x) :=
  (h.not.all i).not.congr fun w => by simp

theorem SD.pair {p a b q r : ℕ} (hab : τ a = τ b) (hr : τ r = τ a) (hq : τ q = τ a + 1)
    (hp : τ p = τ a + 2) (h1 : p ≠ q) (h2 : a ≠ q) (h3 : b ≠ q) (h4 : a ≠ r) (h5 : b ≠ r)
    (h6 : q ≠ r) : SD E τ fun w => IsPair E (w p) (w a) (w b) := by
  refine (SD.all q (SD.iff (SD.mem q p (by omega))
    (SD.or (SD.all r (SD.iff (SD.mem r q (by omega)) (SD.eq r a (by omega))))
      (SD.all r (SD.iff (SD.mem r q (by omega))
        (SD.or (SD.eq r a (by omega)) (SD.eq r b (by omega)))))))).congr fun w => ?_
  unfold IsPair
  simp only [update_self, update_of_ne h1, update_of_ne h2, update_of_ne h3, update_of_ne h4,
    update_of_ne h5, update_of_ne h6]

/-! The new membership gives a model of NF -/

/-- Names of variables with a tag. -/
def nm (t n : ℕ) : ℕ := Nat.pair t n

theorem nm_ne {t t' : ℕ} (n n' : ℕ) (h : t ≠ t') : nm t n ≠ nm t' n' := by
  intro h1
  exact h (Nat.pair_eq_pair.1 h1).1

theorem nm_inj {t n n' : ℕ} (h : nm t n = nm t n') : n = n' := (Nat.pair_eq_pair.1 h).2

/-- The types of the named variables. -/
def ty (σ : ℕ → ℕ) (k : ℕ) : ℕ :=
  match (Nat.unpair k).1 with
  | 0 => σ (Nat.unpair k).2
  | 1 => (Nat.unpair k).2
  | 2 => (Nat.unpair k).2 + 2
  | 3 => (Nat.unpair k).2 + 1
  | 4 => (Nat.unpair k).2
  | 5 => (Nat.unpair k).2 + 3
  | _ => (Nat.unpair k).2 + 1

theorem ty0 (σ : ℕ → ℕ) (n : ℕ) : ty σ (nm 0 n) = σ n := by simp [ty, nm]
theorem ty1 (σ : ℕ → ℕ) (n : ℕ) : ty σ (nm 1 n) = n := by simp [ty, nm]
theorem ty2 (σ : ℕ → ℕ) (n : ℕ) : ty σ (nm 2 n) = n + 2 := by simp [ty, nm]
theorem ty3 (σ : ℕ → ℕ) (n : ℕ) : ty σ (nm 3 n) = n + 1 := by simp [ty, nm]
theorem ty4 (σ : ℕ → ℕ) (n : ℕ) : ty σ (nm 4 n) = n := by simp [ty, nm]
theorem ty5 (σ : ℕ → ℕ) (n : ℕ) : ty σ (nm 5 n) = n + 3 := by simp [ty, nm]
theorem ty6 (σ : ℕ → ℕ) (n : ℕ) : ty σ (nm 6 n) = n + 1 := by simp [ty, nm]

/-- The valuation `w` gives the parameters their values and extends `v`. -/
def Fits (A J : M) (w : ℕ → M) (v : ℕ → {x // E x A}) : Prop :=
  (∀ l, w (nm 5 l) = J) ∧ (∀ l, w (nm 6 l) = A) ∧ ∀ i, w (nm 0 i) = (v i).1

theorem Fits.upd {A J : M} {w : ℕ → M} {v : ℕ → {x // E x A}} (h : Fits A J w v) (i : ℕ)
    (x : {x // E x A}) : Fits A J (update w (nm 0 i) x.1) (update v i x) := by
  refine ⟨fun l => ?_, fun l => ?_, fun k => ?_⟩
  · rw [update_of_ne (nm_ne _ _ (by decide))]
    exact h.1 l
  · rw [update_of_ne (nm_ne _ _ (by decide))]
    exact h.2.1 l
  · by_cases hk : k = i
    · subst hk
      rw [update_self, update_self]
    · rw [update_of_ne hk, update_of_ne (fun h1 => hk (nm_inj h1))]
      exact h.2.2 k

theorem translate (A J : M) (σ : ℕ → ℕ) (φ : Fml) (hφ : Typed σ φ) :
    ∃ P, SD E (ty σ) P ∧ ∀ w v, Fits A J w v → (P w ↔ Sat (NewMem E A J) v φ) := by
  induction φ with
  | mem i j =>
    have hσ : σ j = σ i + 1 := hφ
    refine ⟨_, SD.ex (nm 1 (σ j)) (SD.and (SD.ex (nm 2 (σ j)) (SD.and
      (SD.mem (nm 2 (σ j)) (nm 5 (σ j)) (by rw [ty2, ty5]))
      (SD.pair (p := nm 2 (σ j)) (a := nm 0 j) (b := nm 1 (σ j)) (q := nm 3 (σ j))
        (r := nm 4 (σ j)) (by rw [ty0, ty1]) (by rw [ty4, ty0]) (by rw [ty3, ty0])
        (by rw [ty2, ty0]) (nm_ne _ _ (by decide)) (nm_ne _ _ (by decide))
        (nm_ne _ _ (by decide)) (nm_ne _ _ (by decide)) (nm_ne _ _ (by decide))
        (nm_ne _ _ (by decide)))))
      (SD.mem (nm 0 i) (nm 1 (σ j)) (by rw [ty1, ty0, hσ]))), ?_⟩
    intro w v h
    have e1 : ∀ n n', nm 0 n ≠ nm 1 n' := fun n n' => nm_ne _ _ (by decide)
    have e2 : ∀ n n', nm 0 n ≠ nm 2 n' := fun n n' => nm_ne _ _ (by decide)
    have e3 : ∀ n n', nm 5 n ≠ nm 1 n' := fun n n' => nm_ne _ _ (by decide)
    have e4 : ∀ n n', nm 5 n ≠ nm 2 n' := fun n n' => nm_ne _ _ (by decide)
    have e5 : ∀ n n', nm 1 n ≠ nm 2 n' := fun n n' => nm_ne _ _ (by decide)
    simp only [update_self, update_of_ne (e1 _ _), update_of_ne (e2 _ _), update_of_ne (e3 _ _),
      update_of_ne (e4 _ _), update_of_ne (e5 _ _), h.1, h.2.2]
    exact Iff.rfl
  | eq i j =>
    refine ⟨_, SD.eq (nm 0 i) (nm 0 j) (by rw [ty0, ty0]; exact hφ), ?_⟩
    intro w v h
    rw [h.2.2, h.2.2]
    exact Subtype.ext_iff.symm
  | neg φ ih =>
    obtain ⟨P, h1, h2⟩ := ih hφ
    exact ⟨_, h1.not, fun w v h => not_congr (h2 w v h)⟩
  | and φ ψ ih ih' =>
    obtain ⟨P, h1, h2⟩ := ih hφ.1
    obtain ⟨Q, h3, h4⟩ := ih' hφ.2
    exact ⟨_, h1.and h3, fun w v h => and_congr (h2 w v h) (h4 w v h)⟩
  | all i φ ih =>
    obtain ⟨P, h1, h2⟩ := ih hφ
    refine ⟨_, SD.all (nm 0 i) (SD.imp (SD.mem (nm 0 i) (nm 6 (σ i)) (by rw [ty6, ty0])) h1), ?_⟩
    intro w v h
    have e1 : nm 6 (σ i) ≠ nm 0 i := nm_ne _ _ (by decide)
    simp only [update_self, update_of_ne e1, h.2.1]
    constructor
    · intro h3 x
      exact (h2 _ _ (h.upd i x)).1 (h3 x.1 x.2)
    · intro h3 x hx
      exact (h2 _ _ (h.upd i ⟨x, hx⟩)).2 (h3 ⟨x, hx⟩)

theorem sep_SD (h : IsStrZ M E) {P : (ℕ → M) → Prop} (hP : SD E τ P) (w : ℕ → M) (i : ℕ) (a : M) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ P (update w i x) := by
  obtain ⟨φ, h1, h2⟩ := hP
  obtain ⟨b, hb⟩ := h.separation φ ⟨τ, h1⟩ w i a
  exact ⟨b, fun x => (hb x).trans (and_congr Iff.rfl (h2 _))⟩

theorem newMem_iff {A J : M} (hJ : IsBij E A J) {x y : {x // E x A}} {z : M}
    (hz : Rel E J y.1 z) : NewMem E A J x y ↔ E x.1 z := by
  constructor
  · rintro ⟨z', h1, h2⟩
    rwa [(hJ.1 y.1 y.2).unique h1 hz] at h2
  · exact fun h => ⟨z, hz, h⟩

theorem isNF (h : IsStrZ M E) {A J : M} (hJ : IsBij E A J) :
    IsNF {x // E x A} (NewMem E A J) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx, -⟩ := (hJ.2.2 A fun y hy => hy).exists
    exact ⟨⟨x, hx⟩⟩
  · intro x y hxy
    obtain ⟨z, hz, -⟩ := hJ.1 x.1 x.2
    obtain ⟨z', hz', -⟩ := hJ.1 y.1 y.2
    have h1 : z = z' := by
      refine h.ext _ _ fun r => ?_
      constructor
      · intro hr
        have hrA := hJ.2.1 _ _ x.2 hz r hr
        exact (newMem_iff hJ (x := ⟨r, hrA⟩) hz').1
          ((hxy ⟨r, hrA⟩).1 ((newMem_iff hJ (x := ⟨r, hrA⟩) hz).2 hr))
      · intro hr
        have hrA := hJ.2.1 _ _ y.2 hz' r hr
        exact (newMem_iff hJ (x := ⟨r, hrA⟩) hz).1
          ((hxy ⟨r, hrA⟩).2 ((newMem_iff hJ (x := ⟨r, hrA⟩) hz').2 hr))
    subst h1
    exact Subtype.ext ((hJ.2.2 z (hJ.2.1 _ _ x.2 hz)).unique ⟨x.2, hz⟩ ⟨y.2, hz'⟩)
  · rintro φ ⟨σ, hσ⟩ v i
    obtain ⟨P, hP, h1⟩ := translate (E := E) A J σ φ hσ
    let w : ℕ → M := fun k => match (Nat.unpair k).1 with
      | 0 => (v (Nat.unpair k).2).1
      | 5 => J
      | _ => A
    have hw : Fits A J w v :=
      ⟨fun l => by simp [w, nm], fun l => by simp [w, nm], fun l => by simp [w, nm]⟩
    obtain ⟨b, hb⟩ := sep_SD h hP w (nm 0 i) A
    obtain ⟨y, hy, hyb⟩ := (hJ.2.2 b fun x hx => ((hb x).1 hx).1).exists
    refine ⟨⟨y, hy⟩, fun x => ?_⟩
    rw [newMem_iff hJ (y := ⟨y, hy⟩) hyb, hb, h1 _ _ (hw.upd i x)]
    exact and_iff_right x.2

/-! The argument of Cantor -/

def tc (n : ℕ) : ℕ := [0, 1, 1, 1, 3, 3, 2, 1, 0, 4, 4, 2].getD n 0

theorem cantor_SD : SD E tc fun w => ∃ y, E y (w 11) ∧ ∃ u, (∀ r, E r u ↔ r = w 0) ∧
    Rel E (w 9) y u ∧ ∃ z, Rel E (w 10) y z ∧ ¬ E (w 0) z := by
  have h1 : SD E tc fun w => IsPair E (w 4) (w 1) (w 2) :=
    SD.pair (q := 6) (r := 7) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  have h2 : SD E tc fun w => IsPair E (w 5) (w 1) (w 3) :=
    SD.pair (q := 6) (r := 7) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  refine (SD.ex 1 (SD.and (SD.mem 1 11 rfl) (SD.ex 2 (SD.and
    (SD.all 8 (SD.iff (SD.mem 8 2 rfl) (SD.eq 8 0 rfl)))
    (SD.and (SD.ex 4 (SD.and (SD.mem 4 9 rfl) h1))
      (SD.ex 3 (SD.and (SD.ex 5 (SD.and (SD.mem 5 10 rfl) h2)) (SD.mem 0 3 rfl).not))))))).congr
    fun w => ?_
  simp [OMA.S_mo_432492.Rel, update]

theorem notCantorian (h : IsStrZ M E) {A J : M} (hJ : IsBij E A J) :
    ¬ ∃ S, IsInjToSingletons E A S := by
  rintro ⟨S, h1, h2⟩
  let w : ℕ → M := fun n => if n = 9 then S else if n = 10 then J else A
  obtain ⟨D, hD⟩ := sep_SD h cantor_SD w 0 A
  simp only [w, update, eq_rec_constant, dite_eq_ite] at hD
  norm_num at hD
  obtain ⟨y, hy, hyD⟩ := (hJ.2.2 D fun x hx => ((hD x).1 hx).1).exists
  obtain ⟨x, u, hx, hu, hyu⟩ := h1 y hy
  by_cases hxD : E x D
  · obtain ⟨-, y', hy', u', hu', hyu', z, hz, hxz⟩ := (hD x).1 hxD
    have h3 : u' = u := h.ext _ _ fun r => (hu' r).trans (hu r).symm
    subst h3
    have h4 := h2 _ _ _ hy' hy hyu' hyu
    subst h4
    rw [(hJ.1 _ hy').unique hz hyD] at hxz
    exact hxz hxD
  · exact hxD ((hD x).2 ⟨hx, y, hy, u, hu, hyu, D, hyD, hxD⟩)

/-! A model of NF is a model of stratified separation -/

/-- A bound for the names of the variables. -/
def bd : Fml → ℕ
  | .mem i j => max i j + 1
  | .eq i j => max i j + 1
  | .neg φ => bd φ
  | .and φ ψ => max (bd φ) (bd ψ)
  | .all i φ => max (i + 1) (bd φ)

theorem sat_congr (φ : Fml) : ∀ v w : ℕ → M, (∀ i < bd φ, v i = w i) →
    (Sat E v φ ↔ Sat E w φ) := by
  induction φ with
  | mem i j =>
    intro v w h
    simp only [bd] at h
    show E _ _ ↔ E _ _
    rw [h i (by omega), h j (by omega)]
  | eq i j =>
    intro v w h
    simp only [bd] at h
    show _ = _ ↔ _ = _
    rw [h i (by omega), h j (by omega)]
  | neg φ ih =>
    intro v w h
    exact not_congr (ih v w h)
  | and φ ψ ih ih' =>
    intro v w h
    simp only [bd] at h
    exact and_congr (ih v w fun i hi => h i (by omega)) (ih' v w fun i hi => h i (by omega))
  | all i φ ih =>
    intro v w h
    simp only [bd] at h
    refine forall_congr' fun x => ih _ _ fun k hk => ?_
    by_cases hki : k = i
    · subst hki
      rw [update_self, update_self]
    · rw [update_of_ne hki, update_of_ne hki]
      exact h k (by omega)

theorem typed_congr (φ : Fml) (σ τ : ℕ → ℕ) (h : ∀ i < bd φ, σ i = τ i) (hσ : Typed σ φ) :
    Typed τ φ := by
  induction φ with
  | mem i j =>
    simp only [bd] at h
    have h1 : σ j = σ i + 1 := hσ
    show τ j = τ i + 1
    rw [← h i (by omega), ← h j (by omega), h1]
  | eq i j =>
    simp only [bd] at h
    have h1 : σ i = σ j := hσ
    show τ i = τ j
    rw [← h i (by omega), ← h j (by omega), h1]
  | neg φ ih => exact ih h hσ
  | and φ ψ ih ih' =>
    simp only [bd] at h
    exact ⟨ih (fun i hi => h i (by omega)) hσ.1, ih' (fun i hi => h i (by omega)) hσ.2⟩
  | all i φ ih =>
    simp only [bd] at h
    exact ih (fun i hi => h i (by omega)) hσ

theorem comp_SD (h : IsNF M E) {P : (ℕ → M) → Prop} (hP : SD E τ P) (w : ℕ → M) (i : ℕ) :
    ∃ b, ∀ x, E x b ↔ P (update w i x) := by
  obtain ⟨φ, h1, h2⟩ := hP
  obtain ⟨b, hb⟩ := h.comprehension φ ⟨τ, h1⟩ w i
  exact ⟨b, fun x => (hb x).trans (h2 _)⟩

theorem nf_pairing (h : IsNF M E) (a b : M) : ∃ c, ∀ x, E x c ↔ x = a ∨ x = b := by
  have h1 : SD E (fun _ => 0) fun w => w 0 = w 1 ∨ w 0 = w 2 := (SD.eq 0 1 rfl).or (SD.eq 0 2 rfl)
  obtain ⟨c, hc⟩ := comp_SD h h1 (fun n => if n = 1 then a else b) 0
  refine ⟨c, fun x => (hc x).trans ?_⟩
  simp [update]

theorem nf_strZ (h : IsNF M E) : IsStrZ M E := by
  refine ⟨h.nonempty, h.ext, nf_pairing h, ?_, ?_, ?_⟩
  · intro a
    have h1 : SD E (fun n => n) fun w => ∃ y, E y (w 2) ∧ E (w 0) y := by
      refine (SD.ex 1 ((SD.mem 1 2 rfl).and (SD.mem 0 1 rfl))).congr fun w => ?_
      simp [update]
    obtain ⟨c, hc⟩ := comp_SD h h1 (fun _ => a) 0
    refine ⟨c, fun x => (hc x).trans ?_⟩
    simp [update]
  · intro a
    have h1 : SD E (fun n => if n = 1 then 0 else 1) fun w => ∀ y, E y (w 0) → E y (w 2) := by
      refine (SD.all 1 ((SD.mem 1 0 rfl).imp (SD.mem 1 2 rfl))).congr fun w => ?_
      simp [update]
    obtain ⟨c, hc⟩ := comp_SD h h1 (fun _ => a) 0
    refine ⟨c, fun x => (hc x).trans ?_⟩
    simp [update]
  · rintro φ ⟨σ, hσ⟩ v i a
    obtain ⟨k, hk⟩ : ∃ k, k = max (bd φ) (i + 1) := ⟨_, rfl⟩
    have hki : i ≠ k := by omega
    let σ' := update σ k (σ i + 1)
    have h1 : SD E σ' fun w => E (w i) (w k) ∧ Sat E w φ := by
      refine (SD.mem i k ?_).and ⟨φ, typed_congr φ σ σ' (fun n hn => ?_) hσ, fun _ => Iff.rfl⟩
      · show update σ k _ k = update σ k _ i + 1
        rw [update_self, update_of_ne hki]
      · exact (update_of_ne (by omega) _ _).symm
    obtain ⟨b, hb⟩ := comp_SD h h1 (update v k a) i
    refine ⟨b, fun x => (hb x).trans ?_⟩
    rw [update_self, update_of_ne hki.symm, update_self]
    refine and_congr Iff.rfl (sat_congr φ _ _ fun n hn => ?_)
    by_cases hni : n = i
    · subst hni
      rw [update_self, update_self]
    · rw [update_of_ne hni, update_of_ne hni, update_of_ne (by omega)]

theorem nf_bij (h : IsNF M E) : ∃ A J, IsBij E A J := by
  obtain ⟨m⟩ := h.nonempty
  have h1 : SD E (fun _ => 0) fun w => w 0 = w 0 := SD.eq 0 0 rfl
  obtain ⟨A, hA⟩ := comp_SD h h1 (fun _ => m) 0
  have hA' : ∀ x, E x A := fun x => (hA x).2 rfl
  have h2 : SD E (fun n => [2, 0, 1, 0].getD n 0) fun w => ∃ x, IsPair E (w 0) x x := by
    have h3 : SD E (fun n => [2, 0, 1, 0].getD n 0) fun w => IsPair E (w 0) (w 1) (w 1) :=
      SD.pair (q := 2) (r := 3) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
    refine (SD.ex 1 h3).congr fun w => ?_
    simp [update]
  obtain ⟨J, hJ⟩ := comp_SD h h2 (fun _ => m) 0
  simp only [update_self] at hJ
  have hrel : ∀ x z, Rel E J x z ↔ x = z := by
    intro x z
    constructor
    · rintro ⟨p, hp, hpx⟩
      obtain ⟨y, hy⟩ := (hJ p).1 hp
      have key : ∀ q, E q p → ∀ r, E r q → r = y := by
        intro q hq r hr
        rcases (hy q).1 hq with h4 | h4
        · exact (h4 r).1 hr
        · exact or_self_iff.1 ((h4 r).1 hr)
      obtain ⟨c, hc⟩ := nf_pairing h x z
      have h5 : E c p := (hpx c).2 (Or.inr hc)
      rw [key c h5 x ((hc x).2 (Or.inl rfl)), key c h5 z ((hc z).2 (Or.inr rfl))]
    · rintro rfl
      obtain ⟨c, hc⟩ := nf_pairing h x x
      obtain ⟨p, hp⟩ := nf_pairing h c c
      have h4 : IsPair E p x x := by
        intro q
        rw [hp]
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr hc
          · exact Or.inr hc
        · intro h5
          refine Or.inl (h.ext _ _ fun r => ?_)
          rw [hc]
          rcases h5 with h5 | h5
          · rw [h5, or_self_iff]
          · exact h5 r
      exact ⟨p, (hJ p).2 ⟨x, h4⟩, h4⟩
  refine ⟨A, J, ?_, fun _ _ _ _ y _ => hA' y, ?_⟩
  · intro x _
    exact ⟨x, (hrel x x).2 rfl, fun z hz => ((hrel x z).1 hz).symm⟩
  · intro z _
    exact ⟨z, ⟨hA' z, (hrel z z).2 rfl⟩, fun x hx => (hrel x z).1 hx.2⟩

end P432492

open P432492 in
theorem OMA.solution : type_of% @OMA.S_mo_432492.main := by
  refine ⟨fun M E h A J hJ => ⟨isNF h hJ, notCantorian h hJ⟩, ?_, ?_⟩
  · rintro ⟨M, E, h⟩
    exact ⟨M, E, nf_strZ h, nf_bij h⟩
  · rintro ⟨M, E, h, A, J, hJ⟩
    exact ⟨_, _, isNF h hJ⟩
