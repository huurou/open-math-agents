import OMAStatements.S_mo_306772

/-!
Source: https://mathoverflow.net/questions/306772
Credit: @Kay0k1

Soundness of the calculus in full type structures, applied to an arbitrary model, to one point and to the
natural numbers.
-/

namespace OMA.S_mo_306772

variable {D : Type}

lemma val_ren {Γ Δ : Tys} (r : Ren Γ Δ) (ρ : Env D Δ) : ∀ {ts : Tys} (a : Args Γ ts),
    (a.ren r).val ρ = a.val (fun t x => ρ t (r t x) : Env D Γ)
  | _, .nil => rfl
  | _, .cons x a => by
    change (ρ _ (r _ x), (a.ren r).val ρ) = (ρ _ (r _ x), a.val (fun t x => ρ t (r t x) : Env D Γ))
    rw [val_ren r ρ a]

lemma push_lift {Γ Δ : Tys} (r : Ren Γ Δ) (ρ : Env D Δ) {s : Ty} (d : Dom D s) :
    (fun t x => ρ.push d t (r.lift s t x) : Env D (.cons s Γ))
      = Env.push (fun t x => ρ t (r t x) : Env D Γ) d := by
  funext t x
  cases x <;> rfl

lemma holds_ren : ∀ {Γ Δ : Tys} (φ : Fml Γ) (r : Ren Γ Δ) (ρ : Env D Δ),
    (φ.ren r).Holds ρ ↔ φ.Holds (fun t x => ρ t (r t x) : Env D Γ)
  | _, _, .app (ts := ts) R a, r, ρ => by
    change (show Doms D ts → Prop from ρ _ (r _ R)) ((a.ren r).val ρ) ↔
      (show Doms D ts → Prop from ρ _ (r _ R)) (a.val (fun t x => ρ t (r t x)))
    rw [val_ren]
  | _, _, .bot, _, _ => Iff.rfl
  | _, _, .imp φ ψ, r, ρ => imp_congr (holds_ren φ r ρ) (holds_ren ψ r ρ)
  | _, _, .all t φ, r, ρ => by
    refine forall_congr' fun d => (holds_ren φ (r.lift t) (ρ.push d)).trans ?_
    rw [push_lift]

lemma holds_neg {Γ : Tys} (φ : Fml Γ) (ρ : Env D Γ) : φ.neg.Holds ρ ↔ ¬ φ.Holds ρ := Iff.rfl

lemma holds_and {Γ : Tys} (φ ψ : Fml Γ) (ρ : Env D Γ) :
    (φ.and ψ).Holds ρ ↔ φ.Holds ρ ∧ ψ.Holds ρ := by
  change ¬ (φ.Holds ρ → ¬ ψ.Holds ρ) ↔ _
  tauto

lemma holds_iff {Γ : Tys} (φ ψ : Fml Γ) (ρ : Env D Γ) :
    (φ.iff ψ).Holds ρ ↔ (φ.Holds ρ ↔ ψ.Holds ρ) := by
  refine (holds_and _ _ ρ).trans ?_
  change (φ.Holds ρ → ψ.Holds ρ) ∧ (ψ.Holds ρ → φ.Holds ρ) ↔ _
  tauto

lemma holds_ex {Γ : Tys} (t : Ty) (φ : Fml (.cons t Γ)) (ρ : Env D Γ) :
    (Fml.ex t φ).Holds ρ ↔ ∃ d, φ.Holds (ρ.push d) := by
  change ¬ (∀ d, ¬ φ.Holds (ρ.push d)) ↔ _
  push Not
  rfl

/-- Several values at once. -/
def pushN {Γ : Tys} : (ts : Tys) → Env D Γ → Doms D ts → Env D (extend ts Γ)
  | .nil, ρ, _ => ρ
  | .cons _ ts, ρ, xs => (pushN ts ρ xs.2).push xs.1

lemma holds_alls {Γ : Tys} : ∀ (ts : Tys) (φ : Fml (extend ts Γ)) (ρ : Env D Γ),
    (alls ts φ).Holds ρ ↔ ∀ xs, φ.Holds (pushN ts ρ xs)
  | .nil, _, _ => ⟨fun h _ => h, fun h => h ()⟩
  | .cons t ts, φ, ρ =>
    (holds_alls ts (.all t φ) ρ).trans ⟨fun h p => h p.2 p.1, fun h xs d => h (d, xs)⟩

lemma pushN_upN {Γ : Tys} : ∀ (ts : Tys) (ρ : Env D Γ) (xs : Doms D ts) (t : Ty) (x : Var Γ t),
    pushN ts ρ xs t (upN ts t x) = ρ t x
  | .nil, _, _, _, _ => rfl
  | .cons _ ts, ρ, xs, t, x => pushN_upN ts ρ xs.2 t x

lemma val_vars {Γ : Tys} : ∀ (ts : Tys) (ρ : Env D Γ) (xs : Doms D ts),
    (vars ts).val (pushN ts ρ xs) = xs
  | .nil, _, _ => rfl
  | .cons t ts, ρ, xs => by
    change (xs.1, ((vars ts).ren (up _ t)).val ((pushN ts ρ xs.2).push xs.1)) = xs
    rw [val_ren]
    change (xs.1, (vars ts).val (pushN ts ρ xs.2)) = xs
    rw [val_vars ts ρ xs.2]
    rfl

lemma pushN_liftN {Γ Δ : Tys} (r : Ren Γ Δ) : ∀ (ts : Tys) (ρ : Env D Δ) (xs : Doms D ts),
    (fun t x => pushN ts ρ xs t (liftN r ts t x) : Env D (extend ts Γ))
      = pushN ts (fun t x => ρ t (r t x) : Env D Γ) xs
  | .nil, _, _ => rfl
  | .cons s ts, ρ, xs => by
    refine (push_lift (liftN r ts) (pushN ts ρ xs.2) xs.1).trans ?_
    rw [pushN_liftN r ts ρ xs.2]
    rfl

lemma holds_comp {Γ : Tys} (ts : Tys) (φ : Fml (extend ts Γ)) (ρ : Env D Γ) :
    (comprehension ts φ).Holds ρ := by
  let R : Dom D (.rel ts) := fun xs : Doms D ts => φ.Holds (pushN ts ρ xs)
  refine (holds_ex _ _ ρ).2 ⟨R, (holds_alls ts _ _).2 fun xs => (holds_iff _ _ _).2 ?_⟩
  refine Iff.trans ?_ (holds_ren φ _ _).symm
  rw [pushN_liftN]
  change (show Doms D ts → Prop from pushN ts (ρ.push R) xs _ (upN ts _ .zero))
    ((vars ts).val (pushN ts (ρ.push R) xs)) ↔ φ.Holds (pushN ts ρ xs)
  rw [pushN_upN, val_vars]
  exact Iff.rfl

theorem sound [Nonempty D] {Γ : Tys} {T : Set (Fml Γ)} {φ : Fml Γ} (h : Prf T φ) :
    ∀ ρ : Env D Γ, (∀ ψ ∈ T, ψ.Holds ρ) → φ.Holds ρ := by
  have wk : ∀ {Γ : Tys} {H : Set (Fml Γ)} {s : Ty} (ρ : Env D Γ) (d : Dom D s),
      (∀ ψ ∈ H, ψ.Holds ρ) → ∀ ψ ∈ Fml.ren (up Γ s) '' H, ψ.Holds (ρ.push d) := by
    rintro Γ H s ρ d hH _ ⟨ψ, hψ, rfl⟩
    exact (holds_ren ψ _ _).2 (hH ψ hψ)
  induction h with
  | hyp h => exact fun ρ hρ => hρ _ h
  | impI _ ih =>
    intro ρ hρ h1
    refine ih ρ fun ψ hψ => ?_
    rcases hψ with rfl | hψ
    · exact h1
    · exact hρ ψ hψ
  | impE _ _ ih₁ ih₂ => exact fun ρ hρ => ih₁ ρ hρ (ih₂ ρ hρ)
  | dne _ ih => exact fun ρ hρ => Classical.not_not.1 (ih ρ hρ)
  | allI _ ih => exact fun ρ hρ d => ih (ρ.push d) (wk ρ d hρ)
  | allE y _ ih =>
    intro ρ hρ
    refine (holds_ren _ _ _).2 ?_
    have h1 := ih ρ hρ (ρ _ y)
    have h2 : (fun t x => ρ t (point y t x) : Env D _) = ρ.push (ρ _ y) := by
      funext t x
      cases x <;> rfl
    exact h2 ▸ h1
  | nonempty _ ih =>
    intro ρ hρ
    obtain ⟨d⟩ := (inferInstance : Nonempty D)
    let d' : Dom D .i := d
    exact (holds_ren _ (up _ .i) (ρ.push d')).1 (ih (ρ.push d') (wk ρ d' hρ))
  | comp ts φ => exact fun ρ _ => holds_comp ts φ ρ

mutual
theorem finDom : ∀ t : Ty, Finite (Dom Unit t)
  | .i => inferInstanceAs (Finite Unit)
  | .rel ts => by
    have := finDoms ts
    exact inferInstanceAs (Finite (Doms Unit ts → Prop))
theorem finDoms : ∀ ts : Tys, Finite (Doms Unit ts)
  | .nil => inferInstanceAs (Finite Unit)
  | .cons t ts => by
    have := finDom t
    have := finDoms ts
    exact inferInstanceAs (Finite (Dom Unit t × Doms Unit ts))
end

/-! ### Infinity: a transitive irreflexive relation without maximal elements -/

/-- The atom `x < y`. -/
def lt {Γ : Tys} (R : Var Γ (.rel (.cons .i (.cons .i .nil)))) (x y : Var Γ .i) : Fml Γ :=
  .app R (.cons x (.cons y .nil))

def irr : Fml binary := .all .i (lt (.succ .zero) .zero .zero).neg

def tra : Fml binary := .all .i (.all .i (.all .i
  (.imp (lt (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) (.succ .zero))
    (.imp (lt (.succ (.succ (.succ .zero))) (.succ .zero) .zero)
      (lt (.succ (.succ (.succ .zero))) (.succ (.succ .zero)) .zero)))))

def ser : Fml binary := .all .i (.ex .i (lt (.succ (.succ .zero)) (.succ .zero) .zero))

def infAx : Fml binary := irr.and (tra.and ser)

/-- The relation given by an environment. -/
def relOf (ρ : Env D binary) (x y : D) : Prop :=
  (show Doms D (.cons .i (.cons .i .nil)) → Prop from ρ _ .zero) (x, y, ())

lemma holds_inf (ρ : Env D binary) : infAx.Holds ρ ↔ (∀ x, ¬ relOf ρ x x) ∧
    (∀ x y z, relOf ρ x y → relOf ρ y z → relOf ρ x z) ∧ ∀ x, ∃ y, relOf ρ x y := by
  refine (holds_and _ _ ρ).trans (and_congr Iff.rfl ((holds_and _ _ ρ).trans
    (and_congr Iff.rfl ?_)))
  exact forall_congr' fun x => holds_ex _ _ _

lemma infinite_of [Nonempty D] (r : D → D → Prop) (h1 : ∀ x, ¬ r x x)
    (h2 : ∀ x y z, r x y → r y z → r x z) (h3 : ∀ x, ∃ y, r x y) : Infinite D := by
  choose f hf using h3
  obtain ⟨a⟩ := (inferInstance : Nonempty D)
  have h4 : ∀ n j, r (f^[n] a) (f^[n + j + 1] a) := by
    intro n j
    induction j with
    | zero =>
      rw [add_zero, Function.iterate_succ_apply']
      exact hf _
    | succ j ih =>
      refine h2 _ _ _ ih ?_
      rw [← add_assoc n j 1, Function.iterate_succ_apply' f (n + j + 1)]
      exact hf _
  have h5 : ∀ n m, n < m → f^[n] a ≠ f^[m] a := by
    intro n m hnm he
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h6 := h4 n j
    rw [← he] at h6
    exact h1 _ h6
  refine Infinite.of_injective (fun n : ℕ => f^[n] a) fun n m he => ?_
  rcases lt_trichotomy n m with h | h | h
  · exact absurd he (h5 n m h)
  · exact h
  · exact absurd he.symm (h5 m n h)

/-- The natural numbers with their order. -/
def natEnv : Env ℕ binary
  | _, .zero => (fun p : Doms ℕ (.cons .i (.cons .i .nil)) =>
      @LT.lt ℕ _ (show ℕ × ℕ × Unit from p).1 (show ℕ × ℕ × Unit from p).2.1)

lemma relOf_nat (x y : ℕ) : relOf natEnv x y ↔ x < y := Iff.rfl

end OMA.S_mo_306772

open OMA.S_mo_306772 in
theorem OMA.solution : type_of% @OMA.S_mo_306772.main := by
  refine ⟨fun T φ h D _ ρ hρ => sound h ρ hρ, ⟨fun h => ?_, finDom⟩, infAx, ?_, ?_, fun h => ?_⟩
  · exact sound (D := Unit) h (fun _ x => nomatch x) (fun _ hψ => absurd hψ (Set.notMem_empty _))
  · simp [infAx, irr, tra, ser, lt, Fml.and, Fml.neg, Fml.ex, Fml.FirstOrder]
  · intro D _ ρ h
    obtain ⟨h1, h2, h3⟩ := (holds_inf ρ).1 h
    exact infinite_of (relOf ρ) h1 h2 h3
  · refine sound (D := ℕ) h natEnv fun ψ hψ => ?_
    rw [Set.mem_singleton_iff.1 hψ]
    refine (holds_inf natEnv).2 ⟨fun x => ?_, fun x y z => ?_, fun x => ⟨Nat.succ x, ?_⟩⟩
    · rw [relOf_nat]
      exact Nat.lt_irrefl x
    · rw [relOf_nat, relOf_nat, relOf_nat]
      exact Nat.lt_trans
    · rw [relOf_nat]
      exact Nat.lt_succ_self x
