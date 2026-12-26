import OMAStatements.S_mo_245350

open OMA.S_mo_245350

namespace OMA.P245350

open scoped Classical

variable {K : Type} [Field K]

theorem bd_apply {V E : Type} [Fintype E] (src tgt : E → V) (x : E → K) (v : V) :
    bd K src tgt x v = ∑ e, x e * ((if tgt e = v then 1 else 0) - (if src e = v then 1 else 0)) := rfl

theorem mem_rel {V E : Type} [Fintype E] (src tgt : E → V) (P : Set V) (x : E → K) :
    x ∈ relCycles K src tgt P ↔ ∀ v ∉ P, bd K src tgt x v = 0 := Iff.rfl

theorem bd_single {V E : Type} [Fintype E] (src tgt : E → V) (e : E) (v : V) :
    bd K src tgt (Pi.single e 1) v = (if tgt e = v then 1 else 0) - (if src e = v then 1 else 0) := by
  rw [bd_apply, Finset.sum_eq_single e]
  · rw [Pi.single_eq_same, one_mul]
  · intro e' _ h
    rw [Pi.single_eq_of_ne h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- the boundary map to the vertices that are not marked -/
noncomputable def bdP {V E : Type} [Fintype E] (src tgt : E → V) (P : Set V) : (E → K) →ₗ[K] ({v // v ∉ P} → K) :=
  (LinearMap.funLeft K K (fun v : {v // v ∉ P} => v.1)).comp (bd K src tgt)

theorem ker_bdP {V E : Type} [Fintype E] (src tgt : E → V) (P : Set V) :
    LinearMap.ker (bdP (K := K) src tgt P) = relCycles K src tgt P := by
  ext x
  rw [LinearMap.mem_ker, mem_rel]
  constructor
  · intro h v hv
    exact congrFun h ⟨v, hv⟩
  · intro h
    funext v
    exact h v.1 v.2

theorem surj {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V) (P : Set V) (h : Marked src tgt P) :
    LinearMap.range (bdP (K := K) src tgt P) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply hf
  let g : V → K := fun v => if hv : v ∈ P then 0 else f (Pi.single ⟨v, hv⟩ 1)
  have hedge : ∀ e, g (src e) = g (tgt e) := by
    intro e
    have h1 : f (bdP src tgt P (Pi.single e 1)) = 0 := hle ⟨_, rfl⟩
    let s : V → ({v // v ∉ P} → K) := fun v => if hv : v ∈ P then 0 else Pi.single ⟨v, hv⟩ 1
    have h2 : bdP (K := K) src tgt P (Pi.single e 1) = s (tgt e) - s (src e) := by
      funext v
      have h3 : ∀ w : V, s w v = if w = v.1 then 1 else 0 := by
        intro w
        show (if hv : w ∈ P then (0 : {v // v ∉ P} → K) else Pi.single ⟨w, hv⟩ 1) v = _
        by_cases hw : w ∈ P
        · rw [dif_pos hw, if_neg]
          · rfl
          · rintro rfl
            exact v.2 hw
        · rw [dif_neg hw, Pi.single_apply]
          by_cases hwv : w = v.1
          · rw [if_pos hwv, if_pos (Subtype.ext hwv.symm)]
          · rw [if_neg hwv, if_neg]
            intro h4
            exact hwv (congrArg Subtype.val h4).symm
      rw [Pi.sub_apply, h3, h3]
      exact bd_single src tgt e v.1
    have h5 : ∀ w, f (s w) = g w := by
      intro w
      by_cases hw : w ∈ P
      · simp only [s, g, dif_pos hw, map_zero]
      · simp only [s, g, dif_neg hw]
    rw [h2, map_sub, h5, h5] at h1
    exact (sub_eq_zero.1 h1).symm
  have hjoin : ∀ v w, Joined src tgt v w → g v = g w := by
    intro v w hvw
    induction hvw with
    | rel v w h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact hedge e
    | refl v => rfl
    | symm v w _ ih => exact ih.symm
    | trans u v w _ _ ih1 ih2 => exact ih1.trans ih2
  have hzero : ∀ v, g v = 0 := by
    intro v
    obtain ⟨p, hp, hvp⟩ := h v
    rw [hjoin v p hvp]
    exact dif_pos hp
  refine LinearMap.pi_ext' fun v => LinearMap.ext_ring ?_
  have h6 := hzero v.1
  simp only [g, dif_neg v.2] at h6
  simpa using h6

theorem rank {V E : Type} [Fintype V] [Fintype E] (src tgt : E → V) (P : Finset V) (h : Marked src tgt (P : Set V)) :
    Module.finrank K (relCycles K src tgt (P : Set V)) + Fintype.card V = P.card + Fintype.card E := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (bdP (K := K) src tgt (P : Set V))
  rw [surj src tgt _ h, finrank_top, ker_bdP, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Fintype.card {v // v ∉ (P : Set V)} + P.card = Fintype.card V := by
    have h3 : Fintype.card {v // v ∉ (P : Set V)} = Fintype.card V - Fintype.card {v // v ∈ P} := by
      rw [← Fintype.card_subtype_compl]
      exact Fintype.card_congr (Equiv.refl _)
    have h4 := P.card_le_univ
    rw [h3, Fintype.card_coe]
    omega
  omega

theorem ranks (V E : Type) [Fintype V] [Fintype E] (src tgt : E → V) (P : Finset V) (h : Marked src tgt (P : Set V)) :
    Fintype.card V ≤ P.card + Fintype.card E ∧
      (∀ k, Module.finrank K (State K src tgt (P : Set V) k) = (P.card + Fintype.card E - Fintype.card V).choose k) ∧
      ∑ k ∈ Finset.range (P.card + Fintype.card E - Fintype.card V + 1),
        Module.finrank K (State K src tgt (P : Set V) k) = 2 ^ (P.card + Fintype.card E - Fintype.card V) := by
  have h1 := rank (K := K) src tgt P h
  have h2 : ∀ k, Module.finrank K (State K src tgt (P : Set V) k) =
      (P.card + Fintype.card E - Fintype.card V).choose k := by
    intro k
    rw [exteriorPower.finrank_eq]
    congr 1
    omega
  refine ⟨by omega, h2, ?_⟩
  rw [Finset.sum_congr rfl fun k _ => h2 k, Nat.sum_range_choose]

theorem closed (V E : Type) [Fintype V] [Fintype E] (src tgt : E → V) (hV : Nonempty V)
    (h : ∀ v w, Joined src tgt v w) :
    Module.finrank K (relCycles K src tgt ∅) + Fintype.card V = Fintype.card E + 1 := by
  obtain ⟨p⟩ := hV
  have h1 := rank (K := K) src tgt {p} fun v => ⟨p, by simp, h v p⟩
  have h2 : relCycles K src tgt (({p} : Finset V) : Set V) = relCycles K src tgt ∅ := by
    ext x
    rw [mem_rel, mem_rel]
    constructor
    · intro hx v _
      by_cases hv : v = p
      · subst hv
        have h3 : ∑ w, bd K src tgt x w = 0 := by
          simp only [bd_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun e _ => ?_
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          simp
        rw [Finset.sum_eq_single v (fun w _ hw => hx w (by simpa using hw))
          (fun h => absurd (Finset.mem_univ v) h)] at h3
        exact h3
      · exact hx v (by simpa using hv)
    · intro hx v _
      exact hx v (Set.notMem_empty v)
  rw [h2, Finset.card_singleton] at h1
  omega

theorem bd_sum {V E₁ E₂ : Type} [Fintype E₁] [Fintype E₂] (s₁ t₁ : E₁ → V) (s₂ t₂ : E₂ → V) (x : E₁ ⊕ E₂ → K) (v : V) :
    bd K (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) x v =
      bd K s₁ t₁ (fun e => x (Sum.inl e)) v + bd K s₂ t₂ (fun e => x (Sum.inr e)) v := by
  simp only [bd_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem bd_away {V E : Type} [Fintype E] (src tgt : E → V) (x : E → K) (v : V) (h : ∀ e, src e ≠ v ∧ tgt e ≠ v) :
    bd K src tgt x v = 0 := by
  rw [bd_apply]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [if_neg (h e).1, if_neg (h e).2, sub_zero, mul_zero]

theorem glue (V E₁ E₂ : Type) [Fintype E₁] [Fintype E₂] (s₁ t₁ : E₁ → V) (s₂ t₂ : E₂ → V) (P : Set V)
    (h : ∀ v ∉ P, (∀ e, s₁ e ≠ v ∧ t₁ e ≠ v) ∨ (∀ e, s₂ e ≠ v ∧ t₂ e ≠ v)) :
    ∃ f : relCycles K (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) P ≃ₗ[K] relCycles K s₁ t₁ P × relCycles K s₂ t₂ P,
        ∀ x, ((f x).1 : E₁ → K) = (fun e => (x : E₁ ⊕ E₂ → K) (Sum.inl e)) ∧
          ((f x).2 : E₂ → K) = (fun e => (x : E₁ ⊕ E₂ → K) (Sum.inr e)) := by
  have hmem : ∀ x : E₁ ⊕ E₂ → K, x ∈ relCycles K (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) P ↔
      (fun e => x (Sum.inl e)) ∈ relCycles K s₁ t₁ P ∧ (fun e => x (Sum.inr e)) ∈ relCycles K s₂ t₂ P := by
    intro x
    simp only [mem_rel, bd_sum]
    constructor
    · intro hx
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rcases h v hv with h1 | h1
        · exact bd_away _ _ _ _ h1
        · simpa [bd_away s₂ t₂ _ v h1] using hx v hv
      · rcases h v hv with h1 | h1
        · simpa [bd_away s₁ t₁ _ v h1] using hx v hv
        · exact bd_away _ _ _ _ h1
    · rintro ⟨h1, h2⟩ v hv
      rw [h1 v hv, h2 v hv, add_zero]
  refine ⟨{ toFun := fun x => (⟨_, ((hmem x.1).1 x.2).1⟩, ⟨_, ((hmem x.1).1 x.2).2⟩)
            map_add' := fun x y => rfl
            map_smul' := fun c x => rfl
            invFun := fun y => ⟨Sum.elim y.1.1 y.2.1, (hmem _).2 ⟨y.1.2, y.2.2⟩⟩
            left_inv := fun x => Subtype.ext (by
              funext e
              rcases e with e | e <;> rfl)
            right_inv := fun y => rfl }, fun x => ⟨rfl, rfl⟩⟩

end OMA.P245350

theorem OMA.solution : type_of% @OMA.S_mo_245350.main := fun _ _ =>
  ⟨OMA.P245350.ranks, OMA.P245350.closed, OMA.P245350.glue⟩
