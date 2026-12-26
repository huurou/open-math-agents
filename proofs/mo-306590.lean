import OMAStatements.S_mo_306590

open OMA.S_mo_306590

namespace P306590

section general

variable {P : Type} [PartialOrder P] {Dn : Set (Set P)} {Au : Set (P ≃o P)}
  {Sn : Set (Set P → Prop)}

/-- generic filters exist below every condition -/
theorem exists_generic (hD : Dn.Countable) (p : P) : ∃ G, IsGeneric Dn G ∧ p ∈ G := by
  classical
  have h1 : ∃ s : ℕ → Set P, ∀ D ∈ Dn, ∃ n, s n = D := by
    rcases Dn.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => ∅, fun D hD => absurd hD (Set.notMem_empty D)⟩
    · obtain ⟨s, hs⟩ := hD.exists_eq_range hne
      exact ⟨s, fun D h => by rw [hs] at h; exact h⟩
  obtain ⟨s, hs⟩ := h1
  have h2 : ∀ (n : ℕ) (q : P), ∃ r ≤ q, (∀ p, ∃ q ≤ p, q ∈ s n) → r ∈ s n := by
    intro n q
    by_cases h : ∀ p, ∃ q ≤ p, q ∈ s n
    · obtain ⟨r, hr, hrs⟩ := h q
      exact ⟨r, hr, fun _ => hrs⟩
    · exact ⟨q, le_rfl, fun h' => absurd h' h⟩
  choose st hst1 hst2 using h2
  let c : ℕ → P := fun n => Nat.rec p (fun n q => st n q) n
  have hc : ∀ n, c (n + 1) = st n (c n) := fun n => rfl
  have hanti : Antitone c := antitone_nat_of_succ_le fun n => by rw [hc]; exact hst1 _ _
  refine ⟨{q | ∃ n, c n ≤ q}, ⟨⟨p, 0, le_rfl⟩, ?_, ?_, ?_⟩, 0, le_rfl⟩
  · rintro q ⟨n, hn⟩ r hr
    exact ⟨n, hn.trans hr⟩
  · rintro q ⟨n, hn⟩ r ⟨m, hm⟩
    exact ⟨c (max n m), ⟨_, le_rfl⟩, (hanti (le_max_left _ _)).trans hn,
      (hanti (le_max_right _ _)).trans hm⟩
  · intro D hD hdense
    obtain ⟨n, rfl⟩ := hs D hD
    exact ⟨c (n + 1), ⟨n + 1, le_rfl⟩, by rw [hc]; exact hst2 n _ hdense⟩

theorem image_generic (hS : Semantics Dn Au Sn) {e : P ≃o P} (he : e ∈ Au) {G : Set P}
    (hG : IsGeneric Dn G) : IsGeneric Dn (e '' G) := by
  refine ⟨hG.nonempty.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ q hq
    exact ⟨e.symm q, hG.up p hp _ (e.le_symm_apply.2 hq), e.apply_symm_apply q⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, h1, h2⟩ := hG.dir p hp q hq
    exact ⟨e r, ⟨r, hr, rfl⟩, e.monotone h1, e.monotone h2⟩
  · intro D hD hdense
    obtain ⟨p, hp, hpD⟩ := hG.meets _ (hS.pres e he D hD) (by
      intro p
      obtain ⟨q, hq, hqD⟩ := hdense (e p)
      exact ⟨e.symm q, e.symm_apply_le.2 hq, by simpa using hqD⟩)
    exact ⟨e p, ⟨p, hp, rfl⟩, hpD⟩

theorem transfer (hD : Dn.Countable) (hS : Semantics Dn Au Sn) (hA : Homogeneous Au)
    {G H : Set P} (hG : IsGeneric Dn G) (hH : IsGeneric Dn H) {φ : Set P → Prop} (hφ : φ ∈ Sn)
    (h : φ G) : φ H := by
  by_contra hn
  obtain ⟨p, -, hp⟩ := hS.truth φ hφ G hG h
  obtain ⟨q, -, hq⟩ := hS.truth _ (hS.neg φ hφ) H hH hn
  obtain ⟨e, he, r, hr1, hr2⟩ := hA p q
  obtain ⟨K, hK, hrK⟩ := exists_generic hD (e.symm r)
  have h1 : φ K := hp K hK (hK.up _ hrK _ (e.symm_apply_le.2 hr1))
  have h2 : IsGeneric Dn (e '' K) := image_generic hS he hK
  have h3 : r ∈ e '' K := ⟨e.symm r, hrK, e.apply_symm_apply r⟩
  exact hq _ h2 (h2.up _ h3 _ hr2) ((hS.inv φ hφ e he K hK).2 h1)

theorem same (hD : Dn.Countable) (hS : Semantics Dn Au Sn) (hA : Homogeneous Au)
    (G H : Set P) (hG : IsGeneric Dn G) (hH : IsGeneric Dn H) (φ : Set P → Prop) (hφ : φ ∈ Sn) :
    φ G ↔ φ H :=
  ⟨transfer hD hS hA hG hH hφ, transfer hD hS hA hH hG hφ⟩

end general

theorem coh_le {p q : Coh} : p ≤ q ↔ List.IsPrefix (α := Bool) q p := Iff.rfl

/-- the flip of the places in s -/
def fl (s : Finset ℕ) (x : ℕ → Bool) : ℕ → Bool := fun i => if i ∈ s then !(x i) else x i

def lfl (s : Finset ℕ) (p : List Bool) : List Bool := p.mapIdx fun i b => if i ∈ s then !b else b

theorem lfl_lfl (s : Finset ℕ) (p : List Bool) : lfl s (lfl s p) = p := by
  unfold lfl
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    by_cases h : i ∈ s <;> simp [h]

theorem lfl_mono (s : Finset ℕ) {p q : List Bool} (h : p <+: q) : lfl s p <+: lfl s q := by
  obtain ⟨t, rfl⟩ := h
  unfold lfl
  rw [List.mapIdx_append]
  exact List.prefix_append _ _

theorem lfl_range (s : Finset ℕ) (x : ℕ → Bool) (n : ℕ) :
    lfl s ((List.range n).map x) = (List.range n).map (fl s x) := by
  unfold lfl fl
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

def flIso (s : Finset ℕ) : Coh ≃o Coh where
  toFun := lfl s
  invFun := lfl s
  left_inv := lfl_lfl s
  right_inv := lfl_lfl s
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      have := lfl_mono s (coh_le.1 h)
      have h2 : List.IsPrefix (α := Bool) (lfl s (lfl s q)) (lfl s (lfl s p)) := this
      have hp : lfl s (lfl s p) = p := lfl_lfl s p
      have hq : lfl s (lfl s q) = q := lfl_lfl s q
      exact hq ▸ hp ▸ h2
    · intro h
      exact lfl_mono s h

theorem flIso_mem (s : Finset ℕ) : flIso s ∈ Flips := ⟨s, fun x n => lfl_range s x n⟩

theorem homogeneous : Homogeneous Flips := by
  classical
  intro p q
  let p' : List Bool := p
  let q' : List Bool := q
  let s : Finset ℕ := (Finset.range p'.length).filter fun i => p'.getD i false ≠ q'.getD i false
  have key : ∀ i (h1 : i < (lfl s p').length) (h2 : i < q'.length), (lfl s p')[i] = q'[i] := by
    intro i h1 h2
    have h3 : i < p'.length := by simpa [lfl] using h1
    have h4 : i ∈ s ↔ p'[i] ≠ q'[i] := by simp [s, h3, h2]
    simp only [lfl, List.getElem_mapIdx]
    by_cases h : i ∈ s
    · rw [if_pos h]
      have := h4.1 h
      cases h5 : p'[i] <;> cases h6 : q'[i] <;> simp_all
    · rw [if_neg h]
      exact not_not.1 fun h' => h (h4.2 h')
  refine ⟨flIso s, flIso_mem s, ?_⟩
  rcases le_total (lfl s p').length q'.length with h | h
  · refine ⟨q, ?_, le_rfl⟩
    show List.IsPrefix (lfl s p') q'
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      rw [List.getElem_take]
      exact key i h1 _
  · refine ⟨flIso s p, le_rfl, ?_⟩
    show List.IsPrefix q' (lfl s p')
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      rw [List.getElem_take]
      exact (key i _ h1).symm

theorem range_prefix (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (List.range m).map x <+: (List.range n).map x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.range_add, List.map_append]
  exact List.prefix_append _ _

theorem initial_generic {Dn : Set (Set Coh)} {x : ℕ → Bool}
    (h : ∀ D ∈ Dn, (∀ p, ∃ q ≤ p, q ∈ D) → ∃ p ∈ initial x, p ∈ D) :
    IsGeneric Dn (initial x) := by
  refine ⟨⟨_, 0, rfl⟩, ?_, ?_, h⟩
  · rintro _ ⟨n, rfl⟩ q hq
    have h1 : List.IsPrefix (α := Bool) q ((List.range n).map x) := hq
    refine ⟨List.length (α := Bool) q, ?_⟩
    have h2 := h1.length_le
    have h3 := List.prefix_iff_eq_take.1 h1
    have h4 := List.prefix_iff_eq_take.1 (range_prefix x (m := List.length (α := Bool) q) (n := n)
      (by simpa using h2))
    rw [List.length_map, List.length_range] at h4
    exact h3.trans h4.symm
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨_, ⟨max n m, rfl⟩, range_prefix x (le_max_left _ _), range_prefix x (le_max_right _ _)⟩

/-- reals which meet a dense set form a dense open set -/
theorem residual_meets {D : Set Coh} (hD : ∀ p, ∃ q ≤ p, q ∈ D) :
    {x : ℕ → Bool | ∃ p ∈ initial x, p ∈ D} ∈ residual (ℕ → Bool) := by
  have hcyl : ∀ (x : ℕ → Bool) (n : ℕ), IsOpen {y : ℕ → Bool | ∀ i ∈ Finset.range n, y i = x i} := by
    intro x n
    have : {y : ℕ → Bool | ∀ i ∈ Finset.range n, y i = x i} =
        ⋂ i ∈ Finset.range n, {y | y i = x i} := by ext y; simp
    rw [this]
    refine isOpen_biInter_finset fun i _ => ?_
    exact (isOpen_discrete ({x i} : Set Bool)).preimage (continuous_apply (A := fun _ : ℕ => Bool) i)
  refine residual_of_dense_open ?_ ?_
  · refine isOpen_iff_forall_mem_open.2 ?_
    rintro x ⟨_, ⟨n, rfl⟩, hp⟩
    refine ⟨{y | ∀ i ∈ Finset.range n, y i = x i}, ?_, hcyl x n, fun i _ => rfl⟩
    intro y hy
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    have : (List.range n).map y = (List.range n).map x :=
      List.map_congr_left fun i hi => hy i (Finset.mem_range.2 (List.mem_range.1 hi))
    rw [this]
    exact hp
  · refine dense_iff_inter_open.2 ?_
    rintro U hU ⟨x, hx⟩
    obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hU x hx
    obtain ⟨q, hq, hqD⟩ := hD ((List.range (I.sup id + 1)).map x)
    let q' : List Bool := q
    have hq' : (List.range (I.sup id + 1)).map x <+: q' := hq
    let y : ℕ → Bool := fun i => q'.getD i false
    refine ⟨y, hI ?_, q, ⟨q'.length, ?_⟩, hqD⟩
    · intro i hi
      have h1 : i ≤ I.sup id := Finset.le_sup (f := id) hi
      have h2 : i < ((List.range (I.sup id + 1)).map x).length := by simp; omega
      have h3 : y i = x i := by
        have h4 := hq'.getElem h2
        have h5 := h2.trans_le hq'.length_le
        simp only [y]
        rw [List.getD_eq_getElem _ _ h5, ← h4]
        simp
      rw [h3]
      exact (hu i hi).2
    · show q' = _
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [y, h1]

def xorH (z : ℕ → Bool) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun x n := x n ^^ z n
  invFun x n := x n ^^ z n
  left_inv x := by funext n; simp
  right_inv x := by funext n; simp
  continuous_toFun := continuous_pi fun n =>
    (continuous_of_discreteTopology (f := fun b : Bool => b ^^ z n)).comp
      (continuous_apply (A := fun _ : ℕ => Bool) n)
  continuous_invFun := continuous_pi fun n =>
    (continuous_of_discreteTopology (f := fun b : Bool => b ^^ z n)).comp
      (continuous_apply (A := fun _ : ℕ => Bool) n)

theorem cohen_pair (Dn : Set (Set Coh)) (hD : Dn.Countable) (z : ℕ → Bool) :
    ∃ x y : ℕ → Bool, IsGeneric Dn (initial x) ∧ IsGeneric Dn (initial y) ∧
      ∀ n, (x n ^^ y n) = z n := by
  have h1 : ∀ᶠ x in residual (ℕ → Bool), ∀ D ∈ Dn, (∀ p, ∃ q ≤ p, q ∈ D) →
      ∃ p ∈ initial x, p ∈ D := by
    refine (eventually_countable_ball hD).2 fun D _ => ?_
    by_cases h : ∀ p, ∃ q ≤ p, q ∈ D
    · filter_upwards [residual_meets h] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun x h' => absurd h' h
  have h2 : Filter.Tendsto (xorH z) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap (xorH z).continuous (xorH z).isOpenMap
  obtain ⟨x, hx1, hx2⟩ := (dense_of_mem_residual (h1.and (h2.eventually h1))).nonempty
  refine ⟨x, xorH z x, initial_generic hx1, initial_generic hx2, fun n => ?_⟩
  show (x n ^^ (x n ^^ z n)) = z n
  simp

section separation

variable {W : Type} {Th : Set (W → Prop)}

theorem sep (h0 : (fun _ => True) ∈ Th) (hneg : ∀ φ ∈ Th, (fun w => ¬ φ w) ∈ Th)
    (hand : ∀ φ ∈ Th, ∀ ψ ∈ Th, (fun w => φ w ∧ ψ w) ∈ Th) {F : Set (W → Prop)} (hF : F.Finite) :
    F ⊆ Th → ∀ A B : Set W, (¬ ∃ a ∈ A, ∃ b ∈ B, ∀ φ ∈ F, φ a ↔ φ b) →
      ∃ φ ∈ Th, (∀ a ∈ A, φ a) ∧ ∀ b ∈ B, ¬ φ b := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    intro _ A B h
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨_, hneg _ h0, fun a ha => absurd ha (Set.notMem_empty a), fun b _ h => h trivial⟩
    · refine ⟨_, h0, fun _ _ => trivial, fun b hb _ => h ⟨a, ha, b, hb, fun φ hφ => ?_⟩⟩
      exact absurd hφ (Set.notMem_empty φ)
  | insert _ _ ih =>
    rename_i ψ F _ _
    intro hsub A B h
    have hψ : ψ ∈ Th := hsub (Set.mem_insert _ _)
    have hF' : F ⊆ Th := (Set.subset_insert _ _).trans hsub
    obtain ⟨φ₁, h1, h1a, h1b⟩ := ih hF' {a ∈ A | ψ a} {b ∈ B | ψ b} (by
      rintro ⟨a, ha, b, hb, hab⟩
      refine h ⟨a, ha.1, b, hb.1, fun φ hφ => ?_⟩
      rcases hφ with rfl | hφ
      · exact ⟨fun _ => hb.2, fun _ => ha.2⟩
      · exact hab φ hφ)
    obtain ⟨φ₂, h2, h2a, h2b⟩ := ih hF' {a ∈ A | ¬ ψ a} {b ∈ B | ¬ ψ b} (by
      rintro ⟨a, ha, b, hb, hab⟩
      refine h ⟨a, ha.1, b, hb.1, fun φ hφ => ?_⟩
      rcases hφ with rfl | hφ
      · exact ⟨fun h => absurd h ha.2, fun h => absurd h hb.2⟩
      · exact hab φ hφ)
    refine ⟨_, hneg _ (hand _ (hneg _ (hand _ hψ _ h1)) _ (hneg _ (hand _ (hneg _ hψ) _ h2))),
      ?_, ?_⟩
    · rintro a ha ⟨h3, h4⟩
      by_cases hp : ψ a
      · exact h3 ⟨hp, h1a a ⟨ha, hp⟩⟩
      · exact h4 ⟨hp, h2a a ⟨ha, hp⟩⟩
    · intro b hb h3
      refine h3 ⟨fun h4 => h1b b ⟨hb, h4.1⟩ h4.2, fun h4 => h2b b ⟨hb, h4.1⟩ h4.2⟩

end separation

end P306590

theorem OMA.solution : type_of% @OMA.S_mo_306590.main := by
  refine ⟨fun P _ Dn Au Sn hD hS hA G H hG hH φ hφ => P306590.same hD hS hA G H hG hH φ hφ,
    ?_, ⟨P306590.homogeneous, ?_⟩, ?_⟩
  · intro W _ Th h M N
    obtain ⟨P, _, Dn, Au, Sn, w, G, H, hD, hS, hA, hT, hG, hH, h1, h2⟩ := h M N
    exact ⟨w G, h1, w H, h2, fun φ hφ => P306590.same hD hS hA G H hG hH _ (hT φ hφ)⟩
  · intro Dn Sn hD hS z
    obtain ⟨x, y, hx, hy, hz⟩ := P306590.cohen_pair Dn hD z
    exact ⟨x, y, hx, hy, hz, P306590.same hD hS P306590.homogeneous _ _ hx hy⟩
  · intro W _ Th h0 hneg hand M N
    constructor
    · rintro h ⟨φ, hφ, h1, h2⟩
      obtain ⟨M', hM, N', hN, h3⟩ := h {φ} (Set.finite_singleton φ) (Set.singleton_subset_iff.2 hφ)
      exact h2 N' hN ((h3 φ rfl).1 (h1 M' hM))
    · intro h F hF hsub
      by_contra hc
      obtain ⟨φ, hφ, h1, h2⟩ := P306590.sep h0 hneg hand hF hsub {a | a ≥ M} {b | b ≥ N} (by
        rintro ⟨a, ha, b, hb, hab⟩
        exact hc ⟨a, ha, b, hb, hab⟩)
      exact h ⟨φ, hφ, h1, h2⟩
