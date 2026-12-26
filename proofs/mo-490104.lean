import OMAStatements.S_mo_490104

namespace OMA.P_mo_490104

open OMA.S_mo_490104 Topology ContinuousMap

/-- Two points of a totally disconnected space which are joined by a path are equal. -/
lemma joined_eq {X : Type} [TopologicalSpace X] [TotallyDisconnectedSpace X] {x y : X} (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  have h1 : (Set.range γ).Subsingleton := (isPreconnected_range γ.continuous).subsingleton
  exact h1 ⟨0, γ.source⟩ ⟨1, γ.target⟩

/-- The path components of a CW complex are open. -/
lemma cw_open {K : Type} [TopologicalSpace K] [T2Space K] [CWComplex (Set.univ : Set K)] (a : K) : IsOpen {y | Joined a y} := by
  rw [← isClosed_compl_iff]
  refine (CWComplex.closed (Set.univ : Set K) _ (Set.subset_univ _)).2 fun n j => ?_
  have hc : IsPathConnected (CWComplex.closedCell (C := (Set.univ : Set K)) n j) := by
    have h1 : IsPathConnected (Metric.closedBall (0 : Fin n → ℝ) 1) :=
      (convex_closedBall _ _).isPathConnected ⟨0, by simp⟩
    exact h1.image' (Topology.CWComplex.continuousOn (C := (Set.univ : Set K)) n j)
  by_cases h : ∃ y ∈ CWComplex.closedCell (C := (Set.univ : Set K)) n j, Joined a y
  · obtain ⟨y, hy, hay⟩ := h
    have : {y | Joined a y}ᶜ ∩ CWComplex.closedCell (C := (Set.univ : Set K)) n j = ∅ := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hw hw'
      exact hw (hay.trans (hc.joinedIn y hy w hw').joined)
    rw [this]; exact isClosed_empty
  · have : {y | Joined a y}ᶜ ∩ CWComplex.closedCell (C := (Set.univ : Set K)) n j = CWComplex.closedCell (C := (Set.univ : Set K)) n j := by
      apply Set.inter_eq_self_of_subset_right
      intro w hw hw'
      exact h ⟨w, hw, hw'⟩
    rw [this]; exact CWComplex.isClosed_closedCell

lemma homotopic_joined {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} (h : f.Homotopic g) (x : X) :
    Joined (f x) (g x) := by
  obtain ⟨H⟩ := h
  exact ⟨⟨⟨fun t => H (t, x), by fun_prop⟩, by simp, by simp⟩⟩

/-- A totally disconnected space with the homotopy type of a space with open path components is discrete. -/
lemma discrete_of_equiv {X K : Type} [TopologicalSpace X] [TotallyDisconnectedSpace X] [TopologicalSpace K]
    (hK : ∀ a : K, IsOpen {y | Joined a y}) (e : X ≃ₕ K) : DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have h1 : ∀ y, e.invFun (e.toFun y) = y := fun y => joined_eq (homotopic_joined e.left_inv y)
  have : {x} = e.toFun ⁻¹' {y | Joined (e.toFun x) y} := by
    ext y; constructor
    · rintro rfl; exact Joined.refl _
    · intro h
      have h2 := joined_eq (h.map e.invFun.continuous)
      rw [h1, h1] at h2
      exact h2.symm
  rw [this]
  exact (hK _).preimage e.toFun.continuous

lemma not_cw {X : Type} [TopologicalSpace X] [TotallyDisconnectedSpace X] (h : ¬ DiscreteTopology X) : ¬ HasCWType X := by
  rintro ⟨K, _, _, _, ⟨e⟩⟩
  exact h (discrete_of_equiv cw_open e)

lemma discrete_open {D : Type} [TopologicalSpace D] [DiscreteTopology D] (a : D) : IsOpen {y | Joined a y} := isOpen_discrete _

/-- The higher homotopy groups of a totally disconnected space are trivial. -/
lemma pi_subsingleton {X : Type} [TopologicalSpace X] [TotallyDisconnectedSpace X] (n : ℕ) (x : X) :
    Subsingleton (π_ (n + 1) X x) := by
  have key : ∀ g : GenLoop (Fin (n + 1)) X x, g = GenLoop.const := by
    intro g
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    have h1 : (Set.range g.1).Subsingleton := (isPreconnected_range g.1.continuous).subsingleton
    have h2 : g.1 (fun _ => 0) = x := g.2 _ ⟨0, Or.inl rfl⟩
    exact (h1 ⟨t, rfl⟩ ⟨_, rfl⟩).trans h2
  constructor
  intro a b
  induction a using Quotient.inductionOn with | _ a
  induction b using Quotient.inductionOn with | _ b
  rw [key a, key b]

lemma pi0_bij {D X : Type} [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace X] [TotallyDisconnectedSpace X] (f : C(D, X))
    (hf : Function.Bijective f) : Function.Bijective (pi0Map f) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ a
    induction b using Quotient.inductionOn with | _ b
    intro h
    have h1 : Joined (f a) (f b) := Quotient.exact h
    rw [hf.1 (joined_eq h1)]
  · intro b
    induction b using Quotient.inductionOn with | _ b
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨Quotient.mk _ a, rfl⟩

lemma pi_bij {D X : Type} [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace X] [TotallyDisconnectedSpace X] (f : C(D, X))
    (hf : Function.Bijective f) (n : ℕ) (d : D) : Function.Bijective (piMap f n d) := by
  rcases n with _ | n
  · constructor
    · intro a b
      induction a using Quotient.inductionOn with | _ a
      induction b using Quotient.inductionOn with | _ b
      intro h
      obtain ⟨H⟩ := (Quotient.exact h : GenLoop.Homotopic _ _)
      have h1 : ∀ t, f (a.1 t) = f (b.1 t) := fun t => joined_eq (homotopic_joined ⟨H.toHomotopy⟩ t)
      have : a = b := Subtype.ext (ContinuousMap.ext fun t => hf.1 (h1 t))
      rw [this]
    · intro b
      induction b using Quotient.inductionOn with | _ b
      obtain ⟨a, ha⟩ := hf.2 (b.1 default)
      refine ⟨Quotient.mk _ ⟨ContinuousMap.const _ a, fun _ ⟨i, _⟩ => i.elim0⟩, ?_⟩
      refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_))
      show f a = b.1 t
      rw [ha, Subsingleton.elim t default]
  · have h1 := pi_subsingleton n d
    have h2 := pi_subsingleton n (f d)
    exact ⟨fun a b _ => h1.elim a b, fun b => ⟨Quotient.mk _ GenLoop.const, h2.elim _ _⟩⟩

lemma five_all {E E' B B' : Type} (p : E → B) (p' : E' → B') (h : E → E') (b : B → B') (hp : p.Surjective)
    (hc : ∀ x, p' (h x) = b (p x)) (hb : b.Bijective) (hf : ∀ e : E, Set.BijOn h {x | p x = p e} {y | p' y = p' (h e)}) :
    h.Bijective := by
  constructor
  · intro x y hxy
    have : p x = p y := hb.1 (by rw [← hc, ← hc, hxy])
    exact (hf y).injOn this rfl hxy
  · intro y
    obtain ⟨b0, hb0⟩ := hb.2 (p' y)
    obtain ⟨e, rfl⟩ := hp b0
    obtain ⟨x, _, hx⟩ := (hf e).surjOn (show p' y = p' (h e) by rw [hc, hb0])
    exact ⟨x, hx⟩

lemma five_group {E E' B B' : Type} [Group E] [Group E'] [Group B] [Group B'] (p : E →* B) (p' : E' →* B') (h : E →* E') (b : B →* B')
    (hp : Function.Surjective p) (hc : ∀ x, p' (h x) = b (p x)) (hb : Function.Bijective b)
    (hf : Set.BijOn h {x | p x = 1} {y | p' y = 1}) : Function.Bijective h := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : p x = 1 := hb.1 (by rw [← hc, hx, map_one, map_one])
    exact hf.injOn h1 (map_one p) (by rw [hx, map_one])
  · intro y
    obtain ⟨b0, hb0⟩ := hb.2 (p' y)
    obtain ⟨e, rfl⟩ := hp b0
    obtain ⟨x, _, hx⟩ := hf.surjOn (show p' (y * (h e)⁻¹) = 1 by rw [map_mul, map_inv, hc, hb0, mul_inv_cancel])
    exact ⟨x * e, by rw [map_mul, hx, inv_mul_cancel_right]⟩

lemma cantor_not_discrete : ¬ DiscreteTopology (ℕ → Bool) := by
  intro h
  have : Finite (ℕ → Bool) := finite_of_compact_of_discrete
  exact not_finite (ℕ → Bool)

end OMA.P_mo_490104

open OMA.P_mo_490104 in
theorem OMA.solution : type_of% @OMA.S_mo_490104.main := by
  refine ⟨fun D X _ _ _ _ f hf hX => ⟨pi0_bij f hf, pi_bij f hf, ?_, not_cw hX⟩,
    ⟨inferInstance, inferInstance, inferInstance, cantor_not_discrete⟩, ?_,
    fun E E' B B' p p' h b => five_all p p' h b, fun E E' B B' _ _ _ _ p p' h b => five_group p p' h b⟩
  · rintro ⟨e, _⟩
    exact hX (discrete_of_equiv discrete_open e.symm)
  · -- over the second point the fibres are {1, 2} and {1, 2}, and h sends both points to 1
    refine ⟨Fin 3, Fin 3, Fin 2, inferInstance, inferInstance, inferInstance, ![0, 1, 1], ![0, 1, 1], ![0, 1, 1], 0,
      by decide, by decide, by decide, ⟨?_, ?_, ?_⟩, by decide, by decide⟩
    · intro x hx; revert hx; revert x; simp only [Set.mem_ofPred_eq]; decide
    · intro x hx y hy; revert hx hy; revert x y; simp only [Set.mem_ofPred_eq]; decide
    · intro y hy; revert hy; revert y; simp only [Set.mem_ofPred_eq, Set.mem_image]; decide
