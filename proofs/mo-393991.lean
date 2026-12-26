import OMAStatements.S_mo_393991

open OMA.S_mo_393991

namespace W_mo_393991

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable (Om : W →ₗ[K] V →ₗ[K] V →ₗ[K] K)

lemma mem_perp (v u : V) : u ∈ perp Om v ↔ ∀ w, Om w v u = 0 := by
  simp [perp]

lemma dim (hV : Module.finrank K V = 6) (hW : Module.finrank K W = 5) (v : V) :
    Module.finrank K (perp Om v) = Module.finrank K (forms Om v) + 1 := by
  have h1 : perp Om v = (LinearMap.range (Om.flip v)).dualCoannihilator := by
    ext u
    rw [mem_perp, Submodule.mem_dualCoannihilator]
    constructor
    · rintro h φ ⟨w, rfl⟩; simpa using h w
    · intro h w; simpa using h _ ⟨w, rfl⟩
  have h2 : Module.finrank K (LinearMap.range (Om.flip v)) +
      Module.finrank K (LinearMap.range (Om.flip v)).dualCoannihilator = Module.finrank K V :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq _
  have h3 := LinearMap.finrank_range_add_finrank_ker (Om.flip v)
  rw [h1]
  unfold forms
  omega

variable (halt : ∀ w x, Om w x x = 0)
include halt

lemma skew (w : W) (a b : V) : Om w a b = - Om w b a := by
  have h := halt w (a + b)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

lemma v_mem (v : V) : v ∈ perp Om v := (mem_perp Om v v).2 fun w => halt w v

lemma iso_le (v : V) (U : Submodule K V) (hv : v ∈ U) (hU : Isotropic Om U) :
    U ≤ perp Om v := fun u hu => (mem_perp Om v u).2 fun w => hU w v hv u hu

lemma iso_two (v : V) (hv : v ≠ 0) (U : Submodule K V) (hvU : v ∈ U) (h2 : Module.finrank K U = 2)
    (hle : U ≤ perp Om v) : Isotropic Om U := by
  have hlt : Submodule.span K {v} < U := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).2 hvU) fun h => ?_
    rw [← h, finrank_span_singleton hv] at h2
    omega
  obtain ⟨u, huU, hu⟩ := SetLike.exists_of_lt hlt
  have hsp : Submodule.span K {v, u} = U := by
    have hle' : Submodule.span K {v, u} ≤ U := by
      rw [Submodule.span_le]; rintro z (rfl | rfl)
      exacts [hvU, huU]
    have hlt' : Submodule.span K {v} < Submodule.span K {v, u} := by
      refine lt_of_le_of_ne (Submodule.span_mono (by simp)) fun h => hu ?_
      rw [h]; exact Submodule.subset_span (by simp)
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    rw [finrank_span_singleton hv] at this
    exact Submodule.eq_of_le_of_finrank_le hle' (by omega)
  intro w a ha b hb
  rw [← hsp, Submodule.mem_span_pair] at ha hb
  obtain ⟨p, q, rfl⟩ := ha
  obtain ⟨r, s, rfl⟩ := hb
  have h1 : Om w v u = 0 := (mem_perp Om v u).1 (hle huU) w
  have h3 : Om w u v = 0 := by rw [skew Om halt, h1, neg_zero]
  simp [halt, h1, h3]

end W_mo_393991

open W_mo_393991 in
theorem OMA.solution : type_of% @OMA.S_mo_393991.main := by
  intro K V W _ _ _ _ _ _ _ hV hW Om halt v hv
  have hd := dim Om hV hW v
  refine ⟨hd, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨U, h2, hvU, hU⟩
    have hle := Submodule.finrank_mono (iso_le Om halt v U hvU hU)
    have : forms Om v ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hd
      omega
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 this
    exact ⟨w, hw0, by simpa [forms] using hw⟩
  · rintro ⟨w, hw0, hw⟩
    have : forms Om v ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨w, by simpa [forms] using hw, hw0⟩
    have h1 : 1 ≤ Module.finrank K (forms Om v) := Submodule.one_le_finrank_iff.2 this
    have hlt : Submodule.span K {v} < perp Om v := by
      refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).2 (v_mem Om halt v)) fun h => ?_
      rw [← h, finrank_span_singleton hv] at hd
      omega
    obtain ⟨u, huP, hu⟩ := SetLike.exists_of_lt hlt
    have hli : LinearIndependent K ![v, u] := by
      rw [LinearIndependent.pair_iff' hv]
      intro a h
      exact hu (Submodule.mem_span_singleton.2 ⟨a, h⟩)
    have hfr : Module.finrank K (Submodule.span K (Set.range ![v, u])) = 2 := by
      simpa using finrank_span_eq_card hli
    have hvU : v ∈ Submodule.span K (Set.range ![v, u]) := Submodule.subset_span ⟨0, rfl⟩
    refine ⟨_, hfr, hvU, iso_two Om halt v hv _ hvU hfr ?_⟩
    rw [Submodule.span_le]
    rintro z ⟨i, rfl⟩
    fin_cases i
    exacts [v_mem Om halt v, huP]
  · intro h1
    have h2 : Module.finrank K (perp Om v) = 2 := by omega
    refine ⟨h2, iso_two Om halt v hv _ (v_mem Om halt v) h2 le_rfl, fun U hU hvU hiso => ?_⟩
    exact Submodule.eq_of_le_of_finrank_le (iso_le Om halt v U hvU hiso) (by omega)
