import OMAStatements.S_mo_287437

open OMA.S_mo_287437

open Metric Bornology

namespace OMA.P287437

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma linear_proper (L : E →L[ℝ] F) (h1 : FiniteDimensional ℝ (LinearMap.ker (L : E →ₗ[ℝ] F)))
    (h2 : IsClosed (Set.range L)) (r : ℝ) {A : Set F} (hA : IsCompact A) :
    IsCompact (closedBall 0 r ∩ L ⁻¹' A) := by
  set N := LinearMap.ker (L : E →ₗ[ℝ] F) with hN
  set g : Nᗮ →L[ℝ] F := L.comp Nᗮ.subtypeL with hg
  have hdec : ∀ x : E, ∃ (k : N) (y : Nᗮ), x = k + y ∧ ‖k‖ ≤ ‖x‖ ∧ L x = g y := by
    intro x
    refine ⟨N.orthogonalProjectionOnto x, Nᗮ.orthogonalProjectionOnto x, ?_, ?_, ?_⟩
    · exact (N.starProjection_add_starProjection_orthogonal x).symm
    · exact N.norm_orthogonalProjectionOnto_apply_le x
    · have h := N.starProjection_add_starProjection_orthogonal x
      have h0 : L (N.starProjection x) = 0 := (N.orthogonalProjectionOnto x).2
      conv_lhs => rw [← h, map_add, h0, zero_add]
      rfl
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h3 : (y : E) ∈ N := hy
    have h4 := (Submodule.mem_orthogonal' N (y : E)).1 y.2 y h3
    exact Subtype.ext (inner_self_eq_zero.1 h4)
  have hrange : Set.range g = Set.range L := by
    ext w
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨k, y, -, -, h⟩ := hdec x
      exact ⟨y, h.symm⟩
  have hemb : Topology.IsClosedEmbedding g := by
    obtain ⟨K, hK⟩ := g.antilipschitz_of_injective_of_isClosed_range hinj (by rw [hrange]; exact h2)
    exact hK.isClosedEmbedding g.uniformContinuous
  have hB := hemb.isCompact_preimage hA
  have hC : IsCompact (closedBall (0 : N) r) := isCompact_closedBall 0 r
  have hD := (hC.prod hB).image (f := fun p : N × Nᗮ => (p.1 : E) + p.2) (by fun_prop)
  refine hD.of_isClosed_subset (isClosed_closedBall.inter (hA.isClosed.preimage L.continuous)) ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨k, y, h, hk, hy⟩ := hdec x
  refine ⟨(k, y), ⟨?_, ?_⟩, h.symm⟩
  · rw [mem_closedBall_zero_iff] at hx ⊢
    exact hk.trans hx
  · show g y ∈ A
    rw [← hy]; exact hx'

lemma proper (L : E →L[ℝ] F) (c : E → F)
    (h1 : FiniteDimensional ℝ (LinearMap.ker (L : E →ₗ[ℝ] F)))
    (h2 : IsClosed (Set.range L)) (hc : Continuous c)
    (hcc : ∀ r, IsCompact (closure (c '' closedBall 0 r))) (r : ℝ) (K : Set F) (hK : IsCompact K) :
    IsCompact (closedBall 0 r ∩ {x | L x + c x ∈ K}) := by
  have hA := (hK.prod (hcc r)).image (f := fun p : F × F => p.1 - p.2) (by fun_prop)
  refine (linear_proper L h1 h2 r hA).of_isClosed_subset
    (isClosed_closedBall.inter (hK.isClosed.preimage (L.continuous.add hc))) ?_
  rintro x ⟨hx, hx'⟩
  exact ⟨hx, (L x + c x, c x), ⟨hx', subset_closure ⟨x, hx, rfl⟩⟩, add_sub_cancel_right _ _⟩

lemma gap (L : E →L[ℝ] F) (c : E → F)
    (h1 : FiniteDimensional ℝ (LinearMap.ker (L : E →ₗ[ℝ] F)))
    (h2 : IsClosed (Set.range L)) (hc : Continuous c)
    (hcc : ∀ r, IsCompact (closure (c '' closedBall 0 r))) {S : Set E} (hS : IsClosed S)
    (hSb : IsBounded S) (h0 : ∀ x ∈ S, L x + c x ≠ 0) :
    ∃ δ > 0, ∀ x ∈ S, δ ≤ ‖L x + c x‖ := by
  obtain ⟨r, hr⟩ := hSb.subset_closedBall 0
  by_contra hcon
  push Not at hcon
  choose x hxS hx using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Filter.Tendsto (fun n => L (x n) + c (x n)) Filter.atTop (nhds 0) :=
    squeeze_zero_norm (fun n => (hx n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hK := hlim.isCompact_insert_range
  have hcomp := (proper L c h1 h2 hc hcc r _ hK).inter_right hS
  obtain ⟨y, hy, φ, hφ, hyl⟩ := hcomp.tendsto_subseq (x := x)
    (fun n => ⟨⟨hr (hxS n), Set.mem_insert_of_mem _ ⟨n, rfl⟩⟩, hxS n⟩)
  have h3 : Filter.Tendsto (fun n => L (x (φ n)) + c (x (φ n))) Filter.atTop
      (nhds (L y + c y)) := ((L.continuous.add hc).tendsto y).comp hyl
  exact h0 y hy.2 (tendsto_nhds_unique h3 (hlim.comp hφ.tendsto_atTop))

omit [InnerProductSpace ℝ E] [CompleteSpace E] [CompleteSpace F] in
lemma approx {c : E → F} (hcc : ∀ r, IsCompact (closure (c '' closedBall 0 r))) (r : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ W₀ : Submodule ℝ F, FiniteDimensional ℝ W₀ ∧
      ∀ (W : Submodule ℝ F) [FiniteDimensional ℝ W], W₀ ≤ W → ∀ x ∈ closedBall (0 : E) r,
        ‖c x - W.starProjection (c x)‖ < δ := by
  obtain ⟨t, -, ht, hcov⟩ := (hcc r).finite_cover_balls hδ
  refine ⟨Submodule.span ℝ t, FiniteDimensional.span_of_finite ℝ ht, fun W _ hW x hx => ?_⟩
  have h1 := hcov (subset_closure ⟨x, hx, rfl⟩)
  simp only [Set.mem_iUnion, mem_ball, exists_prop] at h1
  obtain ⟨y, hy, hxy⟩ := h1
  have hyW : y ∈ W := hW (Submodule.subset_span hy)
  rw [W.starProjection_minimal]
  refine lt_of_le_of_lt (ciInf_le ⟨0, ?_⟩ (⟨y, hyW⟩ : W)) (by rwa [dist_eq_norm] at hxy)
  rintro _ ⟨w, rfl⟩
  exact norm_nonneg _

end OMA.P287437

open OMA.P287437

theorem OMA.solution : type_of% @OMA.S_mo_287437.main := by
  intro E F _ _ _ _ _ _ L c h1 h2 hc hcc
  have hp := proper L c h1 h2 hc hcc
  have hcb : IsCompact {x | L x + c x = 0} ↔ IsBounded {x | L x + c x = 0} := by
    refine ⟨fun h => h.isBounded, fun h => ?_⟩
    obtain ⟨r, hr⟩ := h.subset_closedBall 0
    have := hp r {0} isCompact_singleton
    rwa [Set.inter_eq_self_of_subset_right (by simpa using hr)] at this
  refine ⟨hp, hcb, ?_, ?_⟩
  · intro S hS hSb h0
    obtain ⟨δ, hδ, hgap⟩ := gap L c h1 h2 hc hcc hS hSb h0
    obtain ⟨r, hr⟩ := hSb.subset_closedBall 0
    obtain ⟨W₀, hW₀, happ⟩ := approx hcc r hδ
    refine ⟨W₀, hW₀, fun W W' _ _ hW hW' t ht x hx hzero => ?_⟩
    have e1 := happ W hW x (hr hx)
    have e2 := happ W' hW' x (hr hx)
    have e3 := hgap x hx
    have e : L x + c x = (1 - t) • (c x - W.starProjection (c x)) +
        t • (c x - W'.starProjection (c x)) := by
      have : L x = -((1 - t) • W.starProjection (c x) + t • W'.starProjection (c x)) :=
        eq_neg_of_add_eq_zero_left hzero
      rw [this]
      module
    rw [e] at e3
    have n1 : 0 ≤ 1 - t := by linarith [ht.2]
    have e4 := norm_add_le ((1 - t) • (c x - W.starProjection (c x)))
      (t • (c x - W'.starProjection (c x)))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg n1, Real.norm_of_nonneg ht.1] at e4
    have e5 := e3.trans e4
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at e5
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left e1.le n1, mul_lt_mul_of_pos_left e2 h]
  · intro hnc
    have hub : ∀ r : ℝ, ∃ x, L x + c x = 0 ∧ r < ‖x‖ := by
      intro r
      by_contra hcon
      push Not at hcon
      exact hnc (hcb.2 ((isBounded_closedBall (x := (0 : E)) (r := r)).subset fun x hx => by
        rw [mem_closedBall_zero_iff]; exact hcon x hx))
    refine ⟨hub, fun ht => ?_⟩
    have h3 : ∀ᶠ x in cobounded E, 0 < ‖L x + c x‖ :=
      (tendsto_norm_cobounded_atTop.comp ht).eventually_gt_atTop 0
    rw [← comap_norm_atTop, Filter.eventually_comap] at h3
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 h3
    obtain ⟨x, hx0, hx⟩ := hub a
    have := ha ‖x‖ hx.le x rfl
    rw [hx0, norm_zero] at this
    exact lt_irrefl _ this
