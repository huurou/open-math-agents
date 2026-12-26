import OMAStatements.S_mo_402931

open OMA.S_mo_402931

namespace OMA.Aux402931

open Filter Topology
open scoped PowerSeries.WithPiTopology

lemma complete_of_uniform (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [CompleteSpace A] [T2Space A] : IsCompleteRing A := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  infer_instance

/-- An adic ring with finitely generated ideal of definition is a Huber pair with itself. -/
lemma pair_top (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] (I : Ideal A)
    (hfg : I.FG) (hI : IsAdic I) : IsHuberPair A ⊤ := by
  have hI' := isAdic_iff.1 hI
  let e : A →+* (⊤ : Subring A) := (Subring.topEquiv (R := A)).symm.toRingHom
  have he : Function.Surjective e := (Subring.topEquiv (R := A)).symm.surjective
  have hv : ∀ y : A, ((e y : (⊤ : Subring A)) : A) = y := fun _ => rfl
  refine ⟨⟨inferInstance, ⊤, isOpen_univ, I.map e, hfg.map _, ?_⟩, isOpen_univ,
    fun _ _ => Subring.mem_top _, ?_⟩
  · have key : ∀ n : ℕ, (((I.map e) ^ n : Ideal (⊤ : Subring A)) : Set (⊤ : Subring A)) =
        Subtype.val ⁻¹' ((I ^ n : Ideal A) : Set A) := by
      intro n
      ext x
      rw [← Ideal.map_pow, SetLike.mem_coe, Set.mem_preimage, SetLike.mem_coe,
        Ideal.mem_map_iff_of_surjective _ he]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hv]
        exact hy
      · intro hx
        exact ⟨x.1, hx, Subtype.ext (hv _)⟩
    refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
    · rw [key]
      exact (hI'.1 n).preimage continuous_subtype_val
    · rw [nhds_subtype_eq_comap] at hs
      obtain ⟨t, ht, hts⟩ := hs
      obtain ⟨n, hn⟩ := hI'.2 t ht
      exact ⟨n, by rw [key]; exact (Set.preimage_mono hn).trans hts⟩
  · intro a _ U hU
    obtain ⟨n, hn⟩ := hI'.2 U hU
    refine ⟨_, (hI'.1 n).mem_nhds (zero_mem _), ?_⟩
    intro v hv s _
    exact hn (Ideal.mul_mem_right _ _ hv)

section field

variable (F : Type) [NormedField F] [IsUltrametricDist F]

/-- the unit ball of a nonarchimedean field -/
def ball : Subring F where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  neg_mem' := fun {a} ha => by simpa using ha

variable {F}

lemma mem_ball {x : F} : x ∈ ball F ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma ball_isOpen : IsOpen (ball F : Set F) := by
  have : (ball F : Set F) = Metric.closedBall 0 1 := by
    ext x; simp [mem_ball]
  rw [this]
  exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

lemma ball_isClosed : IsClosed (ball F : Set F) := by
  have : (ball F : Set F) = Metric.closedBall 0 1 := by
    ext x; simp [mem_ball]
  rw [this]
  exact Metric.isClosed_closedBall

lemma mem_pow (w : ball F) (h0 : (w : F) ≠ 0) (n : ℕ) (x : ball F) :
    x ∈ (Ideal.span {w}) ^ n ↔ ‖(x : F)‖ ≤ ‖(w : F)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) c.2
  · intro h
    have h1 : (w : F) ^ n ≠ 0 := pow_ne_zero _ h0
    refine ⟨⟨x / w ^ n, ?_⟩, ?_⟩
    · rw [mem_ball, norm_div, norm_pow]
      exact div_le_one_of_le₀ h (by positivity)
    · ext
      push_cast
      field_simp

lemma ball_adic (w : ball F) (h0 : (w : F) ≠ 0) (h1 : ‖(w : F)‖ < 1) :
    IsAdic (Ideal.span {w} : Ideal (ball F)) := by
  have hc : Continuous fun x : ball F => ‖(x : F)‖ := continuous_norm.comp continuous_subtype_val
  have hw : 0 < ‖(w : F)‖ := norm_pos_iff.2 h0
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · refine AddSubgroup.isOpen_of_mem_nhds
      ((Ideal.span {w} : Ideal (ball F)) ^ n).toAddSubgroup (g := 0) ?_
    have : {x : ball F | ‖(x : F)‖ < ‖(w : F)‖ ^ n} ∈ 𝓝 (0 : ball F) :=
      (isOpen_lt hc continuous_const).mem_nhds (by simpa using pow_pos hw n)
    exact mem_of_superset this fun x hx => (mem_pow w h0 n x).2 (le_of_lt hx)
  · rw [nhds_subtype_eq_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
    refine ⟨n, fun x hx => hts (hb ?_)⟩
    have := (mem_pow w h0 n x).1 hx
    simpa using this.trans_lt hn

lemma pair_ball (w : F) (h0 : w ≠ 0) (h1 : ‖w‖ < 1) : IsHuberPair F (ball F) := by
  refine ⟨⟨inferInstance, ball F, ball_isOpen, Ideal.span {⟨w, h1.le⟩},
    ⟨{⟨w, h1.le⟩}, by simp⟩, ball_adic _ h0 h1⟩, ball_isOpen, ?_, ?_⟩
  · rintro a ⟨q, hq, hqa⟩
    rw [mem_ball]
    by_contra hlt
    push Not at hlt
    have hd : q.natDegree ≠ 0 := by
      intro hd
      rw [hq.natDegree_eq_zero.1 hd] at hqa
      simp at hqa
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one,
      one_mul] at hqa
    have h2 : a ^ q.natDegree = -∑ k ∈ Finset.range q.natDegree,
        (algebraMap (ball F) F) (q.coeff k) * a ^ k := by
      linear_combination hqa
    have h3 : ‖a ^ q.natDegree‖ ≤ ‖a‖ ^ (q.natDegree - 1) := by
      rw [h2, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
      intro k hk
      rw [Finset.mem_range] at hk
      rw [norm_mul, norm_pow]
      calc _ ≤ 1 * ‖a‖ ^ k := by
            gcongr
            exact (q.coeff k).2
        _ ≤ _ := by
            rw [one_mul]
            exact pow_le_pow_right₀ hlt.le (by omega)
    rw [norm_pow] at h3
    exact absurd h3 (not_le.2 (pow_lt_pow_right₀ hlt (by omega)))
  · intro a ha U hU
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    refine hb ?_
    rw [mem_ball_zero_iff] at hv ⊢
    simp only [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans_lt hv

end field

variable (p : ℕ) [hp : Fact p.Prime]

lemma zp_adic : IsAdic (Ideal.span {(p : ℤ_[p])}) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  have key : ∀ (n : ℕ) (x : ℤ_[p]), x ∈ (Ideal.span {(p : ℤ_[p])}) ^ n ↔
      ‖x‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
    intro n x
    rw [Ideal.span_singleton_pow, PadicInt.norm_le_pow_iff_mem_span_pow]
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · refine AddSubgroup.isOpen_of_mem_nhds
      ((Ideal.span {(p : ℤ_[p])}) ^ n).toAddSubgroup (g := 0) ?_
    refine mem_of_superset (Metric.ball_mem_nhds (0 : ℤ_[p])
      (zpow_pos (by linarith : (0 : ℝ) < p) (-n : ℤ))) fun x hx => (key n x).2 ?_
    rw [mem_ball_zero_iff] at hx
    exact hx.le
  · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hs
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨n, fun x hx => hb ?_⟩
    rw [mem_ball_zero_iff]
    exact ((key n x).1 hx).trans_lt hn

lemma zp_linear : IsLinearTopology ℤ_[p] ℤ_[p] :=
  IsLinearTopology.mk_of_hasBasis ℤ_[p] (zp_adic p).hasBasis_nhds_zero

lemma ps_linear : IsLinearTopology (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]) := by
  have := zp_linear p
  exact inferInstanceAs (IsLinearTopology (MvPowerSeries Unit ℤ_[p]) (MvPowerSeries Unit ℤ_[p]))

lemma p_nilp : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝 0) := by
  refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
  rw [PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt)

lemma X_nilp : Tendsto (fun n : ℕ => (PowerSeries.X : PowerSeries ℤ_[p]) ^ n) atTop (𝓝 0) :=
  PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (by simp)

lemma ps_adic : IsAdic (Ideal.span {PowerSeries.C (p : ℤ_[p])} ⊔ Ideal.span {PowerSeries.X}) := by
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · set I : Ideal (PowerSeries ℤ_[p]) :=
      Ideal.span {PowerSeries.C (p : ℤ_[p])} ⊔ Ideal.span {PowerSeries.X}
    refine AddSubgroup.isOpen_of_mem_nhds (I ^ n).toAddSubgroup (g := 0) ?_
    have hW : (⋂ k ∈ Finset.range n, (PowerSeries.coeff (R := ℤ_[p]) k) ⁻¹'
        (((Ideal.span {(p : ℤ_[p])}) ^ n : Ideal ℤ_[p]) : Set ℤ_[p])) ∈
        𝓝 (0 : PowerSeries ℤ_[p]) := by
      refine (Filter.biInter_finset_mem _).2 fun k _ => ?_
      refine (PowerSeries.WithPiTopology.continuous_coeff ℤ_[p] k).continuousAt.preimage_mem_nhds ?_
      rw [map_zero]
      exact ((isAdic_iff.1 (zp_adic p)).1 n).mem_nhds (zero_mem _)
    refine mem_of_superset hW fun f hf => ?_
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, Finset.mem_range] at hf
    change f ∈ I ^ n
    have hX : (PowerSeries.X : PowerSeries ℤ_[p]) ^ n ∈ I ^ n :=
      Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) n
    have hC : (PowerSeries.C (p : ℤ_[p])) ^ n ∈ I ^ n :=
      Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) n
    have h1 : f - (PowerSeries.trunc n f : PowerSeries ℤ_[p]) ∈ I ^ n := by
      refine Ideal.mem_of_dvd _ ?_ hX
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hm, sub_self]
    have h2 : (PowerSeries.trunc n f : PowerSeries ℤ_[p]) ∈ I ^ n := by
      refine Ideal.mem_of_dvd _ ?_ hC
      have : ∀ m, ∃ c, PowerSeries.coeff m (PowerSeries.trunc n f : PowerSeries ℤ_[p]) =
          (p : ℤ_[p]) ^ n * c := by
        intro m
        rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
        split_ifs with hm
        · have := hf m hm
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
          exact this
        · exact ⟨0, by simp⟩
      choose c hc using this
      refine ⟨PowerSeries.mk c, ?_⟩
      ext m
      rw [hc, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    simpa using Ideal.add_mem _ h1 h2
  · have := ps_linear p
    obtain ⟨J, hJ, hJs⟩ := (IsLinearTopology.hasBasis_ideal
      (R := PowerSeries ℤ_[p])).mem_iff.1 hs
    have hCn : Tendsto (fun n : ℕ => (PowerSeries.C (p : ℤ_[p])) ^ n) atTop
        (𝓝 (0 : PowerSeries ℤ_[p])) := by
      have := ((PowerSeries.WithPiTopology.continuous_C (R := ℤ_[p])).tendsto 0).comp (p_nilp p)
      simpa [Function.comp_def] using this
    obtain ⟨a, ha⟩ := (hCn.eventually_mem hJ).exists
    obtain ⟨b, hb⟩ := ((X_nilp p).eventually_mem hJ).exists
    refine ⟨a + b, subset_trans ?_ hJs⟩
    refine (Ideal.sup_pow_add_le_pow_sup_pow).trans (sup_le ?_ ?_)
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact ha
    · rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hb

lemma qp_ball : PadicInt.subring p = ball ℚ_[p] := rfl

lemma norm_p_lt : ‖(p : ℚ_[p])‖ < 1 := by
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt)

lemma p_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.1.ne_zero

lemma cp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

/-- the evaluation map to the p-adic complex numbers at a point of the open unit disc -/
lemma exists_eval (x : ℂ_[p]) (hx : ‖x‖ < 1) :
    ∃ g : PowerSeries ℤ_[p] →+* ℂ_[p], IsPairHom ⊤ (ball ℂ_[p]) g ∧ g PowerSeries.X = x ∧
      (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p]) = g.comp PowerSeries.C := by
  have hpn : ‖(p : ℂ_[p])‖ < 1 := by
    rw [cp_norm]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt)
  have hp0 : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast hp.1.ne_zero
  have : IsLinearTopology (ball ℂ_[p]) (ball ℂ_[p]) :=
    IsLinearTopology.mk_of_hasBasis _
      (ball_adic (⟨p, hpn.le⟩ : ball ℂ_[p]) hp0 hpn).hasBasis_nhds_zero
  have : CompleteSpace (ball ℂ_[p]) := (ball_isClosed (F := ℂ_[p])).completeSpace_coe
  have : IsUniformAddGroup (ball ℂ_[p]) :=
    inferInstanceAs (IsUniformAddGroup (ball ℂ_[p]).toAddSubgroup)
  let φ : ℤ_[p] →+* ball ℂ_[p] :=
    ((algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict (ball ℂ_[p]) (by
      intro z
      rw [mem_ball, RingHom.comp_apply, norm_algebraMap']
      exact z.2)
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact (algebraMap_isometry ℚ_[p] ℂ_[p]).continuous.comp continuous_subtype_val
  let a : ball ℂ_[p] := ⟨x, hx.le⟩
  have ha : PowerSeries.HasEval a := by
    rw [PowerSeries.hasEval_def]
    change Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0)
    rw [tendsto_subtype_rng]
    simpa [a] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  refine ⟨(ball ℂ_[p]).subtype.comp (PowerSeries.eval₂Hom hφ ha), ⟨?_, ?_⟩, ?_, ?_⟩
  · refine continuous_subtype_val.comp ?_
    rw [PowerSeries.coe_eval₂Hom]
    exact PowerSeries.continuous_eval₂ hφ ha
  · intro f _
    exact (PowerSeries.eval₂Hom hφ ha f).2
  · rw [RingHom.comp_apply, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
    rfl
  · ext z
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coe_eval₂Hom,
      PowerSeries.eval₂_C]
    rfl

lemma no_pushout (P : Type) [CommRing P] [TopologicalSpace P] (hP : IsHuberRing P)
    (i : ℚ_[p] →+* P) (j : PowerSeries ℤ_[p] →+* P) (hi : Continuous i) (hj : Continuous j)
    (H : ∀ x : ℂ_[p], ‖x‖ < 1 → ∃ h : P →+* ℂ_[p], Continuous h ∧
      h.comp i = algebraMap ℚ_[p] ℂ_[p] ∧ h (j PowerSeries.X) = x) : False := by
  obtain ⟨hT, P₀, hP₀, J, -, hJ⟩ := hP
  have hJ' := isAdic_iff.1 hJ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
  -- some power of the image of T is divisible by p in the ring of definition
  have h1 : Tendsto (fun n : ℕ => i (p : ℚ_[p])⁻¹ * (j PowerSeries.X) ^ n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (j PowerSeries.X) ^ n) atTop (𝓝 0) := by
      have := (hj.tendsto 0).comp (X_nilp p)
      simpa [Function.comp_def] using this
    simpa using h2.const_mul (i (p : ℚ_[p])⁻¹)
  obtain ⟨N, hN⟩ := (h1.eventually_mem (hP₀.mem_nhds P₀.zero_mem)).exists
  -- the test point
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (Nat.succ_pos N)
  have hxn : ‖x‖ ^ (N + 1) = (p : ℝ)⁻¹ := by rw [← norm_pow, hx, cp_norm]
  have hx1 : ‖x‖ < 1 := by
    by_contra hge
    push Not at hge
    have := one_le_pow₀ (n := N + 1) hge
    rw [hxn] at this
    exact absurd this (not_le.2 (inv_lt_one_of_one_lt₀ hp1))
  have hx0 : 0 < ‖x‖ := by
    rcases (norm_nonneg x).eq_or_lt with h | h
    · rw [← h, zero_pow (Nat.succ_ne_zero N)] at hxn
      have : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
      linarith
    · exact h
  obtain ⟨h, hc, hhi, hhj⟩ := H x hx1
  -- the ring of definition has bounded image
  have hU : h ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : P) :=
    hc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.ball_mem_nhds _ one_pos)
  obtain ⟨k, hk⟩ := hJ'.2 _ (continuous_subtype_val.continuousAt.preimage_mem_nhds
    (show h ⁻¹' Metric.ball 0 1 ∈ 𝓝 ((0 : P₀) : P) from hU))
  have hO : IsOpen (Subtype.val '' ((J ^ k : Ideal P₀) : Set P₀)) :=
    hP₀.isOpenMap_subtype_val _ (hJ'.1 k)
  have h3 : Tendsto (fun n : ℕ => (i (p : ℚ_[p])) ^ n) atTop (𝓝 0) := by
    have := (hi.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt p))
    simpa [Function.comp_def] using this
  obtain ⟨M, ⟨m, hm, hm'⟩⟩ := (h3.eventually_mem (hO.mem_nhds ⟨0, zero_mem _, rfl⟩)).exists
  have hhp : ∀ q : ℚ_[p], h (i q) = algebraMap ℚ_[p] ℂ_[p] q := fun q =>
    DFunLike.congr_fun hhi q
  have hb : ∀ a ∈ P₀, ‖h a‖ < (p : ℝ) ^ M := by
    intro a ha
    have h4 : ‖h ((m * ⟨a, ha⟩ : P₀) : P)‖ < 1 := by
      have := hk (Ideal.mul_mem_right (⟨a, ha⟩ : P₀) _ hm)
      simpa using this
    rw [Subring.coe_mul, hm', map_mul, map_pow, hhp, norm_mul, norm_pow, norm_algebraMap',
      Padic.norm_p, inv_pow] at h4
    have h5 : (0 : ℝ) < (p : ℝ) ^ M := by positivity
    rwa [inv_mul_lt_iff₀ h5, mul_one] at h4
  -- the quotient of the power of T by p would be power-bounded
  have h6 : ‖h (i (p : ℚ_[p])⁻¹ * (j PowerSeries.X) ^ N)‖ = p * ‖x‖ ^ N := by
    rw [map_mul, map_pow, hhp, hhj, norm_mul, norm_pow, norm_algebraMap', norm_inv, Padic.norm_p,
      inv_inv]
  have h7 : 1 < (p : ℝ) * ‖x‖ ^ N := by
    have h8 : ‖x‖ ^ (N + 1) < ‖x‖ ^ N := pow_lt_pow_right_of_lt_one₀ hx0 hx1 (Nat.lt_succ_self N)
    rw [hxn] at h8
    rwa [inv_lt_iff_one_lt_mul₀' (by linarith)] at h8
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ M) h7
  have h9 := hb _ (P₀.pow_mem hN r)
  rw [map_pow, norm_pow, h6] at h9
  exact lt_asymm hr h9

end OMA.Aux402931

open scoped PowerSeries.WithPiTopology in
theorem OMA.solution : type_of% @OMA.S_mo_402931.main := by
  intro p hp
  have hps : IsHuberPair (PowerSeries ℤ_[p]) ⊤ :=
    OMA.Aux402931.pair_top _ _ (Submodule.FG.sup (Submodule.fg_span_singleton _) (Submodule.fg_span_singleton _))
      (OMA.Aux402931.ps_adic p)
  refine ⟨⟨OMA.Aux402931.pair_top _ _ (Submodule.fg_span_singleton _) (OMA.Aux402931.zp_adic p),
      OMA.Aux402931.complete_of_uniform _⟩,
    ⟨OMA.Aux402931.pair_ball (p : ℚ_[p]) (OMA.Aux402931.p_ne p) (OMA.Aux402931.norm_p_lt p),
      OMA.Aux402931.complete_of_uniform _⟩,
    ⟨hps, OMA.Aux402931.complete_of_uniform _⟩,
    ⟨continuous_subtype_val, fun a _ => a.2⟩,
    ⟨PowerSeries.WithPiTopology.continuous_C, fun _ _ => Subring.mem_top _⟩, ?_⟩
  rintro ⟨P, _, _, Pplus, i, j, hP, hi, hj, -, hU⟩
  refine OMA.Aux402931.no_pushout p P hP.1 i j hi.1 hj.1 fun x hx => ?_
  obtain ⟨g, hg, hgx, hgc⟩ := OMA.Aux402931.exists_eval p x hx
  have hpn : ‖(p : ℂ_[p])‖ < 1 := by
    rw [OMA.Aux402931.cp_norm]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt)
  obtain ⟨h, hh, h1, h2⟩ := hU ℂ_[p] inferInstance inferInstance (OMA.Aux402931.ball ℂ_[p])
    (algebraMap ℚ_[p] ℂ_[p]) g
    (OMA.Aux402931.pair_ball (p : ℂ_[p]) (by exact_mod_cast hp.1.ne_zero) hpn)
    (OMA.Aux402931.complete_of_uniform _)
    ⟨(algebraMap_isometry ℚ_[p] ℂ_[p]).continuous, fun a ha => by
      rw [OMA.Aux402931.mem_ball, norm_algebraMap']; exact ha⟩ hg hgc
  exact ⟨h, hh.1, h1, by rw [← hgx, ← h2]; rfl⟩
