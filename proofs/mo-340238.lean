import OMAStatements.S_mo_340238

open OMA.S_mo_340238

namespace OMA.P340238

open TopologicalSpace Polynomial
open scoped TensorProduct

section zariski

variable {S : Type} [TopologicalSpace S] [IrreducibleSpace S] {G : Type} [Group G] {ι : Type} {U : ι → Opens S}
  {g : ι → ι → S → G}

theorem const (hg : ∀ i j, IsLocallyConstant fun x : (U i ⊓ U j : Opens S) => g i j x) (i j : ι) {x y : S}
    (hx : x ∈ U i ∧ x ∈ U j) (hy : y ∈ U i ∧ y ∈ U j) : g i j x = g i j y := by
  have h1 : IsPreconnected ((U i ⊓ U j : Opens S) : Set S) :=
    ((PreirreducibleSpace.isPreirreducible_univ (X := S)).open_subset (U i ⊓ U j).isOpen
      (Set.subset_univ _)).isPreconnected
  haveI : PreconnectedSpace (U i ⊓ U j : Opens S) := isPreconnected_iff_preconnectedSpace.1 h1
  exact (hg i j).apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

theorem meet {A B : Opens S} (hA : ∃ x, x ∈ A) (hB : ∃ x, x ∈ B) : ∃ x, x ∈ A ∧ x ∈ B := by
  obtain ⟨x, hx⟩ := nonempty_preirreducible_inter A.isOpen B.isOpen hA hB
  exact ⟨x, hx⟩

theorem zariski (hU : ∀ x, ∃ i, x ∈ U i) (hg : ∀ i j, IsLocallyConstant fun x : (U i ⊓ U j : Opens S) => g i j x)
    (hc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x) :
    ∃ h : ι → G, ∀ i j x, x ∈ U i → x ∈ U j → g i j x = h i * (h j)⁻¹ := by
  classical
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  obtain ⟨k, hk⟩ := hU x₀
  let h : ι → G := fun i => if hi : ∃ x, x ∈ U i ∧ x ∈ U k then g i k hi.choose else 1
  have hh : ∀ i z, z ∈ U i → z ∈ U k → h i = g i k z := by
    intro i z h1 h2
    have hi : ∃ x, x ∈ U i ∧ x ∈ U k := ⟨z, h1, h2⟩
    show (if hi : ∃ x, x ∈ U i ∧ x ∈ U k then g i k hi.choose else 1) = g i k z
    rw [dif_pos hi]
    exact const hg i k hi.choose_spec ⟨h1, h2⟩
  refine ⟨h, fun i j x hi hj => ?_⟩
  obtain ⟨z, hz, hzk⟩ := meet (A := U i ⊓ U j) (B := U k) ⟨x, hi, hj⟩ ⟨x₀, hk⟩
  rw [hh i z hz.1 hzk, hh j z hz.2 hzk, const hg i j ⟨hi, hj⟩ hz]
  exact eq_mul_inv_of_mul_eq (hc i j k z hz.1 hz.2 hzk)

end zariski

section cover

variable {A : Type} [CommRing A] (t : A)

/-- the double cover given by a square root of t -/
abbrev B : Type := AdjoinRoot (X ^ 2 - C t : A[X])

/-- the square root -/
noncomputable abbrev r : B t := AdjoinRoot.root (X ^ 2 - C t : A[X])

theorem r_sq : r t * r t = algebraMap A (B t) t := by
  have h : AdjoinRoot.mk (X ^ 2 - C t : A[X]) (X ^ 2 - C t) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h
  exact (pow_two (r t)).symm.trans h

theorem decomp (c : B t) : ∃ a b : A, c = algebraMap A (B t) a + algebraMap A (B t) b * r t := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨a, 0, ?_⟩
    rw [map_zero, zero_mul, add_zero]
    rfl
  | add p q hp hq =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨a', b', h'⟩ := hq
    refine ⟨a + a', b + b', ?_⟩
    rw [map_add, h, h', map_add, map_add]
    ring
  | monomial n a h =>
    obtain ⟨u, v, h⟩ := h
    refine ⟨v * t, u, ?_⟩
    have e : (C a * X ^ (n + 1) : A[X]) = C a * X ^ n * X := by ring
    rw [e, map_mul, h, AdjoinRoot.mk_X, map_mul]
    linear_combination (algebraMap A (B t) v) * r_sq t

/-- the involution of the double cover, as a homomorphism -/
noncomputable def s : B t →ₐ[A] B t :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A (B t)) (-r t) (by
    have h := r_sq t
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.2 ((neg_sq (r t)).trans ((pow_two (r t)).trans h)))

theorem s_r : s t (r t) = -r t := AdjoinRoot.liftAlgHom_root ..

theorem s_s : (s t).comp (s t) = AlgHom.id A (B t) := by
  apply AdjoinRoot.algHom_ext
  show s t (s t (r t)) = r t
  rw [s_r, map_neg, s_r, neg_neg]

/-- the involution of the double cover -/
noncomputable def sig : B t ≃ₐ[A] B t := AlgEquiv.ofAlgHom (s t) (s t) (s_s t) (s_s t)

variable {t} (ht : IsUnit t) (h2 : IsUnit (2 : A))

theorem monic : (X ^ 2 - C t : A[X]).Monic := monic_X_pow_sub_C t two_ne_zero

theorem flat [Nontrivial A] : Module.FaithfullyFlat A (B t) := by
  haveI : Module.Free A (B t) := (monic (t := t)).free_adjoinRoot
  haveI : Nontrivial (B t) := by
    refine ⟨⟨AdjoinRoot.mk _ 1, 0, AdjoinRoot.mk_ne_zero_of_degree_lt monic one_ne_zero ?_⟩⟩
    rw [degree_X_pow_sub_C two_pos, degree_one]
    exact_mod_cast two_pos
  infer_instance

include ht h2

theorem unramified : Algebra.FormallyUnramified A (B t) := by
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro D _ _ J hJ f g hfg
  apply AdjoinRoot.algHom_ext
  set a := f (r t)
  set b := g (r t)
  have ha : a * a = algebraMap A D t := by rw [← map_mul, r_sq, AlgHom.commutes]
  have hb : b * b = algebraMap A D t := by rw [← map_mul, r_sq, AlgHom.commutes]
  have hab : a - b ∈ J := Ideal.Quotient.eq.1 (DFunLike.congr_fun hfg (r t))
  have h0 : (a - b) ^ 2 = 0 := by
    have h := Ideal.pow_mem_pow hab 2
    rw [hJ] at h
    exact h
  have hu : IsUnit a := isUnit_of_mul_isUnit_left (ha ▸ ht.map (algebraMap A D))
  have h2' : IsUnit (2 : D) := by
    have h := h2.map (algebraMap A D)
    rwa [map_ofNat] at h
  have h3 : (2 * a) * (a - b) = 0 := by linear_combination h0 + ha - hb
  exact sub_eq_zero.1 ((h2'.mul hu).mul_right_eq_zero.1 h3)

theorem etale : Algebra.Etale A (B t) := by
  haveI : Module.Free A (B t) := (monic (t := t)).free_adjoinRoot
  haveI := unramified ht h2
  exact Algebra.Etale.of_formallyUnramified_of_flat

omit ht h2 in
/-- the action map of the double cover -/
noncomputable def act (t : A) : (B t) ⊗[A] (B t) →ₐ[A] (B t) × (B t) :=
  (Algebra.TensorProduct.productMap (AlgHom.id A (B t)) (AlgHom.id A (B t))).prod
    (Algebra.TensorProduct.productMap (AlgHom.id A (B t)) (s t))

omit ht h2 in
theorem act_tmul (b c : B t) : act t (b ⊗ₜ c) = (b * c, b * s t c) := rfl

omit ht h2 in
theorem act_left (b : B t) : act t (b ⊗ₜ[A] 1) = (b, b) := by
  rw [act_tmul, map_one, mul_one]

set_option maxHeartbeats 1000000 in
theorem idem : ∃ e : (B t) ⊗[A] (B t), act t e = (1, 0) ∧
    ∀ z, z = ((act t z).1 ⊗ₜ[A] 1) * e + ((act t z).2 ⊗ₜ[A] 1) * (1 - e) := by
  obtain ⟨v, hv⟩ : ∃ v : B t, v * r t = 1 := by
    have h : IsUnit (r t) := isUnit_of_mul_isUnit_left (r_sq t ▸ ht.map (algebraMap A (B t)))
    exact h.exists_left_inv
  obtain ⟨w, hw⟩ : ∃ w : B t, w * 2 = 1 := by
    have h := h2.map (algebraMap A (B t))
    rw [map_ofNat] at h
    exact h.exists_left_inv
  let i₁ : B t →ₐ[A] (B t) ⊗[A] (B t) := Algebra.TensorProduct.includeLeft
  let i₂ : B t →ₐ[A] (B t) ⊗[A] (B t) := Algebra.TensorProduct.includeRight
  let e := i₁ w * (1 + i₁ v * i₂ (r t))
  have hV : i₁ v * i₁ (r t) = 1 := by rw [← map_mul, hv, map_one]
  have hW : i₁ w * 2 = 1 := by
    have h := congrArg i₁ hw
    rwa [map_mul, map_ofNat, map_one] at h
  have q1 : i₁ (r t) * i₁ (r t) = algebraMap A _ t := by rw [← map_mul, r_sq, AlgHom.commutes]
  have q2 : i₂ (r t) * i₂ (r t) = algebraMap A _ t := by rw [← map_mul, r_sq, AlgHom.commutes]
  have k1 : i₂ (r t) * e = i₁ (r t) * e := by
    show i₂ (r t) * (i₁ w * (1 + i₁ v * i₂ (r t))) = i₁ (r t) * (i₁ w * (1 + i₁ v * i₂ (r t)))
    linear_combination i₁ w * i₁ v * q2 - i₁ w * i₁ v * q1 + i₁ w * (i₁ (r t) - i₂ (r t)) * hV
  have k2 : i₂ (r t) * (1 - e) = -i₁ (r t) * (1 - e) := by
    show i₂ (r t) * (1 - i₁ w * (1 + i₁ v * i₂ (r t))) = -i₁ (r t) * (1 - i₁ w * (1 + i₁ v * i₂ (r t)))
    linear_combination -(i₁ w * i₁ v) * q2 + i₁ w * i₁ v * q1 - (i₁ w * (i₁ (r t) + i₂ (r t))) * hV
      - (i₁ (r t) + i₂ (r t)) * hW
  have m1 : ∀ c, i₂ c * e = i₁ c * e := by
    intro c
    obtain ⟨a, b, rfl⟩ := decomp t c
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
    linear_combination (algebraMap A ((B t) ⊗[A] (B t)) b) * k1
  have m2 : ∀ c, i₂ c * (1 - e) = i₁ (s t c) * (1 - e) := by
    intro c
    obtain ⟨a, b, rfl⟩ := decomp t c
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
      s_r, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, map_neg]
    linear_combination (algebraMap A ((B t) ⊗[A] (B t)) b) * k2
  have hz : ∀ z, z = i₁ (act t z).1 * e + i₁ (act t z).2 * (1 - e) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, Prod.fst_zero, Prod.snd_zero, map_zero, zero_mul, zero_mul, add_zero]
    | tmul b c =>
      have h1 : b ⊗ₜ[A] c = i₁ b * i₂ c := by
        show b ⊗ₜ[A] c = (b ⊗ₜ[A] 1) * (1 ⊗ₜ[A] c)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [act_tmul]
      show b ⊗ₜ[A] c = i₁ (b * c) * e + i₁ (b * s t c) * (1 - e)
      rw [h1, map_mul, map_mul]
      linear_combination i₁ b * m1 c + i₁ b * m2 c
    | add z z' h h' =>
      rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add]
      linear_combination h + h'
  have he : act t e = (1, 0) := by
    have h1 : act t (i₁ w) = (w, w) := by
      show act t (w ⊗ₜ[A] 1) = _
      rw [act_tmul, map_one, mul_one]
    have h2 : act t (i₁ v * i₂ (r t)) = (1, -1) := by
      have h3 : i₁ v * i₂ (r t) = v ⊗ₜ[A] r t := by
        show (v ⊗ₜ[A] 1) * (1 ⊗ₜ[A] r t) = v ⊗ₜ[A] r t
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h3, act_tmul, s_r, mul_neg, hv]
    show act t (i₁ w * (1 + i₁ v * i₂ (r t))) = _
    rw [map_mul, map_add, map_one, h1, h2]
    ext
    · show w * (1 + 1) = 1
      rw [one_add_one_eq_two, hw]
    · show w * (1 + -1) = 0
      rw [add_neg_cancel, mul_zero]
  exact ⟨e, he, hz⟩

theorem act_bijective : Function.Bijective (act t) := by
  obtain ⟨e, he, hz⟩ := idem ht h2
  constructor
  · intro z z' h
    rw [hz z, hz z', h]
  · rintro ⟨b, c⟩
    refine ⟨(b ⊗ₜ[A] 1) * e + (c ⊗ₜ[A] 1) * (1 - e), ?_⟩
    have h1 : act t ((b ⊗ₜ[A] 1) * e) = (b, 0) := by
      rw [map_mul (act t), he, act_left, Prod.mk_mul_mk, mul_one, mul_zero]
    have h2 : act t ((c ⊗ₜ[A] 1) * (1 - e)) = (0, c) := by
      rw [map_mul (act t), map_sub (act t), map_one (act t), he, act_left]
      show (c * (1 - 1), c * (1 - 0)) = (0, c)
      rw [sub_self, mul_zero, sub_zero, mul_one]
    rw [map_add (act t), h1, h2, Prod.mk_add_mk, add_zero, zero_add]

end cover

theorem not_square (y : Line) (hy : y * y = LaurentPolynomial.T 1) : False := by
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow y
  have h1 : Polynomial.toLaurent (p * p) = Polynomial.toLaurent (X ^ (2 * n + 1) : ℂ[X]) := by
    rw [map_mul, hp, Polynomial.toLaurent_X_pow]
    have h2 : (LaurentPolynomial.T ((2 * n + 1 : ℕ) : ℤ) : Line) =
        LaurentPolynomial.T 1 * (LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (n : ℤ)) := by
      rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      congr 1
      push_cast
      ring
    rw [h2, ← hy]
    ring
  have h3 := congrArg Polynomial.natDegree (Polynomial.toLaurent_injective h1)
  rw [natDegree_X_pow] at h3
  have h4 : p ≠ 0 := by
    rintro rfl
    rw [mul_zero, natDegree_zero] at h3
    omega
  rw [natDegree_mul h4 h4] at h3
  omega

end OMA.P340238

theorem OMA.solution : type_of% @OMA.S_mo_340238.main := by
  have ht : IsUnit (LaurentPolynomial.T 1 : Line) := LaurentPolynomial.isUnit_T 1
  have h2 : IsUnit (2 : Line) := by
    have h := (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ Line)
    rwa [map_ofNat] at h
  refine ⟨fun S _ _ G _ ι U g h1 h2 h3 => OMA.P340238.zariski h1 h2 h3, inferInstance, OMA.P340238.etale ht h2,
    OMA.P340238.flat, ⟨OMA.P340238.sig _, OMA.P340238.s_r _,
      AlgEquiv.ofBijective (OMA.P340238.act _) (OMA.P340238.act_bijective ht h2), fun b c => rfl⟩, ⟨fun φ => ?_⟩⟩
  apply OMA.P340238.not_square (φ (AdjoinRoot.root square))
  have h := OMA.P340238.r_sq (LaurentPolynomial.T 1 : Line)
  have h' := congrArg φ h
  rw [map_mul, AlgHom.commutes] at h'
  exact h'
