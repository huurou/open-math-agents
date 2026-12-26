import OMAStatements.S_mo_58291

open OMA.S_mo_58291 MvPolynomial

namespace OMA.P_mo_58291

variable {σ k : Type} [Field k]

theorem eqn_mk (q : Place σ k) : Associates.mk (eqn q) = q.1 := Quot.out_eq q.1

theorem eqn_irr (q : Place σ k) : Irreducible (eqn q) := by
  rw [← Associates.irreducible_mk, eqn_mk]; exact q.2

theorem eqn_prime (q : Place σ k) : Prime (eqn q) := (eqn_irr q).prime

theorem fin_mult (q : Place σ k) {a : Poly σ k} (ha : a ≠ 0) : FiniteMultiplicity (eqn q) a :=
  FiniteMultiplicity.of_prime_left (eqn_prime q) ha

theorem mult_mul (q : Place σ k) {a b : Poly σ k} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity (eqn q) (a * b) = multiplicity (eqn q) a + multiplicity (eqn q) b :=
  multiplicity_mul (eqn_prime q) (fin_mult q (mul_ne_zero ha hb))

theorem den_ne (f : Fun σ k) : (IsFractionRing.den (Poly σ k) f : Poly σ k) ≠ 0 :=
  nonZeroDivisors.ne_zero (IsFractionRing.den (Poly σ k) f).2

theorem num_ne {f : Fun σ k} (hf : f ≠ 0) : IsFractionRing.num (Poly σ k) f ≠ 0 :=
  fun h => hf ((IsFractionRing.num_eq_zero f).1 h)

theorem alg_ne {a : Poly σ k} (ha : a ≠ 0) : algebraMap (Poly σ k) (Fun σ k) a ≠ 0 := by
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact ha

theorem cross {f : Fun σ k} {a b : Poly σ k} (hb : b ≠ 0)
    (h : f = algebraMap _ _ a / algebraMap _ _ b) :
    IsFractionRing.num (Poly σ k) f * b = a * (IsFractionRing.den (Poly σ k) f : Poly σ k) := by
  apply IsFractionRing.injective (Poly σ k) (Fun σ k)
  rw [map_mul, map_mul, ← div_eq_div_iff (alg_ne (den_ne f)) (alg_ne hb), ← h]
  exact IsFractionRing.mk'_num_den' (Poly σ k) f

theorem ord_div (q : Place σ k) {f : Fun σ k} {a b : Poly σ k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : f = algebraMap _ _ a / algebraMap _ _ b) :
    ord q f = multiplicity (eqn q) a - multiplicity (eqn q) b := by
  have hf : f ≠ 0 := by rw [h]; exact div_ne_zero (alg_ne ha) (alg_ne hb)
  have h1 := congrArg (multiplicity (eqn q)) (cross hb h)
  rw [mult_mul q (num_ne hf) hb, mult_mul q ha (den_ne f)] at h1
  unfold ord
  omega

theorem inf_div {f : Fun σ k} {a b : Poly σ k} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : f = algebraMap _ _ a / algebraMap _ _ b) :
    ordInf f = b.totalDegree - a.totalDegree := by
  have hf : f ≠ 0 := by rw [h]; exact div_ne_zero (alg_ne ha) (alg_ne hb)
  have h1 := congrArg totalDegree (cross hb h)
  rw [totalDegree_mul_of_isDomain (num_ne hf) hb, totalDegree_mul_of_isDomain ha (den_ne f)] at h1
  unfold ordInf
  omega

theorem ord_mul (q : Place σ k) {f g : Fun σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord q (f * g) = ord q f + ord q g := by
  rw [ord_div q (mul_ne_zero (num_ne hf) (num_ne hg)) (mul_ne_zero (den_ne f) (den_ne g)) (by
    rw [map_mul, map_mul, ← div_mul_div_comm, IsFractionRing.mk'_num_den', IsFractionRing.mk'_num_den']),
    mult_mul q (num_ne hf) (num_ne hg), mult_mul q (den_ne f) (den_ne g)]
  unfold ord
  push_cast
  ring

theorem inf_mul {f g : Fun σ k} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordInf (f * g) = ordInf f + ordInf g := by
  rw [inf_div (mul_ne_zero (num_ne hf) (num_ne hg)) (mul_ne_zero (den_ne f) (den_ne g)) (by
    rw [map_mul, map_mul, ← div_mul_div_comm, IsFractionRing.mk'_num_den', IsFractionRing.mk'_num_den']),
    totalDegree_mul_of_isDomain (num_ne hf) (num_ne hg),
    totalDegree_mul_of_isDomain (den_ne f) (den_ne g)]
  unfold ordInf
  push_cast
  ring

theorem ord_alg (q : Place σ k) {a : Poly σ k} (ha : a ≠ 0) :
    ord q (algebraMap _ (Fun σ k) a) = multiplicity (eqn q) a := by
  rw [ord_div q ha one_ne_zero (by rw [map_one, div_one]),
    multiplicity_eq_zero.2 (fun h => (eqn_irr q).not_isUnit (isUnit_of_dvd_one h))]
  simp

theorem inf_alg {a : Poly σ k} (ha : a ≠ 0) :
    ordInf (algebraMap _ (Fun σ k) a) = -(a.totalDegree : ℤ) := by
  rw [inf_div ha one_ne_zero (by rw [map_one, div_one])]
  simp

/-- The order as a homomorphism. -/
noncomputable def ordA (q : Place σ k) : Additive (Fun σ k)ˣ →+ ℤ :=
  AddMonoidHom.mk' (fun u => ord q (u.toMul : Fun σ k)) (fun u v => ord_mul q u.toMul.ne_zero v.toMul.ne_zero)

/-- The order at infinity as a homomorphism. -/
noncomputable def infA : Additive (Fun σ k)ˣ →+ ℤ :=
  AddMonoidHom.mk' (fun u => ordInf (u.toMul : Fun σ k)) (fun u v => inf_mul u.toMul.ne_zero v.toMul.ne_zero)

/-- A nonzero polynomial as a unit of the function field. -/
noncomputable def un {a : Poly σ k} (ha : a ≠ 0) : Additive (Fun σ k)ˣ :=
  Additive.ofMul (Units.mk0 _ (alg_ne ha))

theorem mult_irr (q q' : Place σ k) {a : Poly σ k} (ha : Associates.mk a = q'.1) [Decidable (q = q')] :
    multiplicity (eqn q) a = if q = q' then 1 else 0 := by
  have hirr : Irreducible a := by rw [← Associates.irreducible_mk, ha]; exact q'.2
  split_ifs with h
  · subst h
    have : Associated (eqn q) a := by rw [← Associates.mk_eq_mk_iff_associated, eqn_mk, ha]
    rw [← multiplicity_eq_of_associated_right this]
    exact multiplicity_self
  · rw [multiplicity_eq_zero]
    intro hd
    apply h
    apply Subtype.ext
    rw [← ha, ← eqn_mk q, Associates.mk_eq_mk_iff_associated]
    exact (eqn_irr q).associated_of_dvd hirr hd

theorem deg_assoc {a b : Poly σ k} (ha : a ≠ 0) (h : Associated a b) : a.totalDegree = b.totalDegree := by
  obtain ⟨u, rfl⟩ := h
  have h1 := congrArg totalDegree u.mul_inv
  rw [totalDegree_mul_of_isDomain u.ne_zero u⁻¹.ne_zero, totalDegree_one] at h1
  rw [totalDegree_mul_of_isDomain ha u.ne_zero]
  omega

/-- The function with finite divisor D. -/
noncomputable def gen (D : Div σ k) : Additive (Fun σ k)ˣ :=
  D.1.sum fun q c => c • un (eqn_irr q).ne_zero

theorem ord_gen (D : Div σ k) (q : Place σ k) : ordA q (gen D) = D.1 q := by
  classical
  unfold gen
  rw [map_finsuppSum]
  have : ∀ (q' : Place σ k) (c : ℤ), ordA q (c • un (eqn_irr q').ne_zero) = if q' = q then c else 0 := by
    intro q' c
    rw [map_zsmul]
    change c • ord q (algebraMap _ (Fun σ k) (eqn q')) = _
    rw [ord_alg q (eqn_irr q').ne_zero, mult_irr q q' (eqn_mk q')]
    by_cases h : q = q'
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  simp_rw [this]
  rw [Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

theorem inf_gen (D : Div σ k) : infA (gen D) = D.2 - deg D := by
  unfold gen deg
  rw [map_finsuppSum]
  have : ∀ (q' : Place σ k) (c : ℤ), infA (c • un (eqn_irr q').ne_zero) = -(c * ((eqn q').totalDegree : ℤ)) := by
    intro q' c
    rw [map_zsmul]
    change c • ordInf (algebraMap _ (Fun σ k) (eqn q')) = _
    rw [inf_alg (eqn_irr q').ne_zero, smul_eq_mul]; ring
  simp_rw [this]
  unfold Finsupp.sum
  rw [Finset.sum_neg_distrib]; ring

theorem isPoly {h : Fun σ k} (hh : h ≠ 0) (ho : ∀ q, 0 ≤ ord q h) :
    ∃ P : Poly σ k, P ≠ 0 ∧ h = algebraMap _ _ P := by
  have hu : IsUnit (IsFractionRing.den (Poly σ k) h : Poly σ k) := by
    by_contra hu
    obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu (den_ne h)
    let q : Place σ k := ⟨Associates.mk p, Associates.irreducible_mk.2 hp⟩
    have ha : Associated (eqn q) p := by rw [← Associates.mk_eq_mk_iff_associated, eqn_mk]
    have h1 : eqn q ∣ (IsFractionRing.den (Poly σ k) h : Poly σ k) := ha.dvd.trans hpd
    have h2 : ¬ eqn q ∣ IsFractionRing.num (Poly σ k) h := fun h2 =>
      (eqn_irr q).not_isUnit (IsFractionRing.num_den_reduced (Poly σ k) h h2 h1)
    have h3 := ho q
    unfold ord at h3
    rw [multiplicity_eq_zero.2 h2] at h3
    have h4 : multiplicity (eqn q) (IsFractionRing.den (Poly σ k) h : Poly σ k) ≠ 0 := fun h5 =>
      multiplicity_eq_zero.1 h5 h1
    omega
  obtain ⟨P, hP⟩ := IsFractionRing.isInteger_of_isUnit_den hu
  exact ⟨P, fun h0 => hh (by rw [← hP, h0, map_zero]), hP.symm⟩

/-- Multiplication by the inverse of the generator. -/
noncomputable def T (D : Div σ k) : Poly σ k →ₗ[k] Fun σ k :=
  (LinearMap.mulLeft k (((gen D).toMul⁻¹ : (Fun σ k)ˣ) : Fun σ k)) ∘ₗ
    (IsScalarTower.toAlgHom k (Poly σ k) (Fun σ k)).toLinearMap

theorem T_apply (D : Div σ k) (P : Poly σ k) :
    T D P = (((gen D).toMul⁻¹ : (Fun σ k)ˣ) : Fun σ k) * algebraMap _ _ P := rfl

theorem T_inj (D : Div σ k) : Function.Injective (T D) := by
  intro P Q h
  rw [T_apply, T_apply] at h
  exact IsFractionRing.injective (Poly σ k) (Fun σ k) (mul_left_cancel₀ (Units.ne_zero _) h)

theorem mem_L (D : Div σ k) (f : Fun σ k) :
    f ∈ L D ↔ ∃ P : Poly σ k, f = T D P ∧ (P = 0 ∨ (P.totalDegree : ℤ) ≤ deg D) := by
  constructor
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨0, by rw [map_zero], Or.inl rfl⟩
    · by_cases hf : f = 0
      · exact ⟨0, by rw [map_zero, hf], Or.inl rfl⟩
      · let g : Fun σ k := (gen D).toMul
        have hg : g ≠ 0 := Units.ne_zero _
        have o1 : ∀ q, ord q (f * g) = ord q f + D.1 q := fun q => by
          rw [ord_mul q hf hg]; congr 1; exact ord_gen D q
        have o2 : ordInf (f * g) = ordInf f + (D.2 - deg D) := by
          rw [inf_mul hf hg]; congr 1; exact inf_gen D
        obtain ⟨P, hP0, hP⟩ := isPoly (mul_ne_zero hf hg) (fun q => by rw [o1]; exact h1 q)
        refine ⟨P, ?_, Or.inr ?_⟩
        · rw [T_apply, ← hP, mul_comm f, ← mul_assoc, Units.inv_mul, one_mul]
        · rw [hP, inf_alg hP0] at o2; omega
  · rintro ⟨P, rfl, hP⟩
    by_cases hP0 : P = 0
    · left; rw [hP0, map_zero]
    · have hd := hP.resolve_left hP0
      right
      have hinv : ((((gen D).toMul⁻¹ : (Fun σ k)ˣ)) : Fun σ k) ≠ 0 := Units.ne_zero _
      have a1 : ∀ q, ord q (((gen D).toMul⁻¹ : (Fun σ k)ˣ) : Fun σ k) = - D.1 q := fun q => by
        have := map_neg (ordA q) (gen D)
        rw [ord_gen] at this; exact this
      have a2 : ordInf (((gen D).toMul⁻¹ : (Fun σ k)ˣ) : Fun σ k) = - (D.2 - deg D) := by
        have := map_neg infA (gen D)
        rw [inf_gen] at this; exact this
      constructor
      · intro q
        rw [T_apply, ord_mul q hinv (alg_ne hP0), a1, ord_alg q hP0]; omega
      · rw [T_apply, inf_mul hinv (alg_ne hP0), a2, inf_alg hP0]; omega

theorem L_neg (D : Div σ k) (h : deg D < 0) : L D = {0} := by
  ext f
  rw [mem_L, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, rfl, hP | hP⟩
    · rw [hP, map_zero]
    · omega
  · rintro rfl; exact ⟨0, by rw [map_zero], Or.inl rfl⟩

theorem L_nonneg (D : Div σ k) (h : 0 ≤ deg D) :
    L D = ((restrictTotalDegree σ k (deg D).toNat).map (T D) : Submodule k (Fun σ k)) := by
  ext f
  rw [mem_L]
  constructor
  · rintro ⟨P, rfl, hP⟩
    refine ⟨P, (mem_restrictTotalDegree _ _ _).2 ?_, rfl⟩
    rcases hP with hP | hP
    · rw [hP, totalDegree_zero]; exact Nat.zero_le _
    · omega
  · rintro ⟨P, hP, rfl⟩
    have := (mem_restrictTotalDegree _ _ _).1 hP
    exact ⟨P, rfl, Or.inr (by omega)⟩

theorem span_L (D : Div σ k) : (Submodule.span k (L D) : Set (Fun σ k)) = L D := by
  rcases lt_or_ge (deg D) 0 with h | h
  · rw [L_neg D h]; simp
  · rw [L_nonneg D h, Submodule.span_eq]

theorem l_neg (D : Div σ k) (h : deg D < 0) : l D = 0 := by
  unfold l
  rw [L_neg D h]; simp

theorem l_nonneg (D : Div σ k) (h : 0 ≤ deg D) :
    l D = Module.finrank k (restrictTotalDegree σ k (deg D).toNat) := by
  unfold l
  rw [L_nonneg D h, Submodule.span_eq]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (T D) (T_inj D) _)).symm

theorem card_mon (n d : ℕ) :
    Nat.card {s : Fin n →₀ ℕ | (s.sum fun _ e => e) ≤ d} = (n + d).choose n := by
  classical
  have hs : ∀ s : Fin n →₀ ℕ, (s.sum fun _ e => e) = ∑ i, s i := fun s =>
    Finsupp.sum_fintype _ _ (fun _ => rfl)
  let e : {s : Fin n →₀ ℕ | (s.sum fun _ e => e) ≤ d} ≃
      ((Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag d : Finset _) :=
    { toFun := fun s => ⟨Finsupp.cons (d - ∑ i, s.1 i) s.1, by
        have := s.2
        rw [Set.mem_setOf_eq, hs] at this
        rw [Finset.mem_finsuppAntidiag, Fin.sum_univ_succ, Finsupp.cons_zero]
        simp only [Finsupp.cons_succ]
        exact ⟨by omega, Finset.subset_univ _⟩⟩
      invFun := fun t => ⟨Finsupp.tail t.1, by
        have := (Finset.mem_finsuppAntidiag.1 t.2).1
        rw [Fin.sum_univ_succ] at this
        rw [Set.mem_setOf_eq, hs]
        simp only [Finsupp.tail_apply]
        omega⟩
      left_inv := fun s => Subtype.ext (Finsupp.tail_cons _ _)
      right_inv := fun t => by
        apply Subtype.ext
        have := (Finset.mem_finsuppAntidiag.1 t.2).1
        rw [Fin.sum_univ_succ] at this
        change Finsupp.cons (d - ∑ i, Finsupp.tail t.1 i) (Finsupp.tail t.1) = t.1
        have h2 : d - ∑ i, Finsupp.tail t.1 i = t.1 0 := by
          simp only [Finsupp.tail_apply]; omega
        rw [h2, Finsupp.cons_tail] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin,
    show n + 1 + d - 1 = n + d by omega, Nat.choose_symm_add]

theorem finrank_restrict (n d : ℕ) :
    Module.finrank k (restrictTotalDegree (Fin n) k d) = (n + d).choose n := by
  rw [← card_mon]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport k _)

theorem finrank_zero : Module.finrank k (restrictTotalDegree σ k 0) = 1 := by
  refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport k
    {s : σ →₀ ℕ | (s.sum fun _ e => e) ≤ 0})).trans ?_
  have : {s : σ →₀ ℕ | (s.sum fun _ e => e) ≤ 0} = {0} := by
    ext s
    rw [Set.mem_setOf_eq, Nat.le_zero, Set.mem_singleton_iff]
    constructor
    · intro h
      ext i
      by_contra hi
      have := (Finset.sum_eq_zero_iff.1 h) i (Finsupp.mem_support_iff.2 hi)
      exact hi this
    · rintro rfl; simp
  rw [this]
  simp

theorem deg_W (n : ℕ) (D : Div (Fin n) k) : deg (W n k - D) = -((n : ℤ) + 1) - deg D := by
  unfold deg W
  rw [Prod.fst_sub, Prod.snd_sub, zero_sub, Finsupp.sum_neg_index (by simp)]
  simp only [neg_mul]
  unfold Finsupp.sum
  rw [Finset.sum_neg_distrib]; ring

/-- Existence of the divisor of a unit. -/
def Prin (u : Additive (Fun σ k)ˣ) : Prop :=
  ∃ E : Div σ k, (∀ q, E.1 q = ordA q u) ∧ E.2 = infA u ∧ deg E = 0

theorem prin_add {u v : Additive (Fun σ k)ˣ} (hu : Prin u) (hv : Prin v) : Prin (u + v) := by
  obtain ⟨E, h1, h2, h3⟩ := hu
  obtain ⟨F, g1, g2, g3⟩ := hv
  refine ⟨E + F, fun q => ?_, ?_, ?_⟩
  · rw [Prod.fst_add, Finsupp.add_apply, h1, g1, map_add]
  · rw [Prod.snd_add, h2, g2, map_add]
  · unfold deg at *
    rw [Prod.fst_add, Prod.snd_add, Finsupp.sum_add_index' (by simp) (by intros; ring)]
    linarith

theorem prin_neg {u : Additive (Fun σ k)ˣ} (hu : Prin u) : Prin (-u) := by
  obtain ⟨E, h1, h2, h3⟩ := hu
  refine ⟨-E, fun q => ?_, ?_, ?_⟩
  · rw [Prod.fst_neg, Finsupp.neg_apply, h1, map_neg]
  · rw [Prod.snd_neg, h2, map_neg]
  · unfold deg at *
    rw [Prod.fst_neg, Prod.snd_neg, Finsupp.sum_neg_index (by simp)]
    simp only [neg_mul]
    unfold Finsupp.sum at *
    rw [Finset.sum_neg_distrib]; linarith

theorem un_mul {a b : Poly σ k} (ha : a ≠ 0) (hb : b ≠ 0) :
    un (mul_ne_zero ha hb) = un ha + un hb := by
  apply Additive.toMul.injective
  apply Units.ext
  exact map_mul (algebraMap (Poly σ k) (Fun σ k)) a b

theorem prin_poly (a : Poly σ k) : ∀ ha : a ≠ 0, Prin (un ha) := by
  classical
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => intro h; exact absurd rfl h
  | unit u hu =>
    intro h
    refine ⟨0, fun q => ?_, ?_, ?_⟩
    · change 0 = ord q (algebraMap _ (Fun σ k) u)
      rw [ord_alg q h, multiplicity_eq_zero.2 (fun hd => (eqn_irr q).not_isUnit (isUnit_of_dvd_unit hd hu))]
      rfl
    · change 0 = ordInf (algebraMap _ (Fun σ k) u)
      rw [inf_alg h, ← deg_assoc one_ne_zero (associated_one_iff_isUnit.2 hu).symm, totalDegree_one]
      rfl
    · unfold deg; simp
  | mul a p ha0 hp ih =>
    intro h
    have hp0 := hp.ne_zero
    rw [un_mul hp0 ha0]
    refine prin_add ?_ (ih ha0)
    let q : Place σ k := ⟨Associates.mk p, Associates.irreducible_mk.2 hp⟩
    have hq : Associated (eqn q) p := by rw [← Associates.mk_eq_mk_iff_associated, eqn_mk]
    refine ⟨(Finsupp.single q 1, -(p.totalDegree : ℤ)), fun q' => ?_, ?_, ?_⟩
    · change _ = ord q' (algebraMap _ (Fun σ k) p)
      rw [ord_alg q' hp0, mult_irr q' q rfl, Finsupp.single_apply]
      by_cases h : q = q'
      · rw [if_pos h, if_pos h.symm]; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]; rfl
    · exact (inf_alg hp0).symm
    · unfold deg
      change (Finsupp.single q (1 : ℤ)).sum _ + -(p.totalDegree : ℤ) = 0
      rw [Finsupp.sum_single_index (by simp), deg_assoc (eqn_irr q).ne_zero hq]; ring

end OMA.P_mo_58291

open OMA.P_mo_58291

theorem OMA.solution : type_of% @OMA.S_mo_58291.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ f hf
    have h := prin_add (prin_poly _ (num_ne hf)) (prin_neg (prin_poly _ (den_ne f)))
    have hu : un (num_ne hf) + -un (den_ne f) = Additive.ofMul (Units.mk0 f hf) := by
      apply Additive.toMul.injective
      apply Units.ext
      change algebraMap _ (Fun σ k) _ * (algebraMap _ (Fun σ k) _)⁻¹ = f
      rw [← div_eq_mul_inv]
      exact IsFractionRing.mk'_num_den' (Poly σ k) f
    rw [hu] at h
    exact h
  · intro σ D
    refine ⟨span_L D, L_neg D, fun h => ?_⟩
    rw [l_nonneg D h.ge, h]
    exact finrank_zero
  · intro n D
    have hl : 0 ≤ deg D → l D = (n + (deg D).toNat).choose n := fun h => by
      rw [l_nonneg D h, finrank_restrict]
    refine ⟨?_, hl, ?_⟩
    · rcases lt_or_ge (deg D) 0 with h | h
      · rw [L_neg D h]; infer_instance
      · rw [L_nonneg D h, Submodule.span_eq]; infer_instance
    · rcases lt_or_ge (deg D) 0 with h | h
      · rw [l_neg D h]
        rcases lt_or_ge (deg (W n k - D)) 0 with h' | h'
        · rw [l_neg _ h']
          rw [deg_W] at h'
          obtain ⟨m, hm⟩ : ∃ m : ℕ, deg D + n = m := ⟨(deg D + n).toNat, by omega⟩
          rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
          simp
        · rw [l_nonneg _ h', finrank_restrict]
          rw [deg_W] at h' ⊢
          obtain ⟨m, hm⟩ : ∃ m : ℕ, -((n : ℤ) + 1) - deg D = m := ⟨_, (Int.toNat_of_nonneg h').symm⟩
          rw [hm, Int.toNat_natCast, show deg D + n = -((m : ℤ) + 1) by omega, Ring.choose_neg,
            show (m : ℤ) + 1 + n - 1 = ((n + m : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast]
          simp [Int.negOnePow_def, Units.smul_def]
      · have h' : deg (W n k - D) < 0 := by rw [deg_W]; omega
        rw [l_neg _ h', hl h]
        obtain ⟨m, hm⟩ : ∃ m : ℕ, deg D = m := ⟨_, (Int.toNat_of_nonneg h).symm⟩
        rw [hm, Int.toNat_natCast, show (m : ℤ) + n = ((n + m : ℕ) : ℤ) by push_cast; ring,
          Ring.choose_natCast]
        simp
  · intro σ D hσ h hfin
    rw [L_nonneg D h.le, Submodule.span_eq] at hfin
    haveI := Module.Finite.equiv (Submodule.equivMapOfInjective (T D) (T_inj D)
      (restrictTotalDegree σ k (deg D).toNat)).symm
    let v : σ → restrictTotalDegree σ k (deg D).toNat := fun i => ⟨X i, by
      rw [mem_restrictTotalDegree, totalDegree_X]; omega⟩
    have hv : LinearIndependent k v :=
      LinearIndependent.of_comp (Submodule.subtype _) (linearIndependent_X σ k)
    have := hv.finite
    exact not_finite σ
