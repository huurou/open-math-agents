import OMAStatements.S_mo_370180

namespace OMA.P_mo_370180

open OMA.S_mo_370180 MvPolynomial

lemma pre_apply (c : ℂ) (f φ : Obs) : preQ c f φ = c • pb f φ + (f - X 1 * pderiv 1 f) * φ := rfl

lemma pd_comm (f : Obs) : pderiv (1 : Fin 2) (pderiv 0 f) = pderiv 0 (pderiv 1 f) := by
  have h : ⁅(pderiv (1 : Fin 2) : Derivation ℂ Obs Obs), (pderiv (0 : Fin 2) : Derivation ℂ Obs Obs)⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun i => ?_
    rw [Derivation.commutator_apply]
    fin_cases i <;> simp [pderiv_X, Pi.single_apply]
  have h1 := congrArg (fun D : Derivation ℂ Obs Obs => D f) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at h1
  exact sub_eq_zero.1 h1

lemma C2 : (C 2 : Obs) = 2 := map_ofNat C 2
lemma C3 : (C 3 : Obs) = 3 := map_ofNat C 3
lemma C6 : (C 6 : Obs) = 6 := map_ofNat C 6
lemma C9 : (C 9 : Obs) = 9 := map_ofNat C 9

theorem pre_dirac (c : ℂ) (d : ℕ) : IsDirac c d (preQ c) := by
  constructor
  · refine LinearMap.ext fun φ => ?_
    rw [pre_apply]
    simp [pb]
  · intro f g _ _
    refine LinearMap.ext fun φ => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, pre_apply, pb, map_add, map_sub,
      Derivation.leibniz, Derivation.map_smul, smul_eq_C_mul, smul_eq_mul, pderiv_X_self, pd_comm,
      pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide), pderiv_C]
    ring

theorem pre_red (c : ℂ) : ¬ Irred (preQ c (X 0)) (preQ c (X 1)) := by
  intro h
  let T : Module.End ℂ Obs := LinearMap.mulLeft ℂ (X 1) + c • (pderiv (0 : Fin 2)).toLinearMap
  have hT : ∀ φ, T φ = X 1 * φ + c • pderiv 0 φ := fun φ => rfl
  have n1 : pderiv (0 : Fin 2) (X 1 : Obs) = 0 := pderiv_X_of_ne (by decide)
  have n2 : pderiv (1 : Fin 2) (X 0 : Obs) = 0 := pderiv_X_of_ne (by decide)
  obtain ⟨z, hz⟩ := h T
    (by
      refine LinearMap.ext fun φ => ?_
      simp only [Module.End.mul_apply, hT, pre_apply, pb, map_add, map_sub, Derivation.leibniz, Derivation.map_smul,
        smul_eq_C_mul, smul_eq_mul, pderiv_X_self, pd_comm, n1, n2, pderiv_C, map_one, map_zero, Derivation.map_one_eq_zero]
      ring)
    (by
      refine LinearMap.ext fun φ => ?_
      simp only [Module.End.mul_apply, hT, pre_apply, pb, map_add, map_sub, Derivation.leibniz, Derivation.map_smul,
        smul_eq_C_mul, smul_eq_mul, pderiv_X_self, pd_comm, n1, n2, pderiv_C, map_one, map_zero, Derivation.map_one_eq_zero]
      ring)
  have h1 := congrArg (fun L : Module.End ℂ Obs => L 1) hz
  have h2 : (X 1 : Obs) = C z := by
    have h3 : T 1 = X 1 := by rw [hT]; simp
    rw [← h3]
    refine h1.trans ?_
    simp [Module.algebraMap_end_apply, smul_eq_C_mul]
  have h3 := congrArg (fun f : Obs => pderiv 1 f) h2
  simp at h3

section NoGo

variable {A : Type} [Ring A] [Algebra ℂ A]

/-- The computation in the Weyl algebra. -/
lemma weyl (c : ℂ) (x p : A) (h : p * x = x * p - c • (1 : A)) :
    (12 * c ^ 2) • (x * x * x * (p * p * p) - p * p * p * (x * x * x)) -
      ((x * x * x * (p * p) - p * p * (x * x * x)) * (x * x * (p * p * p) - p * p * p * (x * x)) -
        (x * x * (p * p * p) - p * p * p * (x * x)) * (x * x * x * (p * p) - p * p * (x * x * x))) =
      (36 * c ^ 5) • (1 : A) := by
  have h' : ∀ y, p * (x * y) = x * (p * y) - c • y := by
    intro y
    rw [← mul_assoc, h, sub_mul, mul_assoc, smul_mul_assoc, one_mul]
  have e1 : x * x * x * (p * p) - p * p * (x * x * x) = (6 * c) • (x * (x * p)) - (6 * c ^ 2) • x := by
    simp only [mul_assoc, h, h', mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul]
    module
  have e2 : x * x * (p * p * p) - p * p * p * (x * x) = (6 * c) • (x * (p * p)) - (6 * c ^ 2) • p := by
    simp only [mul_assoc, h, h', mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul]
    module
  have e3 : x * x * x * (p * p * p) - p * p * p * (x * x * x) =
      (9 * c) • (x * (x * (p * p))) - (18 * c ^ 2) • (x * p) + (6 * c ^ 3) • (1 : A) := by
    simp only [mul_assoc, h, h', mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul]
    module
  rw [e1, e2, e3]
  simp only [mul_assoc, h, h', mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_sub, smul_add, smul_smul]
  module

theorem nogo [Nontrivial A] (c : ℂ) (hc : c ≠ 0) (Q : Obs →ₗ[ℂ] A) (hQ : IsDirac c 3 Q) :
    ¬ Irred (Q (X 0)) (Q (X 1)) := by
  intro hI
  obtain ⟨h1, hQ⟩ := hQ
  have n1 : pderiv (0 : Fin 2) (X 1 : Obs) = 0 := pderiv_X_of_ne (by decide)
  have n2 : pderiv (1 : Fin 2) (X 0 : Obs) = 0 := pderiv_X_of_ne (by decide)
  have dX : ∀ i : Fin 2, (X i : Obs).totalDegree = 1 := fun i => totalDegree_X i
  have dm : ∀ (a b : Obs) (m n : ℕ), a.totalDegree ≤ m → b.totalDegree ≤ n → (a * b).totalDegree ≤ m + n :=
    fun a b m n ha hb => (totalDegree_mul a b).trans (add_le_add ha hb)
  have d1 : ∀ i : Fin 2, (X i : Obs).totalDegree ≤ 1 := fun i => (dX i).le
  have d2 : ∀ i j : Fin 2, (X i * X j : Obs).totalDegree ≤ 2 := fun i j => dm _ _ 1 1 (d1 i) (d1 j)
  have d3 : ∀ i j k : Fin 2, (X i * X j * X k : Obs).totalDegree ≤ 3 := fun i j k => dm _ _ 2 1 (d2 i j) (d1 k)
  have l1 : ∀ i : Fin 2, (X i : Obs).totalDegree ≤ 3 := fun i => (d1 i).trans (by norm_num)
  have l2 : ∀ i j : Fin 2, (X i * X j : Obs).totalDegree ≤ 3 := fun i j => (d2 i j).trans (by norm_num)
  set x := Q (X 0) with hx
  set p := Q (X 1) with hp
  -- a bracket rule with an explicit value
  have R : ∀ (f g r : Obs) (z : ℂ), f.totalDegree ≤ 3 → g.totalDegree ≤ 3 → pb f g = z • r →
      Q f * Q g - Q g * Q f = (c * z) • Q r := by
    intro f g r z hf hg e
    rw [hQ f g hf hg, e, map_smul, smul_smul]
  have E : ∀ f g r : Obs, ∀ z : ℂ, pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g = C z * r → pb f g = z • r := by
    intro f g r z e
    rw [smul_eq_C_mul]
    exact e
  have r0 : x * p - p * x = (c * 1) • (1 : A) := by
    rw [← h1]
    exact R _ _ _ _ (l1 0) (l1 1) (E _ _ _ _ (by simp [n1, n2]))
  have comm : p * x = x * p - c • (1 : A) := by
    rw [mul_one] at r0
    rw [← r0]
    abel
  have comm' : ∀ y, p * (x * y) = x * (p * y) - c • y := by
    intro y
    rw [← mul_assoc, comm, sub_mul, mul_assoc, smul_mul_assoc, one_mul]
  -- rigidity from irreducibility
  have rig : ∀ S T : A, S * x - x * S = T * x - x * T → S * p - p * S = T * p - p * T → ∃ z : ℂ, S = T + z • (1 : A) := by
    intro S T a1 a2
    obtain ⟨z, hz⟩ := hI (S - T)
      (by
        have : (S - T) * x - x * (S - T) = 0 := by
          rw [show (S - T) * x - x * (S - T) = (S * x - x * S) - (T * x - x * T) by noncomm_ring, a1, sub_self]
        exact sub_eq_zero.1 this)
      (by
        have : (S - T) * p - p * (S - T) = 0 := by
          rw [show (S - T) * p - p * (S - T) = (S * p - p * S) - (T * p - p * T) by noncomm_ring, a2, sub_self]
        exact sub_eq_zero.1 this)
    refine ⟨z, ?_⟩
    rw [← Algebra.algebraMap_eq_smul_one, ← hz]
    abel
  have scal : ∀ z w : ℂ, w ≠ 0 → (w * z) • (1 : A) = 0 → z = 0 := by
    intro z w hw e
    rcases smul_eq_zero.1 e with e | e
    · exact (mul_eq_zero.1 e).resolve_left hw
    · exact absurd e one_ne_zero
  -- the bracket table
  have t1 := R (X 0 * X 0) (X 0) 1 0 (l2 0 0) (l1 0) (E _ _ _ _ (by simp [n1, n2]))
  have t2 := R (X 0 * X 0) (X 1) (X 0) 2 (l2 0 0) (l1 1) (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have t3 := R (X 1 * X 1) (X 0) (X 1) (-2) (l2 1 1) (l1 0) (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have t4 := R (X 1 * X 1) (X 1) 1 0 (l2 1 1) (l1 1) (E _ _ _ _ (by simp [n1, n2]))
  have t5 := R (X 0 * X 1) (X 0) (X 0) (-1) (l2 0 1) (l1 0) (E _ _ _ _ (by simp [n1, n2]))
  have t6 := R (X 0 * X 1) (X 1) (X 1) 1 (l2 0 1) (l1 1) (E _ _ _ _ (by simp [n1, n2]))
  have t7 := R (X 0 * X 0) (X 0 * X 1) (X 0 * X 0) 2 (l2 0 0) (l2 0 1) (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have t8 := R (X 1 * X 1) (X 0 * X 1) (X 1 * X 1) (-2) (l2 1 1) (l2 0 1) (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have u1 := R (X 0 * X 0 * X 0) (X 0) 1 0 (d3 0 0 0) (l1 0) (E _ _ _ _ (by simp [n1, n2]))
  have u2 := R (X 0 * X 0 * X 0) (X 1) (X 0 * X 0) 3 (d3 0 0 0) (l1 1) (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have u3 := R (X 1 * X 1 * X 1) (X 0) (X 1 * X 1) (-3) (d3 1 1 1) (l1 0) (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have u4 := R (X 1 * X 1 * X 1) (X 1) 1 0 (d3 1 1 1) (l1 1) (E _ _ _ _ (by simp [n1, n2]))
  have u5 := R (X 0 * X 0 * X 0) (X 0 * X 1) (X 0 * X 0 * X 0) 3 (d3 0 0 0) (l2 0 1)
    (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have u6 := R (X 1 * X 1 * X 1) (X 0 * X 1) (X 1 * X 1 * X 1) (-3) (d3 1 1 1) (l2 0 1)
    (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have w1 := R (X 0 * X 0 * X 0) (X 1 * X 1) (X 0 * X 0 * X 1) 6 (d3 0 0 0) (l2 1 1) (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have w2 := R (X 0 * X 0) (X 1 * X 1 * X 1) (X 0 * X 1 * X 1) 6 (l2 0 0) (d3 1 1 1) (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have w3 := R (X 0 * X 0 * X 0) (X 1 * X 1 * X 1) (X 0 * X 0 * X 1 * X 1) 9 (d3 0 0 0) (d3 1 1 1)
    (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  have w4 := R (X 0 * X 0 * X 1) (X 0 * X 1 * X 1) (X 0 * X 0 * X 1 * X 1) 3 (d3 0 0 1) (d3 0 1 1)
    (E _ _ _ _ (by simp [n1, n2, C2, C3, C6, C9]; ring))
  rw [← hx] at t1 t2 t3 t5 u1 u3
  rw [← hp] at t2 t3 t4 t6 u2 u4
  -- quadratic observables
  obtain ⟨m, hm⟩ := rig (Q (X 0 * X 1)) (x * p)
    (by
      rw [t5]
      simp only [mul_assoc, comm, comm', mul_sub, mul_smul_comm, mul_one]
      module)
    (by
      rw [t6]
      simp only [mul_assoc, comm, comm', mul_sub, mul_smul_comm, mul_one]
      module)
  obtain ⟨a, ha⟩ := rig (Q (X 0 * X 0)) (x * x)
    (by
      rw [t1, mul_assoc]
      simp)
    (by
      rw [t2]
      simp only [mul_assoc, comm, comm', mul_sub, mul_smul_comm, mul_one]
      module)
  obtain ⟨b, hb⟩ := rig (Q (X 1 * X 1)) (p * p)
    (by
      rw [t3]
      simp only [mul_assoc, comm, comm', mul_sub, mul_smul_comm, mul_one]
      module)
    (by
      rw [t4, mul_assoc]
      simp)
  have a0 : a = 0 := by
    refine scal a (2 * c) (mul_ne_zero two_ne_zero hc) ?_
    rw [hm, ha] at t7
    have e : (x * x + a • (1 : A)) * (x * p + m • (1 : A)) - (x * p + m • (1 : A)) * (x * x + a • (1 : A)) =
        (2 * c) • (x * x) := by
      simp only [add_mul, mul_add, mul_assoc, comm, comm', mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        smul_smul]
      module
    rw [e] at t7
    have := sub_eq_zero.2 t7.symm
    rw [← this]
    module
  have b0 : b = 0 := by
    refine scal b (-2 * c) (mul_ne_zero (by norm_num) hc) ?_
    rw [hm, hb] at t8
    have e : (p * p + b • (1 : A)) * (x * p + m • (1 : A)) - (x * p + m • (1 : A)) * (p * p + b • (1 : A)) =
        (-2 * c) • (p * p) := by
      simp only [add_mul, mul_add, sub_mul, mul_assoc, comm, comm', mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        smul_smul]
      module
    rw [e] at t8
    have := sub_eq_zero.2 t8.symm
    rw [← this]
    module
  rw [a0, zero_smul, add_zero] at ha
  rw [b0, zero_smul, add_zero] at hb
  -- cubic observables
  obtain ⟨g, hg⟩ := rig (Q (X 0 * X 0 * X 0)) (x * x * x)
    (by
      rw [u1]
      simp [mul_assoc])
    (by
      rw [u2, ha]
      simp only [mul_assoc, comm, comm', mul_sub, mul_smul_comm, mul_one]
      module)
  obtain ⟨d, hd⟩ := rig (Q (X 1 * X 1 * X 1)) (p * p * p)
    (by
      rw [u3, hb]
      simp only [mul_assoc, comm, comm', mul_sub, mul_smul_comm, mul_one]
      module)
    (by
      rw [u4]
      simp [mul_assoc])
  have g0 : g = 0 := by
    refine scal g (3 * c) (mul_ne_zero three_ne_zero hc) ?_
    rw [hm, hg] at u5
    have e : (x * x * x + g • (1 : A)) * (x * p + m • (1 : A)) - (x * p + m • (1 : A)) * (x * x * x + g • (1 : A)) =
        (3 * c) • (x * x * x) := by
      simp only [add_mul, mul_add, mul_assoc, comm, comm', mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        smul_smul]
      module
    rw [e] at u5
    have := sub_eq_zero.2 u5.symm
    rw [← this]
    module
  have d0 : d = 0 := by
    refine scal d (-3 * c) (mul_ne_zero (by norm_num) hc) ?_
    rw [hm, hd] at u6
    have e : (p * p * p + d • (1 : A)) * (x * p + m • (1 : A)) - (x * p + m • (1 : A)) * (p * p * p + d • (1 : A)) =
        (-3 * c) • (p * p * p) := by
      simp only [add_mul, mul_add, sub_mul, mul_assoc, comm, comm', mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        smul_smul]
      module
    rw [e] at u6
    have := sub_eq_zero.2 u6.symm
    rw [← this]
    module
  rw [g0, zero_smul, add_zero] at hg
  rw [d0, zero_smul, add_zero] at hd
  rw [hg, hb] at w1
  rw [ha, hd] at w2
  rw [hg, hd] at w3
  have W := weyl c x p comm
  rw [w1, w2, w3] at W
  have e : (c * 6) • Q (X 0 * X 0 * X 1) * (c * 6) • Q (X 0 * X 1 * X 1) -
      (c * 6) • Q (X 0 * X 1 * X 1) * (c * 6) • Q (X 0 * X 0 * X 1) =
      (36 * c ^ 2) • (Q (X 0 * X 0 * X 1) * Q (X 0 * X 1 * X 1) - Q (X 0 * X 1 * X 1) * Q (X 0 * X 0 * X 1)) := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    module
  rw [e, w4] at W
  have W2 : (36 * c ^ 5) • (1 : A) = 0 := by
    rw [← W]
    module
  rcases smul_eq_zero.1 W2 with e | e
  · exact mul_ne_zero (by norm_num) (pow_ne_zero 5 hc) e
  · exact one_ne_zero e

end NoGo

theorem schr (c : ℂ) (hc : c ≠ 0) : Irred (LinearMap.mulLeft ℂ (Polynomial.X : Polynomial ℂ))
    ((-c) • (Polynomial.derivative : Module.End ℂ (Polynomial ℂ))) := by
  intro T h1 h2
  have k1 : ∀ f : Polynomial ℂ, T (Polynomial.X * f) = Polynomial.X * T f := fun f =>
    congrArg (fun L : Module.End ℂ (Polynomial ℂ) => L f) h1
  have k2 : Polynomial.derivative (T 1) = 0 := by
    have h3 := congrArg (fun L : Module.End ℂ (Polynomial ℂ) => L 1) h2
    have h4 : T ((-c) • Polynomial.derivative (1 : Polynomial ℂ)) = (-c) • Polynomial.derivative (T 1) := h3
    rw [Polynomial.derivative_one, smul_zero, map_zero] at h4
    exact (smul_eq_zero.1 h4.symm).resolve_left (neg_ne_zero.2 hc)
  obtain ⟨z, hz⟩ := Polynomial.natDegree_eq_zero.1 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero k2)
  have k3 : ∀ n : ℕ, T (Polynomial.X ^ n) = z • Polynomial.X ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, ← hz, Polynomial.smul_eq_C_mul, mul_one]
    | succ n ih => rw [pow_succ', k1, ih, mul_smul_comm]
  refine ⟨z, LinearMap.ext fun f => ?_⟩
  rw [Module.algebraMap_end_apply]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, hf, hg, smul_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, k3, smul_comm]

end OMA.P_mo_370180

open OMA.P_mo_370180 OMA.S_mo_370180 in
theorem OMA.solution : type_of% @OMA.S_mo_370180.main := by
  refine ⟨pre_dirac, pre_red, ?_, ?_⟩
  · intro A _ _ _ c hc Q hQ
    exact nogo c hc Q hQ
  · intro c hc
    refine ⟨schr c hc, ?_⟩
    rintro ⟨Q, hQ, h0, h1⟩
    refine nogo c hc Q hQ ?_
    rw [h0, h1]
    exact schr c hc
