import OMAStatements.S_mo_366837

open OMA.S_mo_366837

namespace OMA.P366837

open Filter Topology

/-! ### (1) -/

section one

variable {X : Type} [TopologicalSpace X] [T2Space X] [BaireSpace X] (f : X ≃ₜ X)

lemma cont_iter (n : ℕ) : Continuous (f^[n]) := f.continuous.iterate n

lemma bounded_open : IsOpen (boundedSet f) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨N, hN, hx⟩
  filter_upwards [hx.eventually_nhds] with y hy
  exact ⟨N, hN, hy⟩

lemma bounded_dense (hf : ∀ x, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) : Dense (boundedSet f) := by
  have hc : ∀ n : ℕ, IsClosed {x | f^[n + 1] x = x} := fun n =>
    isClosed_eq (cont_iter f _) continuous_id
  have hu : ⋃ n : ℕ, {x | f^[n + 1] x = x} = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨n, hn, hx⟩ := hf x
    refine Set.mem_iUnion.2 ⟨n - 1, ?_⟩
    show f^[n - 1 + 1] x = x
    rwa [Nat.sub_add_cancel hn]
  refine (dense_iUnion_interior_of_closed hc hu).mono ?_
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
  exact ⟨n + 1, n.succ_pos, mem_interior_iff_mem_nhds.1 hn⟩

lemma bounded_inv : f ⁻¹' boundedSet f = boundedSet f := by
  ext x
  have hcomm : ∀ (N : ℕ) y, f^[N] (f y) = f (f^[N] y) := fun N y => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  constructor
  · rintro ⟨N, hN, h⟩
    refine ⟨N, hN, ?_⟩
    filter_upwards [f.continuous.continuousAt.eventually h] with y hy
    rw [hcomm] at hy
    exact f.injective hy
  · rintro ⟨N, hN, h⟩
    refine ⟨N, hN, ?_⟩
    have h2 : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
      have := f.symm.continuous.tendsto (f x)
      rwa [f.symm_apply_apply] at this
    filter_upwards [h2.eventually h] with y hy
    have := congrArg f hy
    rwa [← hcomm, f.apply_symm_apply] at this

end one

/-! ### (2) -/

section two

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iter_zero {h : E → E} (h0 : h 0 = 0) (k : ℕ) : h^[k] 0 = 0 := Function.iterate_fixed h0 k

lemma iter_contDiff {r : WithTop ℕ∞} {h : E → E} (hh : ContDiffAt ℝ r h 0) (h0 : h 0 = 0) (k : ℕ) :
    ContDiffAt ℝ r (h^[k]) 0 := by
  induction k with
  | zero => exact contDiffAt_id
  | succ k ih =>
    rw [Function.iterate_succ']
    refine ContDiffAt.comp 0 ?_ ih
    rw [iter_zero h0]; exact hh

lemma iter_deriv {h : E → E} {L : E →L[ℝ] E} (hh : HasFDerivAt h L 0) (h0 : h 0 = 0) (k : ℕ) :
    HasFDerivAt (h^[k]) (L ^ k) 0 := by
  induction k with
  | zero => exact hasFDerivAt_id _
  | succ k ih =>
    rw [Function.iterate_succ', pow_succ']
    refine HasFDerivAt.comp 0 ?_ ih
    rw [iter_zero h0]; exact hh

/-- The average that linearizes `h`. -/
noncomputable def avg (h : E → E) (L : E →L[ℝ] E) (n : ℕ) (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (L ^ (n - k)) (h^[k] x)

lemma avg_conj (h : E → E) (L : E →L[ℝ] E) (n : ℕ) (hL : L ^ n = 1) (x : E)
    (hx : h^[n] x = x) : avg h L n (h x) = L (avg h L n x) := by
  unfold avg
  rw [map_smul, map_sum]
  congr 1
  let c : ℕ → E := fun k => (L ^ (n + 1 - k)) (h^[k] x)
  have h1 : ∑ k ∈ Finset.range n, (L ^ (n - k)) (h^[k] (h x)) =
      ∑ k ∈ Finset.range n, c (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = (L ^ (n + 1 - (k + 1))) (h^[k + 1] x)
    rw [Nat.add_sub_add_right, Function.iterate_succ_apply]
  have h2 : ∑ k ∈ Finset.range n, L ((L ^ (n - k)) (h^[k] x)) = ∑ k ∈ Finset.range n, c k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    show _ = (L ^ (n + 1 - k)) (h^[k] x)
    rw [show n + 1 - k = (n - k) + 1 by have := Finset.mem_range.1 hk; omega, pow_succ']
    rfl
  have h3 : c 0 = c n := by
    show (L ^ (n + 1 - 0)) (h^[0] x) = (L ^ (n + 1 - n)) (h^[n] x)
    rw [hx, Nat.add_sub_cancel_left, Nat.sub_zero, pow_succ, hL, one_mul, pow_one]
    rfl
  rw [h1, h2]
  have h4 := Finset.sum_range_succ' c n
  rw [Finset.sum_range_succ, h3] at h4
  exact (add_right_cancel h4).symm

lemma two [CompleteSpace E] (r : WithTop ℕ∞) (h : E → E) (n : ℕ) (hr : 1 ≤ r) (hn : 0 < n)
    (hh : ContDiffAt ℝ r h 0) (h0 : h 0 = 0) (hp : ∀ᶠ x in 𝓝 0, h^[n] x = x) :
    (fderiv ℝ h 0) ^ n = 1 ∧
      ∃ φ : OpenPartialHomeomorph E E, 0 ∈ φ.source ∧ φ 0 = 0 ∧
        ContDiffAt ℝ r φ 0 ∧ ContDiffAt ℝ r φ.symm 0 ∧
        HasFDerivAt φ (ContinuousLinearMap.id ℝ E) 0 ∧
        ∀ᶠ x in 𝓝 0, φ (h x) = fderiv ℝ h 0 (φ x) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact absurd hr (by simp)
  set L := fderiv ℝ h 0 with hLdef
  have hd : HasFDerivAt h L 0 := (hh.differentiableAt hr0).hasFDerivAt
  have hL : L ^ n = 1 := by
    have h1 := iter_deriv hd h0 n
    have h2 : HasFDerivAt (h^[n]) (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : E)).congr_of_eventuallyEq hp
    exact h1.unique h2
  refine ⟨hL, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : ContDiffAt ℝ r (avg h L n) 0 := by
    unfold avg
    refine ContDiffAt.const_smul _ (ContDiffAt.sum fun k _ => ?_)
    exact (L ^ (n - k)).contDiff.contDiffAt.comp 0 (iter_contDiff hh h0 k)
  have hD : HasFDerivAt (avg h L n) (ContinuousLinearMap.id ℝ E) 0 := by
    have h1 : HasFDerivAt (avg h L n)
        ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (L ^ (n - k)).comp (L ^ k)) 0 := by
      unfold avg
      refine HasFDerivAt.const_smul (HasFDerivAt.fun_sum fun k _ => ?_) _
      exact (L ^ (n - k)).hasFDerivAt.comp 0 (iter_deriv hd h0 k)
    have h2 : (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (L ^ (n - k)).comp (L ^ k) =
        ContinuousLinearMap.id ℝ E := by
      have : ∀ k ∈ Finset.range n, (L ^ (n - k)).comp (L ^ k) = ContinuousLinearMap.id ℝ E := by
        intro k hk
        show L ^ (n - k) * L ^ k = 1
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hk).le, hL]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rwa [h2] at h1
  have hD' : HasFDerivAt (avg h L n) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 :=
    hD
  let φ := hc.toOpenPartialHomeomorph (avg h L n) hD' hr0
  have hφ : (φ : E → E) = avg h L n := hc.toOpenPartialHomeomorph_coe hD' hr0
  have hmem : (0 : E) ∈ φ.source := hc.mem_toOpenPartialHomeomorph_source hD' hr0
  have hφ0 : φ 0 = 0 := by
    rw [hφ]
    unfold avg
    rw [Finset.sum_eq_zero, smul_zero]
    intro k _
    rw [iter_zero h0, map_zero]
  refine ⟨φ, hmem, hφ0, by rw [hφ]; exact hc, ?_, by rw [hφ]; exact hD, ?_⟩
  · have ht : (0 : E) ∈ φ.target := by rw [← hφ0]; exact φ.map_source hmem
    have hs : φ.symm 0 = 0 := by
      conv_lhs => rw [← hφ0]
      exact φ.left_inv hmem
    refine φ.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ E) ht ?_ ?_
    · rw [hs, hφ]; exact hD'
    · rw [hs, hφ]; exact hc
  · filter_upwards [hp] with x hx
    rw [hφ]
    exact avg_conj h L n hL x hx

end two

/-! ### (3) -/

section three

lemma rot_mul (z w : ℂ) : rot z * rot w = rot (z * w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma rot_one : rot 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot]

lemma rot_pow (z : ℂ) (n : ℕ) : rot z ^ n = rot (z ^ n) := by
  induction n with
  | zero => simp [rot_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, rot_mul]

lemma rot_inj {z w : ℂ} (h : rot z = rot w) : z = w := by
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 0
  simp [rot] at h0 h1
  exact Complex.ext h0 h1

lemma pow_of_conj {L Q : Matrix (Fin 2) (Fin 2) ℝ} {z : ℂ} {n : ℕ} (hQ : Q.det ≠ 0)
    (hL : L ^ n = 1) (h : L * Q = Q * rot z) : z ^ n = 1 := by
  have h1 : ∀ k : ℕ, L ^ k * Q = Q * rot z ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
        ← pow_succ]
  have h2 := h1 n
  rw [hL, Matrix.one_mul, rot_pow] at h2
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.2 hQ
  have h3 : rot (z ^ n) = 1 := by
    calc rot (z ^ n) = Q⁻¹ * (Q * rot (z ^ n)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 1 := by rw [← h2, Matrix.nonsing_inv_mul _ hu]
  exact rot_inj (h3.trans rot_one.symm)

lemma three (L : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (hn : 0 < n) (hL : L ^ n = 1) (hd : 0 < L.det) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ), Q.det ≠ 0 ∧ z ^ n = 1 ∧ L * Q = Q * rot z := by
  have hdet : L.det = 1 := by
    have : L.det ^ n = 1 := by rw [← Matrix.det_pow, hL, Matrix.det_one]
    exact (pow_eq_one_iff_of_nonneg hd.le hn.ne').1 this
  suffices h : ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ), Q.det ≠ 0 ∧ L * Q = Q * rot z by
    obtain ⟨Q, z, hQ, h⟩ := h
    exact ⟨Q, z, hQ, pow_of_conj hQ hL h, h⟩
  obtain ⟨p, q, r, w, rfl⟩ : ∃ p q r w, L = !![p, q; r, w] :=
    ⟨L 0 0, L 0 1, L 1 0, L 1 1, Matrix.eta_fin_two L⟩
  rw [Matrix.det_fin_two_of] at hdet
  by_cases ht : (p + w) ^ 2 < 4
  · have hr : r ≠ 0 := by
      rintro rfl
      nlinarith [sq_nonneg (p - w)]
    set s := Real.sqrt (1 - (p + w) ^ 2 / 4) with hs
    have hpos : 0 < 1 - (p + w) ^ 2 / 4 := by linarith
    have hs2 : s ^ 2 = 1 - (p + w) ^ 2 / 4 := Real.sq_sqrt hpos.le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine ⟨!![s, (p - w) / 2; 0, r], ⟨(p + w) / 2, s⟩, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simp [hs0, hr]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
  · set t := p + w with htd
    have h4 : 0 ≤ t ^ 2 - 4 := by linarith [not_lt.1 ht]
    set μ := (t + Real.sqrt (t ^ 2 - 4)) / 2 with hμ
    have hroot : μ ^ 2 - t * μ + 1 = 0 := by
      have := Real.sq_sqrt h4
      rw [hμ]; nlinarith
    have hsing : (!![p, q; r, w] - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
      rw [Matrix.det_fin_two]
      simp
      rw [htd] at hroot
      linarith
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hsing
    have hv' : (!![p, q; r, w]).mulVec v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      exact hv
    have hpow : ∀ k : ℕ, (!![p, q; r, w] ^ k).mulVec v = μ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul, ih, smul_smul, pow_succ,
          mul_comm]
    have hμn : μ ^ n = 1 := by
      have := hpow n
      rw [hL, Matrix.one_mulVec] at this
      have h1 : (μ ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
      rcases smul_eq_zero.1 h1 with h | h
      · linarith
      · exact absurd h hv0
    have hμ2 : μ ^ 2 = 1 := by
      have h1 : |μ| ^ n = 1 := by rw [← abs_pow, hμn, abs_one]
      have h2 := (pow_eq_one_iff_of_nonneg (abs_nonneg μ) hn.ne').1 h1
      rw [← sq_abs, h2, one_pow]
    have htμ : t = 2 * μ := by
      have : t * μ = 2 := by linarith
      calc t = t * μ ^ 2 := by rw [hμ2, mul_one]
        _ = (t * μ) * μ := by ring
        _ = 2 * μ := by rw [this]
    set N : Matrix (Fin 2) (Fin 2) ℝ := !![p - μ, q; r, w - μ] with hN
    have hLN : !![p, q; r, w] = μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hN]
    have hNN : N * N = 0 := by
      have e1 : p + w = 2 * μ := by rw [← htμ]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [hN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.zero_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · linear_combination hμ2 - hdet + p * e1
      · linear_combination q * e1
      · linear_combination r * e1
      · linear_combination hμ2 - hdet + w * e1
    have hform : ∀ k : ℕ, (!![p, q; r, w]) ^ k =
        μ ^ k • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + ((k : ℝ) * μ) • N) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, hLN]
        simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, hNN, smul_zero, add_zero, smul_add, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        linear_combination (-(μ ^ k * N i j)) * hμ2
    have hN0 : N = 0 := by
      have := hform n
      rw [hL, hμn, one_smul] at this
      have h1 : ((n : ℝ) * μ) • N = 0 := by
        have := this.symm
        rwa [add_eq_left] at this
      rcases smul_eq_zero.1 h1 with h | h
      · exfalso
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        rcases mul_eq_zero.1 h with h | h
        · exact hn' h
        · rw [h] at hμ2; norm_num at hμ2
      · exact h
    refine ⟨1, (μ : ℂ), by simp, ?_⟩
    rw [hLN, hN0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]

end three

/-! ### (4) -/

lemma mono_id {g : ℝ → ℝ} (hg : StrictMono g) {x : ℝ} {n : ℕ} (hn : 0 < n) (h : g^[n] x = x) :
    g x = x := by
  rcases lt_trichotomy (g x) x with h1 | h1 | h1
  · have := hg.strictAnti_iterate_of_map_lt h1 hn
    simp only [Function.iterate_zero, id] at this
    exact absurd h this.ne
  · exact h1
  · have := hg.strictMono_iterate_of_lt_map h1 hn
    simp only [Function.iterate_zero, id] at this
    exact absurd h this.ne'

lemma four (f : ℝ ≃ₜ ℝ) (hf : ∀ x, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) (x : ℝ) : f (f x) = x := by
  have hm : StrictMono (fun x => f (f x)) := by
    rcases f.continuous.strictMono_of_inj f.injective with h | h
    · exact h.comp h
    · exact h.comp h
  obtain ⟨n, hn, hx⟩ := hf x
  refine mono_id hm hn ?_
  have h1 : (fun x => f (f x)) = f^[2] := rfl
  rw [h1, ← Function.iterate_mul, mul_comm, Function.iterate_mul]
  exact Function.iterate_fixed hx 2

end OMA.P366837

open OMA.P366837 in
theorem OMA.solution : type_of% @OMA.S_mo_366837.main := by
  refine ⟨fun X _ _ _ f hf => ⟨bounded_open f, bounded_dense f hf, bounded_inv f⟩, ?_,
    three, four⟩
  intro E _ _ _ r h n hr hn hh h0 hp
  exact two r h n hr hn hh h0 hp
