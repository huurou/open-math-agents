import OMAReductions.R_mo_478297_R1

/-!
# Proof of mo-478297.R1.H1 (Kaplansky derivation-norm preservation on `Type`)

Given a complex Hilbert space `K : Type`, a unital star-subalgebra `M` of `K →L[ℂ] K`,
an operator `T : K →L[ℂ] K`, and unit vectors `ξ, η : K` such that `⟪X ξ, η⟫_ℂ = 0` for all
`X ∈ M'`, we prove
`‖⟪T ξ, η⟫_ℂ‖ ≤ sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}`.

The proof is completely elementary and avoids continuous functional calculus and Hahn-Banach:
1. Let `Q ∈ M''` be the orthogonal projection onto `closure (span (M' ξ))`; then `Q = Q*`,
   `Q ξ = ξ`, and `Q η = 0`.
2. A finite-tuple von Neumann bicommutant argument on `PiLp 2 (Fin n → K)` shows that `M`
   strongly approximates `Q` on any finite tuple of vectors.
3. Closest-point projection onto the closed real subspace `{diagOp 2 A (ξ, η) | A ∈ M_sa}`
   combined with 4-tuple bicommutant approximation on `(ξ, η, z₀, z₁)` shows that self-adjoint
   elements `A ∈ M_sa` strongly approximate `Q` at `(ξ, η)`.
4. For any `A ∈ M_sa`, setting `R = 1 + ‖A‖^2` and `B = R⁻¹ • ((R - 1) • 1 - A^2) ∈ M_sa`
   gives `‖B‖ ≤ (R - 1) / R < 1`, so the Neumann series `S = ∑' k, R⁻¹ • B^k` satisfies
   `(1 + A^2) * S = 1`, `A * S = S * A`, and `fA = 2 • (A * S)` is a contraction with
   `‖fA ξ - ξ‖ ≤ 2 ‖A ξ - ξ‖` and `‖fA η‖ ≤ 2 ‖A η‖`.
5. Truncating the Neumann series and rescaling produces self-adjoint contractions `Y ∈ M`
   with `Y ξ → ξ` and `Y η → 0`, yielding `⟪(T * Y - Y * T) ξ, η⟫_ℂ → ⟪T ξ, η⟫_ℂ`.
-/

namespace OMA.P_mo_478297_R1_H1

open scoped InnerProductSpace
open Complex ContinuousLinearMap Filter Topology

noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Part 1: Commutant closure properties and separating projection `Q ∈ M''` -/

omit [CompleteSpace K] in
private lemma one_mem_centralizer (S : Set (K →L[ℂ] K)) : (1 : K →L[ℂ] K) ∈ Set.centralizer S := by
  intro Y _
  simp

omit [CompleteSpace K] in
private lemma mul_mem_centralizer {S : Set (K →L[ℂ] K)} {X Z : K →L[ℂ] K}
    (hX : X ∈ Set.centralizer S) (hZ : Z ∈ Set.centralizer S) :
    X * Z ∈ Set.centralizer S := by
  intro Y hY
  calc
    Y * (X * Z) = (Y * X) * Z := (mul_assoc _ _ _).symm
    _ = (X * Y) * Z := by rw [hX Y hY]
    _ = X * (Y * Z) := mul_assoc _ _ _
    _ = X * (Z * Y) := by rw [hZ Y hY]
    _ = (X * Z) * Y := (mul_assoc _ _ _).symm

private lemma star_mem_centralizer_starSubalgebra (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {X : K →L[ℂ] K} (hX : X ∈ Set.centralizer (M : Set (K →L[ℂ] K))) :
    star X ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
  intro Y hY
  have h1 : star Y * X = X * star Y := hX (star Y) (star_mem hY)
  have h2 := congrArg star h1
  simpa [star_mul, star_star] using h2.symm

private lemma isSelfAdjoint_inner {A : K →L[ℂ] K} (hA : IsSelfAdjoint A) (x y : K) :
    ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
  have := adjoint_inner_right A x y
  rw [show ContinuousLinearMap.adjoint A = A from hA] at this
  exact this.symm

private lemma isSelfAdjoint_starProjection_sub (V : Submodule ℂ K) [V.HasOrthogonalProjection] :
    IsSelfAdjoint V.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right V x y

private lemma exists_bicommutant_proj
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (ξ η : K)
    (hann : ∀ X ∈ Set.centralizer (M : Set (K →L[ℂ] K)), ⟪X ξ, η⟫_ℂ = 0) :
    ∃ Q : K →L[ℂ] K,
      IsSelfAdjoint Q ∧
      Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) ∧
      Q ξ = ξ ∧ Q η = 0 := by
  let M' : Set (K →L[ℂ] K) := Set.centralizer (M : Set (K →L[ℂ] K))
  let L_gen : Set K := {w | ∃ X ∈ M', w = X ξ}
  let V : Submodule ℂ K := (Submodule.span ℂ L_gen).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : V.HasOrthogonalProjection := inferInstance
  let Q : K →L[ℂ] K := V.starProjection
  have hQ_sa : IsSelfAdjoint Q := isSelfAdjoint_starProjection_sub V
  have hξ_mem : ξ ∈ V :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, one_mem_centralizer _, by simp⟩)
  have hQξ : Q ξ = ξ := Submodule.starProjection_eq_self_iff.mpr hξ_mem
  have hη_orth : η ∈ Vᗮ := by
    intro w hw
    have hcl : IsClosed {z : K | ⟪z, η⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set K) ⊆ {z : K | ⟪z, η⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, η⟫_ℂ = 0 at ha
          change ⟪b, η⟫_ℂ = 0 at hb
          change ⟪a + b, η⟫_ℂ = 0
          rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, η⟫_ℂ = 0 at ha
          change ⟪c • a, η⟫_ℂ = 0
          rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      exact hann X hX
    have hmem := closure_mono hspan hw
    rw [hcl.closure_eq] at hmem
    exact hmem
  have hQη : Q η = 0 := V.starProjection_apply_eq_zero_iff.mpr hη_orth
  have hV_inv : ∀ X ∈ M', ∀ z ∈ V, X z ∈ V := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set K) ⊆ X ⁻¹' (V : Set K) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact V.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact V.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show X (Y ξ) ∈ V
      change (X * Y) ξ ∈ V
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨X * Y, mul_mem_centralizer hX hY, rfl⟩)
    have hcl : IsClosed (X ⁻¹' (V : Set K)) :=
      (Submodule.isClosed_topologicalClosure _).preimage X.continuous
    have hmem := closure_mono hpre hz
    rw [hcl.closure_eq] at hmem
    exact hmem
  have hQ_bicomm : Q ∈ Set.centralizer M' := by
    intro X hX
    have hV_orth_inv : ∀ z ∈ Vᗮ, X z ∈ Vᗮ := by
      intro z hz w hw
      have hXw : (star X) w ∈ V := hV_inv (star X) (star_mem_centralizer_starSubalgebra M hX) w hw
      calc
        ⟪w, X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint X w, z⟫_ℂ := (adjoint_inner_left X z w).symm
        _ = ⟪(star X) w, z⟫_ℂ := rfl
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro x
    set p := Q x
    set q := x - p
    have hp : p ∈ V := Submodule.starProjection_apply_mem V x
    have hq : q ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hx : x = p + q := (add_sub_cancel p x).symm
    have hQp : Q p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQq : Q q = 0 := V.starProjection_apply_eq_zero_iff.mpr hq
    have hQXp : Q (X p) = X p := Submodule.starProjection_eq_self_iff.mpr (hV_inv X hX p hp)
    have hQXq : Q (X q) = 0 := V.starProjection_apply_eq_zero_iff.mpr (hV_orth_inv q hq)
    change X (Q x) = Q (X x)
    rw [hx, map_add, hQp, hQq, add_zero, map_add, map_add, hQXp, hQXq, add_zero]
  exact ⟨Q, hQ_sa, hQ_bicomm, hQξ, hQη⟩

/-! ### Part 2: Finite-tuple von Neumann bicommutant approximation -/

private def diagOp (n : ℕ) (X : K →L[ℂ] K) :
    PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 (fun i => X (w i))
      map_add' := fun w₁ w₂ => by ext i; simp
      map_smul' := fun c w => by ext i; simp }
    ‖X‖
    (fun w => by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n => X (w i))‖ ^ 2 ≤ (‖X‖ * ‖w‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hle := X.le_opNorm (w i)
        rw [← mul_pow]
        exact sq_le_sq'
          (by linarith [norm_nonneg (X (w i)), mul_nonneg (norm_nonneg X) (norm_nonneg (w i))]) hle
      have hnn1 : 0 ≤ ‖WithLp.toLp 2 (fun i : Fin n => X (w i))‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖X‖ * ‖w‖ := mul_nonneg (norm_nonneg X) (norm_nonneg w)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith)

omit [CompleteSpace K] in
private lemma diagOp_apply (n : ℕ) (X : K →L[ℂ] K) (w : PiLp 2 (fun _ : Fin n => K)) (i : Fin n) :
    diagOp n X w i = X (w i) := rfl

private lemma diagOp_adjoint (n : ℕ) (X : K →L[ℂ] K) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

omit [CompleteSpace K] in
private lemma diagOp_mul (n : ℕ) (X Y : K →L[ℂ] K) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

omit [CompleteSpace K] in
private lemma diagOp_one (n : ℕ) : diagOp n (1 : K →L[ℂ] K) = 1 := by
  ext w i; rfl

omit [InnerProductSpace ℂ K] [CompleteSpace K] in
private lemma pilp_finset_sum_apply {ι : Type*} [DecidableEq ι] {n : ℕ}
    (s : Finset ι) (f : ι → PiLp 2 (fun _ : Fin n => K)) (i : Fin n) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma bicommutant_tuple_approx
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K}
    (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    (n : ℕ) (v : Fin n → K) :
    ∀ ε : ℝ, 0 < ε → ∃ B ∈ M, ∀ i : Fin n, ‖B (v i) - Q (v i)‖ < ε := by
  let u : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 v
  let W_pre : Submodule ℂ (PiLp 2 (fun _ : Fin n => K)) :=
    { carrier := {w | ∃ B ∈ M, w = diagOp n B u}
      add_mem' := by
        rintro _ _ ⟨B₁, hB₁, rfl⟩ ⟨B₂, hB₂, rfl⟩
        exact ⟨B₁ + B₂, M.add_mem hB₁ hB₂, by ext i; simp [diagOp_apply]⟩
      zero_mem' := ⟨0, M.zero_mem, by ext i; simp [diagOp_apply]⟩
      smul_mem' := by
        rintro c _ ⟨B, hB, rfl⟩
        exact ⟨c • B, M.smul_mem hB c, by ext i; simp [diagOp_apply]⟩ }
  let W : Submodule ℂ (PiLp 2 (fun _ : Fin n => K)) := W_pre.topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : W.HasOrthogonalProjection := inferInstance
  let P : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) := W.starProjection
  have hu_mem : u ∈ W := Submodule.le_topologicalClosure _ ⟨1, M.one_mem, by simp [diagOp_one]⟩
  have hPu : P u = u := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hW_inv : ∀ B ∈ M, ∀ z ∈ W, diagOp n B z ∈ W := by
    intro B hB z hz
    have hpre : (W_pre : Set _) ⊆ (diagOp n B) ⁻¹' (W : Set _) := by
      rintro _ ⟨A, hA, rfl⟩
      show diagOp n B (diagOp n A u) ∈ W
      have hmul : diagOp n B (diagOp n A u) = diagOp n (B * A) u := by rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ ⟨B * A, M.mul_mem hB hA, rfl⟩
    have hcl : IsClosed ((diagOp n B) ⁻¹' (W : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n B).continuous
    have hmem := closure_mono hpre hz
    rw [hcl.closure_eq] at hmem
    exact hmem
  have hP_comm : ∀ B ∈ M, P * diagOp n B = diagOp n B * P := by
    intro B hB
    have hW_orth_inv : ∀ z ∈ Wᗮ, diagOp n B z ∈ Wᗮ := by
      intro z hz w hw
      have hBw : diagOp n (star B) w ∈ W := hW_inv (star B) (star_mem hB) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n B) w = diagOp n (star B) w := by
        rw [diagOp_adjoint]; rfl
      calc
        ⟪w, diagOp n B z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n B) w, z⟫_ℂ :=
          (adjoint_inner_left _ z w).symm
        _ = ⟪diagOp n (star B) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hBw
    apply ContinuousLinearMap.ext
    intro w
    set p := P w
    set q := w - p
    have hp : p ∈ W := Submodule.starProjection_apply_mem W w
    have hq : q ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hPp : P p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hPq : P q = 0 := W.starProjection_apply_eq_zero_iff.mpr hq
    have hPBp : P (diagOp n B p) = diagOp n B p :=
      Submodule.starProjection_eq_self_iff.mpr (hW_inv B hB p hp)
    have hPBq : P (diagOp n B q) = 0 := W.starProjection_apply_eq_zero_iff.mpr (hW_orth_inv q hq)
    change P (diagOp n B w) = diagOp n B (P w)
    rw [hw, map_add, map_add, map_add, hPBp, hPBq, add_zero, hPp, hPq, add_zero]
  let incl : Fin n → (K →L[ℂ] PiLp 2 (fun _ : Fin n => K)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => K) →L[ℂ] K) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _)
            (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Pmat : Fin n → Fin n → (K →L[ℂ] K) := fun i j => (proj i).comp (P.comp (incl j))
  have hdiag_incl : ∀ (X : K →L[ℂ] K) (j : Fin n) (x : K),
      diagOp n X (incl j x) = incl j (X x) := by
    intro X j x
    ext i
    simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Pi.single_apply]
    split_ifs with hij
    · subst hij; rfl
    · simp
  have hPmat_comm : ∀ i j : Fin n, Pmat i j ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    intro i j B hB
    apply ContinuousLinearMap.ext
    intro x
    change B (P (incl j x) i) = P (incl j (B x)) i
    have h1 : P (diagOp n B (incl j x)) = diagOp n B (P (incl j x)) :=
      congrArg (fun L => L (incl j x)) (hP_comm B hB)
    have h2 : P (incl j (B x)) = diagOp n B (P (incl j x)) := by
      rw [← hdiag_incl B j x]; exact h1
    exact (congrArg (fun w : PiLp 2 (fun _ : Fin n => K) => w i) h2).symm
  have hdecomp : ∀ w : PiLp 2 (fun _ : Fin n => K), w = ∑ j : Fin n, incl j (w j) := by
    intro w
    ext i
    rw [pilp_finset_sum_apply]
    have hterm : ∀ j : Fin n, (incl j (w j)) i = if i = j then w j else 0 := fun j => by
      change (Pi.single (M := fun _ => K) j (w j)) i = _
      simp [Pi.single_apply]
    simp_rw [hterm]
    simp
  have hP_entry : ∀ (w : PiLp 2 (fun _ : Fin n => K)) (i : Fin n),
      P w i = ∑ j : Fin n, Pmat i j (w j) := by
    intro w i
    conv_lhs => rw [hdecomp w]
    rw [map_sum, pilp_finset_sum_apply]
    rfl
  have hP_Q : P (diagOp n Q u) = diagOp n Q u := by
    ext i
    rw [hP_entry (diagOp n Q u) i]
    have hterm : ∀ j : Fin n, Pmat i j (diagOp n Q u j) = Q (Pmat i j (u j)) := by
      intro j
      change (Pmat i j * Q) (u j) = (Q * Pmat i j) (u j)
      rw [hQ (Pmat i j) (hPmat_comm i j)]
    simp_rw [hterm]
    rw [← map_sum, ← hP_entry u i, hPu]
    rfl
  have hQu_mem : diagOp n Q u ∈ W := Submodule.starProjection_eq_self_iff.mp hP_Q
  intro ε hε
  have hcl : diagOp n Q u ∈ closure (W_pre : Set (PiLp 2 (fun _ : Fin n => K))) := hQu_mem
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨w, ⟨B, hB, rfl⟩, hdist⟩ := hcl ε hε
  refine ⟨B, hB, fun i => ?_⟩
  have hcoord : ‖B (v i) - Q (v i)‖ ≤ ‖diagOp n Q u - diagOp n B u‖ := by
    have hsq : ‖B (v i) - Q (v i)‖ ^ 2 ≤ ‖diagOp n Q u - diagOp n B u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ‖B (v i) - Q (v i)‖ ^ 2 = ‖(diagOp n Q u - diagOp n B u) i‖ ^ 2 := by
        change ‖B (v i) - Q (v i)‖ ^ 2 = ‖Q (v i) - B (v i)‖ ^ 2
        rw [norm_sub_rev]
      rw [hterm]
      exact Finset.single_le_sum (f := fun k => ‖(diagOp n Q u - diagOp n B u) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [norm_nonneg (B (v i) - Q (v i)), norm_nonneg (diagOp n Q u - diagOp n B u)]
  rw [dist_eq_norm] at hdist
  linarith

/-! ### Part 3: Self-adjoint strong approximation at `(ξ, η)` -/

private lemma exists_closest_point_complex
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Set E} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hS_mid : ∀ x ∈ S, ∀ y ∈ S, ((1 / 2 : ℝ) : ℂ) • (x + y) ∈ S)
    (q : E) :
    ∃ w ∈ S, ∀ y ∈ S, ‖q - w‖ ≤ ‖q - y‖ := by
  let D : Set ℝ := (fun y : E => ‖q - y‖) '' S
  have hD_ne : D.Nonempty := hS_ne.image _
  have hD_bdd : BddBelow D := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _⟩
  let d : ℝ := sInf D
  have hd_le : ∀ y ∈ S, d ≤ ‖q - y‖ := fun y hy => csInf_le hD_bdd ⟨y, hy, rfl⟩
  have hd_nn : 0 ≤ d := le_csInf hD_ne (by rintro _ ⟨y, _, rfl⟩; exact norm_nonneg _)
  have hex_seq : ∀ n : ℕ, ∃ y ∈ S, ‖q - y‖ < d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : d < d + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨y, hyS, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hD_ne hlt
    exact ⟨y, hyS, hr⟩
  choose seq hseq_mem hseq_lt using hex_seq
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 * d + 4) / ε ^ 2)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hmid : ((1 / 2 : ℝ) : ℂ) • (seq m + seq n) ∈ S := hS_mid _ (hseq_mem m) _ (hseq_mem n)
    have hmid_ge : d ≤ ‖q - ((1 / 2 : ℝ) : ℂ) • (seq m + seq n)‖ := hd_le _ hmid
    have hpar := parallelogram_law_with_norm ℂ (q - seq m) (q - seq n)
    have hadd_eq : (q - seq m) + (q - seq n) = (2 : ℂ) • (q - ((1 / 2 : ℝ) : ℂ) • (seq m + seq n)) := by
      rw [smul_sub, smul_smul]
      have h21 : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
      have h2q : (2 : ℂ) • q = q + q := by rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      rw [h21, one_smul, h2q]
      abel
    have hsub_eq : (q - seq m) - (q - seq n) = seq n - seq m := by abel
    have hnorm_add : ‖(q - seq m) + (q - seq n)‖ = 2 * ‖q - ((1 / 2 : ℝ) : ℂ) • (seq m + seq n)‖ := by
      rw [hadd_eq, norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hnorm_sub : ‖(q - seq m) - (q - seq n)‖ = ‖seq m - seq n‖ := by
      rw [hsub_eq, norm_sub_rev]
    rw [hnorm_add, hnorm_sub] at hpar
    have hinv_m : 1 / ((m : ℝ) + 1) < ε ^ 2 / (8 * d + 4) := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hden : 0 < 8 * d + 4 := by positivity
      rw [div_lt_div_iff₀ hm1 hden]
      have hNm : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hlt' : (8 * d + 4) / ε ^ 2 < (m : ℝ) + 1 := by linarith
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hlt'
      linarith
    have hinv_n : 1 / ((n : ℝ) + 1) < ε ^ 2 / (8 * d + 4) := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hden : 0 < 8 * d + 4 := by positivity
      rw [div_lt_div_iff₀ hn1 hden]
      have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt' : (8 * d + 4) / ε ^ 2 < (n : ℝ) + 1 := by linarith
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hlt'
      linarith
    have hm_le1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hn_le1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hqm : ‖q - seq m‖ ^ 2 < (d + 1 / ((m : ℝ) + 1)) ^ 2 := by
      have hlt := hseq_lt m
      nlinarith [norm_nonneg (q - seq m)]
    have hqn : ‖q - seq n‖ ^ 2 < (d + 1 / ((n : ℝ) + 1)) ^ 2 := by
      have hlt := hseq_lt n
      nlinarith [norm_nonneg (q - seq n)]
    have hmid_sq : 4 * d ^ 2 ≤ (2 * ‖q - ((1 / 2 : ℝ) : ℂ) • (seq m + seq n)‖) ^ 2 := by
      nlinarith [norm_nonneg (q - ((1 / 2 : ℝ) : ℂ) • (seq m + seq n))]
    have hbound_m : (d + 1 / ((m : ℝ) + 1)) ^ 2 - d ^ 2 ≤ (2 * d + 1) * (1 / ((m : ℝ) + 1)) := by
      have hpos : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      nlinarith
    have hbound_n : (d + 1 / ((n : ℝ) + 1)) ^ 2 - d ^ 2 ≤ (2 * d + 1) * (1 / ((n : ℝ) + 1)) := by
      have hpos : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    have hprod : (2 * d + 1) * (ε ^ 2 / (8 * d + 4)) = ε ^ 2 / 4 := by
      have hden : (8 * d + 4 : ℝ) ≠ 0 := by positivity
      field_simp [hden]; ring
    have hsq_lt : ‖seq m - seq n‖ ^ 2 < ε ^ 2 := by
      have h1 : (2 * d + 1) * (1 / ((m : ℝ) + 1)) < ε ^ 2 / 4 := by
        rw [← hprod]; exact mul_lt_mul_of_pos_left hinv_m (by positivity)
      have h2 : (2 * d + 1) * (1 / ((n : ℝ) + 1)) < ε ^ 2 / 4 := by
        rw [← hprod]; exact mul_lt_mul_of_pos_left hinv_n (by positivity)
      nlinarith [hpar, hqm, hqn, hmid_sq, hbound_m, hbound_n]
    nlinarith [norm_nonneg (seq m - seq n)]
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hwS : w ∈ S := hS_closed.mem_of_tendsto hw_tend (Eventually.of_forall hseq_mem)
  refine ⟨w, hwS, fun y hy => ?_⟩
  have hnorm_tend : Tendsto (fun n => ‖q - seq n‖) atTop (nhds ‖q - w‖) :=
    (continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp hw_tend
  have htop_tend : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ) + 1)) atTop (nhds d) := by
    simpa using (tendsto_const_nhds (x := d)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hle_d : ‖q - w‖ ≤ d :=
    le_of_tendsto_of_tendsto hnorm_tend htop_tend (Eventually.of_forall fun n => (hseq_lt n).le)
  exact hle_d.trans (hd_le y hy)

private lemma real_orth_of_closest_point
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Set E} (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hS_rsmul : ∀ (r : ℝ), ∀ x ∈ S, ((r : ℂ) • x) ∈ S)
    {q w : E} (hwS : w ∈ S)
    (hmin : ∀ y ∈ S, ‖q - w‖ ≤ ‖q - y‖) :
    ∀ c ∈ S, (⟪q - w, c⟫_ℂ).re = 0 := by
  have hexp : ∀ (z c : E) (t : ℝ),
      ‖z - (t : ℂ) • c‖ ^ 2 = ‖z‖ ^ 2 - 2 * t * (⟪z, c⟫_ℂ).re + t ^ 2 * ‖c‖ ^ 2 := by
    intro z c t
    have h1 : (‖z - (t : ℂ) • c‖ ^ 2 : ℝ) = (⟪z - (t : ℂ) • c, z - (t : ℂ) • c⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖z - (t : ℂ) • c‖ ^ 2 = (((‖z - (t : ℂ) • c‖ : ℝ) : ℂ) ^ 2).re
      norm_cast
    have h2 : (‖z‖ ^ 2 : ℝ) = (⟪z, z⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖z‖ ^ 2 = (((‖z‖ : ℝ) : ℂ) ^ 2).re
      norm_cast
    have h3 : (‖c‖ ^ 2 : ℝ) = (⟪c, c⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖c‖ ^ 2 = (((‖c‖ : ℝ) : ℂ) ^ 2).re
      norm_cast
    rw [h1, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hsym : (⟪c, z⟫_ℂ).re = (⟪z, c⟫_ℂ).re := by
      rw [← inner_conj_symm z c, Complex.conj_re]
    rw [hsym, ← h2, ← h3]
    ring
  intro c hc
  have hquad : ∀ t : ℝ, 0 ≤ -2 * t * (⟪q - w, c⟫_ℂ).re + t ^ 2 * ‖c‖ ^ 2 := by
    intro t
    have hwc : w + (t : ℂ) • c ∈ S := hS_add w hwS _ (hS_rsmul t c hc)
    have hle : ‖q - w‖ ≤ ‖q - (w + (t : ℂ) • c)‖ := hmin _ hwc
    have hrew : q - (w + (t : ℂ) • c) = (q - w) - (t : ℂ) • c := by abel
    rw [hrew] at hle
    have hsq : ‖q - w‖ ^ 2 ≤ ‖(q - w) - (t : ℂ) • c‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (q - w), norm_nonneg ((q - w) - (t : ℂ) • c)]) hle
    rw [hexp (q - w) c t] at hsq
    linarith
  by_contra hne
  let t : ℝ := (⟪q - w, c⟫_ℂ).re / (‖c‖ ^ 2 + 1)
  have hden : 0 < ‖c‖ ^ 2 + 1 := by positivity
  have hlt := hquad t
  have hcalc : -2 * t * (⟪q - w, c⟫_ℂ).re + t ^ 2 * ‖c‖ ^ 2 =
      -(((⟪q - w, c⟫_ℂ).re ^ 2 * (‖c‖ ^ 2 + 2)) / (‖c‖ ^ 2 + 1) ^ 2) := by
    dsimp only [t]
    field_simp [hden.ne']
    ring
  rw [hcalc] at hlt
  have hpos : 0 < (⟪q - w, c⟫_ℂ).re ^ 2 * (‖c‖ ^ 2 + 2) :=
    mul_pos (sq_pos_of_ne_zero hne) (by positivity)
  have hdiv : 0 < ((⟪q - w, c⟫_ℂ).re ^ 2 * (‖c‖ ^ 2 + 2)) / (‖c‖ ^ 2 + 1) ^ 2 :=
    div_pos hpos (sq_pos_of_pos hden)
  linarith

private lemma selfAdjoint_pair_approx
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K}
    (hQ_sa : IsSelfAdjoint Q)
    (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    (ξ η : K) :
    ∀ δ : ℝ, 0 < δ →
      ∃ A ∈ M, IsSelfAdjoint A ∧ ‖A ξ - Q ξ‖ < δ ∧ ‖A η - Q η‖ < δ := by
  let u : PiLp 2 (fun _ : Fin 2 => K) := WithLp.toLp 2 ![ξ, η]
  let q : PiLp 2 (fun _ : Fin 2 => K) := diagOp 2 Q u
  let S0 : Set (PiLp 2 (fun _ : Fin 2 => K)) := {w | ∃ A ∈ M, IsSelfAdjoint A ∧ w = diagOp 2 A u}
  let S : Set (PiLp 2 (fun _ : Fin 2 => K)) := closure S0
  have hS0_zero : (0 : PiLp 2 (fun _ : Fin 2 => K)) ∈ S0 :=
    ⟨0, M.zero_mem, IsSelfAdjoint.zero _, by ext i; rfl⟩
  have hS0_add : ∀ x ∈ S0, ∀ y ∈ S0, x + y ∈ S0 := by
    rintro _ ⟨A₁, hA₁, hsa₁, rfl⟩ _ ⟨A₂, hA₂, hsa₂, rfl⟩
    exact ⟨A₁ + A₂, M.add_mem hA₁ hA₂, hsa₁.add hsa₂, by ext i; rfl⟩
  have hS0_rsmul : ∀ (r : ℝ), ∀ x ∈ S0, ((r : ℂ) • x) ∈ S0 := by
    rintro r _ ⟨A, hA, hsa, rfl⟩
    refine ⟨(r : ℂ) • A, M.smul_mem hA (r : ℂ), ?_, by ext i; rfl⟩
    change star ((r : ℂ) • A) = (r : ℂ) • A
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hsa.star_eq]
  have hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
    intro x hx y hy
    have hmem : (x, y) ∈ closure (S0 ×ˢ S0) := by rw [closure_prod_eq]; exact ⟨hx, hy⟩
    have hsub : (fun p : PiLp 2 (fun _ : Fin 2 => K) × PiLp 2 (fun _ : Fin 2 => K) =>
        p.1 + p.2) '' (S0 ×ˢ S0) ⊆ S0 := by
      rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact hS0_add a ha b hb
    exact closure_mono hsub (image_closure_subset_closure_image continuous_add ⟨(x, y), hmem, rfl⟩)
  have hS_rsmul : ∀ (r : ℝ), ∀ x ∈ S, ((r : ℂ) • x) ∈ S := by
    intro r x hx
    have hsub : (fun y : PiLp 2 (fun _ : Fin 2 => K) => (r : ℂ) • y) '' S0 ⊆ S0 := by
      rintro _ ⟨a, ha, rfl⟩; exact hS0_rsmul r a ha
    exact closure_mono hsub
      (image_closure_subset_closure_image (continuous_const_smul (r : ℂ)) ⟨x, hx, rfl⟩)
  have hS_ne : S.Nonempty := ⟨0, subset_closure hS0_zero⟩
  have hS_mid : ∀ x ∈ S, ∀ y ∈ S, ((1 / 2 : ℝ) : ℂ) • (x + y) ∈ S :=
    fun x hx y hy => hS_rsmul (1 / 2) (x + y) (hS_add x hx y hy)
  obtain ⟨w, hwS, hmin⟩ := exists_closest_point_complex isClosed_closure hS_ne hS_mid q
  set z : PiLp 2 (fun _ : Fin 2 => K) := q - w
  have horth : ∀ c ∈ S, (⟪z, c⟫_ℂ).re = 0 :=
    real_orth_of_closest_point hS_add hS_rsmul hwS hmin
  have hqz : (⟪z, q⟫_ℂ).re = 0 := by
    by_contra hne
    have habs : 0 < |(⟪z, q⟫_ℂ).re| := abs_pos.mpr hne
    let C0 : ℝ := ‖z 0‖ + ‖ξ‖ + ‖z 1‖ + ‖η‖ + 1
    have hC0 : 0 < C0 := by positivity
    obtain ⟨B, hBM, hB⟩ := bicommutant_tuple_approx M hQ 4 ![ξ, η, z 0, z 1]
      (|(⟪z, q⟫_ℂ).re| / (2 * C0)) (div_pos habs (by positivity))
    let A : K →L[ℂ] K := ((1 / 2 : ℝ) : ℂ) • (B + star B)
    have hBstar : star B ∈ M := star_mem hBM
    have hAM : A ∈ M := M.smul_mem (M.add_mem hBM hBstar) _
    have hAsa : IsSelfAdjoint A := by
      change star (((1 / 2 : ℝ) : ℂ) • (B + star B)) = ((1 / 2 : ℝ) : ℂ) • (B + star B)
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_add, star_star, add_comm]
    have hA_orth : (⟪z, diagOp 2 A u⟫_ℂ).re = 0 := horth _ (subset_closure ⟨A, hAM, hAsa, rfl⟩)
    have hpair_err : ∀ (x y : K),
        ‖⟪y, A x⟫_ℂ - ⟪y, Q x⟫_ℂ‖ ≤
          (1 / 2 : ℝ) * (‖y‖ * ‖B x - Q x‖ + ‖B y - Q y‖ * ‖x‖) := by
      intro x y
      have hAy : ⟪y, A x⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * (⟪y, B x⟫_ℂ + ⟪B y, x⟫_ℂ) := by
        change ⟪y, ((1 / 2 : ℝ) : ℂ) • (B x + (star B) x)⟫_ℂ = _
        rw [inner_smul_right, inner_add_right]
        congr 2
        exact adjoint_inner_right B y x
      have hQy : ⟪y, Q x⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * (⟪y, Q x⟫_ℂ + ⟪Q y, x⟫_ℂ) := by
        rw [isSelfAdjoint_inner hQ_sa y x]; push_cast; ring
      rw [hAy, hQy, ← mul_sub]
      have hrew : (⟪y, B x⟫_ℂ + ⟪B y, x⟫_ℂ) - (⟪y, Q x⟫_ℂ + ⟪Q y, x⟫_ℂ) =
          ⟪y, B x - Q x⟫_ℂ + ⟪B y - Q y, x⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left]; ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc
        (1 / 2 : ℝ) * ‖⟪y, B x - Q x⟫_ℂ + ⟪B y - Q y, x⟫_ℂ‖
          ≤ (1 / 2 : ℝ) * (‖⟪y, B x - Q x⟫_ℂ‖ + ‖⟪B y - Q y, x⟫_ℂ‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * (‖y‖ * ‖B x - Q x‖ + ‖B y - Q y‖ * ‖x‖) := by
            gcongr <;> exact norm_inner_le_norm _ _
    have hdiff_inner : ⟪z, diagOp 2 A u⟫_ℂ - ⟪z, q⟫_ℂ =
        (⟪z 0, A ξ⟫_ℂ - ⟪z 0, Q ξ⟫_ℂ) + (⟪z 1, A η⟫_ℂ - ⟪z 1, Q η⟫_ℂ) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      change (⟪z 0, A ξ⟫_ℂ + ⟪z 1, A η⟫_ℂ) - (⟪z 0, Q ξ⟫_ℂ + ⟪z 1, Q η⟫_ℂ) = _
      ring
    have hre_bound : |(⟪z, q⟫_ℂ).re| ≤ ‖⟪z, diagOp 2 A u⟫_ℂ - ⟪z, q⟫_ℂ‖ := by
      have h1 : |(⟪z, q⟫_ℂ).re| = |(⟪z, diagOp 2 A u⟫_ℂ - ⟪z, q⟫_ℂ).re| := by
        rw [Complex.sub_re, hA_orth, zero_sub, abs_neg]
      rw [h1]
      exact Complex.abs_re_le_norm _
    have h0 := hB 0
    have h1 := hB 1
    have h2 := hB 2
    have h3 := hB 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    set eps := |(⟪z, q⟫_ℂ).re| / (2 * C0)
    have h0' : ‖B ξ - Q ξ‖ < eps := h0
    have h1' : ‖B η - Q η‖ < eps := h1
    have h2' : ‖B (z 0) - Q (z 0)‖ < eps := h2
    have h3' : ‖B (z 1) - Q (z 1)‖ < eps := h3
    have hnorm_bound : ‖⟪z, diagOp 2 A u⟫_ℂ - ⟪z, q⟫_ℂ‖ ≤ (1 / 2 : ℝ) * (C0 * eps) := by
      rw [hdiff_inner]
      have he0 := hpair_err ξ (z 0)
      have he1 := hpair_err η (z 1)
      have htri := norm_add_le (⟪z 0, A ξ⟫_ℂ - ⟪z 0, Q ξ⟫_ℂ) (⟪z 1, A η⟫_ℂ - ⟪z 1, Q η⟫_ℂ)
      have hm0 : ‖z 0‖ * ‖B ξ - Q ξ‖ ≤ ‖z 0‖ * eps :=
        mul_le_mul_of_nonneg_left h0'.le (norm_nonneg _)
      have hm1 : ‖B (z 0) - Q (z 0)‖ * ‖ξ‖ ≤ eps * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right h2'.le (norm_nonneg _)
      have hm2 : ‖z 1‖ * ‖B η - Q η‖ ≤ ‖z 1‖ * eps :=
        mul_le_mul_of_nonneg_left h1'.le (norm_nonneg _)
      have hm3 : ‖B (z 1) - Q (z 1)‖ * ‖η‖ ≤ eps * ‖η‖ :=
        mul_le_mul_of_nonneg_right h3'.le (norm_nonneg _)
      have heps_nn : 0 ≤ eps := div_nonneg habs.le (by positivity)
      dsimp only [C0]
      linarith
    have hsmall : (1 / 2 : ℝ) * (C0 * eps) = |(⟪z, q⟫_ℂ).re| / 4 := by
      dsimp only [eps]
      field_simp [hC0.ne']
      ring
    linarith
  have hz0 : z = 0 := by
    have hnorm_sq : ‖z‖ ^ 2 = 0 := by
      have h1 : (‖z‖ ^ 2 : ℝ) = (⟪z, z⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖z‖ ^ 2 = (((‖z‖ : ℝ) : ℂ) ^ 2).re
        norm_cast
      rw [h1]
      change (⟪z, q - w⟫_ℂ).re = 0
      rw [inner_sub_right, Complex.sub_re, hqz, horth w hwS, sub_self]
    have hnorm0 : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    exact norm_eq_zero.mp hnorm0
  have hqS : q ∈ S := by
    have : q = w := sub_eq_zero.mp hz0
    rwa [this]
  intro δ hδ
  rw [Metric.mem_closure_iff] at hqS
  obtain ⟨w', ⟨A, hAM, hAsa, rfl⟩, hdist⟩ := hqS δ hδ
  rw [dist_eq_norm] at hdist
  refine ⟨A, hAM, hAsa, ?_, ?_⟩
  · have hle : ‖A ξ - Q ξ‖ ≤ ‖q - diagOp 2 A u‖ := by
      have hsq : ‖A ξ - Q ξ‖ ^ 2 ≤ ‖q - diagOp 2 A u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h0 : ‖(q - diagOp 2 A u) 0‖ = ‖A ξ - Q ξ‖ := by
          change ‖Q ξ - A ξ‖ = ‖A ξ - Q ξ‖; rw [norm_sub_rev]
        rw [h0]
        linarith [sq_nonneg ‖(q - diagOp 2 A u) 1‖]
      nlinarith [norm_nonneg (A ξ - Q ξ), norm_nonneg (q - diagOp 2 A u)]
    linarith
  · have hle : ‖A η - Q η‖ ≤ ‖q - diagOp 2 A u‖ := by
      have hsq : ‖A η - Q η‖ ^ 2 ≤ ‖q - diagOp 2 A u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have h1 : ‖(q - diagOp 2 A u) 1‖ = ‖A η - Q η‖ := by
          change ‖Q η - A η‖ = ‖A η - Q η‖; rw [norm_sub_rev]
        rw [h1]
        linarith [sq_nonneg ‖(q - diagOp 2 A u) 0‖]
      nlinarith [norm_nonneg (A η - Q η), norm_nonneg (q - diagOp 2 A u)]
    linarith

/-! ### Part 4: Neumann series contraction `f(A) = 2 A (1 + A^2)⁻¹` -/

private lemma selfAdjoint_opNorm_le_of_quad_bound
    {C : K →L[ℂ] K} (hC_sa : IsSelfAdjoint C) {d : ℝ} (hd : 0 ≤ d)
    (hquad : ∀ u : K, |(⟪C u, u⟫_ℂ).re| ≤ d * ‖u‖ ^ 2) :
    ‖C‖ ≤ d := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro x
  by_cases hCx : C x = 0
  · rw [hCx, norm_zero]; positivity
  · have hx0 : 0 < ‖x‖ := by
      by_contra h
      have hx : x = 0 := norm_eq_zero.mp (by linarith [norm_nonneg x])
      rw [hx, map_zero] at hCx
      exact hCx rfl
    have hCx0 : 0 < ‖C x‖ := norm_pos_iff.mpr hCx
    let r : ℝ := ‖x‖ / ‖C x‖
    have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg x) hCx0.le
    let y : K := (r : ℂ) • (C x)
    have hy_norm : ‖y‖ = ‖x‖ := by
      dsimp only [y]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_nn]
      dsimp only [r]
      exact div_mul_cancel₀ ‖x‖ hCx0.ne'
    have hinner_xy : (⟪C x, y⟫_ℂ).re = ‖x‖ * ‖C x‖ := by
      dsimp only [y]
      rw [inner_smul_right]
      have hself : ⟪C x, C x⟫_ℂ = ((‖C x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hself]
      have hprod : (r : ℂ) * ((‖C x‖ ^ 2 : ℝ) : ℂ) = ((r * ‖C x‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hprod, Complex.ofReal_re]
      dsimp only [r]
      field_simp [hCx0.ne']
    have hpol : 4 * (⟪C x, y⟫_ℂ).re =
        (⟪C (x + y), x + y⟫_ℂ).re - (⟪C (x - y), x - y⟫_ℂ).re := by
      rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right]
      simp only [Complex.add_re, Complex.sub_re]
      have hsym : (⟪C y, x⟫_ℂ).re = (⟪C x, y⟫_ℂ).re := by
        rw [isSelfAdjoint_inner hC_sa y x, ← inner_conj_symm (C x) y, Complex.conj_re]
      linarith
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have h := parallelogram_law_with_norm ℂ x y
      rw [hy_norm] at h
      nlinarith
    have hb1 : (⟪C (x + y), x + y⟫_ℂ).re ≤ d * ‖x + y‖ ^ 2 := (abs_le.mp (hquad (x + y))).2
    have hb2 : -(d * ‖x - y‖ ^ 2) ≤ (⟪C (x - y), x - y⟫_ℂ).re := (abs_le.mp (hquad (x - y))).1
    have h4 : 4 * (‖x‖ * ‖C x‖) ≤ 4 * d * ‖x‖ ^ 2 := by
      rw [← hinner_xy]
      nlinarith [hpol, hpar, hb1, hb2]
    nlinarith

private lemma neumann_contraction_approx
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {A : K →L[ℂ] K} (hAM : A ∈ M) (hAsa : IsSelfAdjoint A) :
    ∃ fA : K →L[ℂ] K,
      ‖fA‖ ≤ 1 ∧
      (∀ ξ : K, ‖fA ξ - ξ‖ ≤ 2 * ‖A ξ - ξ‖) ∧
      (∀ η : K, ‖fA η‖ ≤ 2 * ‖A η‖) ∧
      (∀ δ : ℝ, 0 < δ → ∃ Y ∈ M, IsSelfAdjoint Y ∧ ‖Y - fA‖ < δ) := by
  let R : ℝ := 1 + ‖A‖ ^ 2
  have hR_pos : 0 < R := by positivity
  let invR : ℝ := 1 / R
  have hinvR_nn : 0 ≤ invR := by dsimp only [invR]; positivity
  let c : ℝ := (R - 1) / R
  have hc_nn : 0 ≤ c := div_nonneg (by dsimp only [R]; linarith [sq_nonneg ‖A‖]) hR_pos.le
  have hc_lt : c < 1 := by
    dsimp only [c]
    rw [div_lt_one hR_pos]
    linarith
  let B : K →L[ℂ] K := (invR : ℂ) • (((R - 1 : ℝ) : ℂ) • (1 : K →L[ℂ] K) - A * A)
  have hBM : B ∈ M :=
    M.smul_mem (M.sub_mem (M.smul_mem M.one_mem _) (M.mul_mem hAM hAM)) _
  have hBsa : IsSelfAdjoint B := by
    change star ((invR : ℂ) • (((R - 1 : ℝ) : ℂ) • (1 : K →L[ℂ] K) - A * A)) = B
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_sub, star_smul, Complex.star_def,
      Complex.conj_ofReal, star_one, star_mul, hAsa.star_eq]
  have hB_quad : ∀ u : K, 0 ≤ (⟪B u, u⟫_ℂ).re ∧ (⟪B u, u⟫_ℂ).re ≤ c * ‖u‖ ^ 2 := by
    intro u
    have hAA : ⟪(A * A) u, u⟫_ℂ = ⟪A u, A u⟫_ℂ := by
      change ⟪A (A u), u⟫_ℂ = ⟪A u, A u⟫_ℂ
      exact isSelfAdjoint_inner hAsa (A u) u
    have hinner : (⟪B u, u⟫_ℂ).re = invR * (‖A‖ ^ 2 * ‖u‖ ^ 2 - ‖A u‖ ^ 2) := by
      change (⟪(invR : ℂ) • (((R - 1 : ℝ) : ℂ) • u - (A * A) u), u⟫_ℂ).re = _
      rw [inner_smul_left, inner_sub_left, inner_smul_left, hAA]
      have hu2 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hAu2 : ⟪A u, A u⟫_ℂ = ((‖A u‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hu2, hAu2]
      simp only [Complex.conj_ofReal]
      have hrew : (invR : ℂ) * (((R - 1 : ℝ) : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) -
          ((‖A u‖ ^ 2 : ℝ) : ℂ)) =
          ((invR * ((R - 1) * ‖u‖ ^ 2 - ‖A u‖ ^ 2) : ℝ) : ℂ) := by push_cast; rfl
      rw [hrew, Complex.ofReal_re]
      dsimp only [R]; ring
    rw [hinner]
    have hle : ‖A u‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
      have h1 := A.le_opNorm u
      rw [← mul_pow]
      exact sq_le_sq' (by linarith [norm_nonneg (A u), mul_nonneg (norm_nonneg A) (norm_nonneg u)]) h1
    constructor
    · exact mul_nonneg hinvR_nn (by linarith)
    · have hsub : ‖A‖ ^ 2 * ‖u‖ ^ 2 - ‖A u‖ ^ 2 ≤ (R - 1) * ‖u‖ ^ 2 := by
        dsimp only [R]; linarith [sq_nonneg ‖A u‖]
      have h1 := mul_le_mul_of_nonneg_left hsub hinvR_nn
      have h2 : invR * ((R - 1) * ‖u‖ ^ 2) = c * ‖u‖ ^ 2 := by
        dsimp only [invR, c]; ring
      linarith
  have hB_norm : ‖B‖ ≤ c := by
    let d : ℝ := c / 2
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    let C : K →L[ℂ] K := B - (d : ℂ) • (1 : K →L[ℂ] K)
    have hC_sa : IsSelfAdjoint C := by
      change star (B - (d : ℂ) • (1 : K →L[ℂ] K)) = C
      rw [star_sub, hBsa.star_eq, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
    have hC_norm : ‖C‖ ≤ d := by
      apply selfAdjoint_opNorm_le_of_quad_bound hC_sa hd
      intro u
      have hCu : (⟪C u, u⟫_ℂ).re = (⟪B u, u⟫_ℂ).re - d * ‖u‖ ^ 2 := by
        change (⟪B u - (d : ℂ) • u, u⟫_ℂ).re = _
        rw [inner_sub_left, inner_smul_left]
        have hu2 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [hu2]
        simp only [Complex.conj_ofReal, Complex.sub_re]
        have hprod : (d : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) = ((d * ‖u‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hprod, Complex.ofReal_re]
      rw [hCu, abs_le]
      obtain ⟨h0, h1⟩ := hB_quad u
      dsimp only [d]
      constructor <;> linarith
    have hB_eq : B = C + (d : ℂ) • (1 : K →L[ℂ] K) := by dsimp only [C]; abel
    rw [hB_eq]
    calc
      ‖C + (d : ℂ) • (1 : K →L[ℂ] K)‖
        ≤ ‖C‖ + ‖(d : ℂ) • (1 : K →L[ℂ] K)‖ := norm_add_le _ _
      _ ≤ d + d * ‖(1 : K →L[ℂ] K)‖ := by
        gcongr
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hd]
      _ ≤ d + d * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = c := by dsimp only [d]; ring
  have hB_pow_norm : ∀ k : ℕ, ‖B ^ k‖ ≤ c ^ k := by
    intro k
    cases k with
    | zero =>
      rw [pow_zero, pow_zero]
      change ‖ContinuousLinearMap.id ℂ K‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    | succ n =>
      exact (norm_pow_le' B (Nat.succ_pos n)).trans
        (pow_le_pow_left₀ (norm_nonneg B) hB_norm (n + 1))
  let term : ℕ → (K →L[ℂ] K) := fun k => (invR : ℂ) • (B ^ k)
  have hterm_norm : ∀ k : ℕ, ‖term k‖ ≤ invR * c ^ k := by
    intro k
    dsimp only [term]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hinvR_nn]
    exact mul_le_mul_of_nonneg_left (hB_pow_norm k) hinvR_nn
  have hsum_norm : Summable (fun k : ℕ => ‖term k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hterm_norm
      ((summable_geometric_of_lt_one hc_nn hc_lt).mul_left invR)
  have hsumm : Summable term := hsum_norm.of_norm
  let S : K →L[ℂ] K := ∑' k : ℕ, term k
  let S_part : ℕ → (K →L[ℂ] K) := fun N => ∑ k ∈ Finset.range N, term k
  have hS_tend : Tendsto S_part atTop (nhds S) := hsumm.hasSum.tendsto_sum_nat
  have hB_pow_tend : Tendsto (fun N : ℕ => B ^ N) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun N => norm_nonneg _) hB_pow_norm
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt)
  have hRR : (R : ℂ) * (invR : ℂ) = 1 := by
    have h : R * invR = 1 := by dsimp only [invR]; field_simp [hR_pos.ne']
    exact_mod_cast h
  have h1AA_eq : (1 : K →L[ℂ] K) + A * A = (R : ℂ) • (1 - B) := by
    dsimp only [B]
    rw [smul_sub, smul_smul, hRR, one_smul]
    have hR1 : (R : ℂ) • (1 : K →L[ℂ] K) - ((R - 1 : ℝ) : ℂ) • (1 : K →L[ℂ] K) = 1 := by
      rw [← sub_smul]
      have : (R : ℂ) - ((R - 1 : ℝ) : ℂ) = 1 := by push_cast; ring
      rw [this, one_smul]
    calc
      (1 : K →L[ℂ] K) + A * A
        = ((R : ℂ) • (1 : K →L[ℂ] K) - ((R - 1 : ℝ) : ℂ) • (1 : K →L[ℂ] K)) + A * A := by
          rw [hR1]
      _ = (R : ℂ) • (1 : K →L[ℂ] K) -
          (((R - 1 : ℝ) : ℂ) • (1 : K →L[ℂ] K) - A * A) := by abel
  have htel_left : ∀ N : ℕ, (1 + A * A) * S_part N = 1 - B ^ N := by
    intro N
    rw [h1AA_eq]
    have hinner : (1 - B) * (∑ k ∈ Finset.range N, B ^ k) = 1 - B ^ N := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, pow_succ']
        abel
    have hfact : S_part N = (invR : ℂ) • (∑ k ∈ Finset.range N, B ^ k) := by
      dsimp only [S_part, term]; rw [Finset.smul_sum]
    rw [hfact, smul_mul_smul_comm, hRR, one_smul, hinner]
  have h1AA_S : (1 + A * A) * S = 1 := by
    have h1 : Tendsto (fun N => (1 + A * A) * S_part N) atTop (nhds ((1 + A * A) * S)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp hS_tend
    have h2 : Tendsto (fun N => (1 : K →L[ℂ] K) - B ^ N) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hB_pow_tend
    have h1' : Tendsto (fun N => (1 : K →L[ℂ] K) - B ^ N) atTop (nhds ((1 + A * A) * S)) := by
      simpa [htel_left] using h1
    exact tendsto_nhds_unique h1' h2
  have hA_comm_B : A * B = B * A := by
    dsimp only [B]
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, mul_assoc]
  have hA_comm_Bpow : ∀ k : ℕ, A * B ^ k = B ^ k * A := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hA_comm_B, ← mul_assoc]
  have hA_comm_Spart : ∀ N : ℕ, A * S_part N = S_part N * A := by
    intro N
    dsimp only [S_part, term]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_smul_comm, smul_mul_assoc, hA_comm_Bpow k]
  have hA_comm_S : A * S = S * A := by
    have h1 : Tendsto (fun N => A * S_part N) atTop (nhds (A * S)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp hS_tend
    have h2 : Tendsto (fun N => S_part N * A) atTop (nhds (S * A)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp hS_tend
    have h1' : Tendsto (fun N => S_part N * A) atTop (nhds (A * S)) := by
      simpa [hA_comm_Spart] using h1
    exact tendsto_nhds_unique h1' h2
  have henergy : ∀ x : K,
      ‖(1 + A * A) x‖ ^ 2 = ‖x‖ ^ 2 + 2 * ‖A x‖ ^ 2 + ‖A (A x)‖ ^ 2 := by
    intro x
    have h1 : (‖(1 + A * A) x‖ ^ 2 : ℝ) = (⟪x + A (A x), x + A (A x)⟫_ℂ).re := by
      change ‖x + A (A x)‖ ^ 2 = _
      rw [inner_self_eq_norm_sq_to_K]
      change ‖x + A (A x)‖ ^ 2 = (((‖x + A (A x)‖ : ℝ) : ℂ) ^ 2).re
      norm_cast
    have hx2 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hAAx2 : (⟪A (A x), A (A x)⟫_ℂ).re = ‖A (A x)‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hAx2 : (⟪A x, A x⟫_ℂ).re = ‖A x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hcross1 : ⟪x, A (A x)⟫_ℂ = ⟪A x, A x⟫_ℂ := (isSelfAdjoint_inner hAsa x (A x)).symm
    have hcross2 : ⟪A (A x), x⟫_ℂ = ⟪A x, A x⟫_ℂ := isSelfAdjoint_inner hAsa (A x) x
    rw [h1, inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2]
    simp only [Complex.add_re, hx2, hAAx2, hAx2]
    ring
  let fA : K →L[ℂ] K := (2 : ℂ) • (A * S)
  have hfA_norm : ‖fA‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    set x := S y
    have hxy : (1 + A * A) x = y := by
      change ((1 + A * A) * S) y = y
      rw [h1AA_S]; rfl
    have he := henergy x
    rw [hxy] at he
    have hcs : ‖A x‖ ^ 2 ≤ ‖x‖ * ‖A (A x)‖ := by
      have h1 : (‖A x‖ ^ 2 : ℝ) = (⟪x, A (A x)⟫_ℂ).re := by
        rw [(isSelfAdjoint_inner hAsa x (A x)).symm, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [h1]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm x (A (A x)))
    have ham : 2 * ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖A (A x)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖A (A x)‖)]
    have hfAy : ‖fA y‖ = 2 * ‖A x‖ := by
      change ‖(2 : ℂ) • (A x)‖ = 2 * ‖A x‖
      rw [norm_smul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
    have hsq : ‖fA y‖ ^ 2 ≤ ‖y‖ ^ 2 := by rw [hfAy]; nlinarith
    nlinarith [norm_nonneg (fA y), norm_nonneg y]
  have hS_norm_apply : ∀ y : K, ‖S y‖ ≤ ‖y‖ := by
    intro y
    have hxy : (1 + A * A) (S y) = y := by
      change ((1 + A * A) * S) y = y; rw [h1AA_S]; rfl
    have he := henergy (S y)
    rw [hxy] at he
    nlinarith [norm_nonneg (S y), norm_nonneg y, sq_nonneg ‖A (S y)‖, sq_nonneg ‖A (A (S y))‖]
  have hAS_norm_apply : ∀ y : K, ‖A (S y)‖ ≤ ‖y‖ := by
    intro y
    have hxy : (1 + A * A) (S y) = y := by
      change ((1 + A * A) * S) y = y; rw [h1AA_S]; rfl
    have he := henergy (S y)
    rw [hxy] at he
    nlinarith [norm_nonneg (A (S y)), norm_nonneg y, sq_nonneg ‖S y‖, sq_nonneg ‖A (A (S y))‖]
  have hfA_ξ : ∀ ξ : K, ‖fA ξ - ξ‖ ≤ 2 * ‖A ξ - ξ‖ := by
    intro ξ
    have hdiff : fA - 1 = -((1 - A) * (S * (1 - A))) := by
      have h2A : (2 : ℂ) • A = A + A := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      have h1 : (1 - A) * (1 - A) = 1 - (2 : ℂ) • A + A * A := by
        rw [sub_mul, one_mul, mul_sub, mul_one, h2A]
        abel
      have h2 : S * (1 - A) = (1 - A) * S := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hA_comm_S]
      rw [h2, ← mul_assoc, h1]
      have h3 : (1 - (2 : ℂ) • A + A * A) * S = (1 + A * A) * S - (2 : ℂ) • (A * S) := by
        rw [add_mul, sub_mul, add_mul, smul_mul_assoc]; abel
      rw [h3, h1AA_S]
      dsimp only [fA]; abel
    have happ : fA ξ - ξ = -((1 - A) (S ((1 - A) ξ))) := by
      have := congrArg (fun L : K →L[ℂ] K => L ξ) hdiff
      simpa using this
    rw [happ, norm_neg]
    set v := (1 - A) ξ
    have hv : ‖v‖ = ‖A ξ - ξ‖ := by
      change ‖ξ - A ξ‖ = ‖A ξ - ξ‖; rw [norm_sub_rev]
    calc
      ‖(1 - A) (S v)‖ = ‖S v - A (S v)‖ := rfl
      _ ≤ ‖S v‖ + ‖A (S v)‖ := norm_sub_le _ _
      _ ≤ ‖v‖ + ‖v‖ := add_le_add (hS_norm_apply v) (hAS_norm_apply v)
      _ = 2 * ‖A ξ - ξ‖ := by rw [hv]; ring
  have hfA_η : ∀ η : K, ‖fA η‖ ≤ 2 * ‖A η‖ := by
    intro η
    have happ : fA η = (2 : ℂ) • S (A η) := by
      change ((2 : ℂ) • (A * S)) η = (2 : ℂ) • S (A η)
      rw [hA_comm_S]; rfl
    rw [happ, norm_smul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    linarith [hS_norm_apply (A η)]
  refine ⟨fA, hfA_norm, hfA_ξ, hfA_η, ?_⟩
  intro δ hδ
  have hY_tend : Tendsto (fun N => (2 : ℂ) • (A * S_part N)) atTop (nhds fA) := by
    have hcont : Continuous (fun X : K →L[ℂ] K => (2 : ℂ) • (A * X)) :=
      (continuous_const_smul (2 : ℂ)).comp (continuous_const.mul continuous_id)
    exact hcont.continuousAt.tendsto.comp hS_tend
  rw [Metric.tendsto_atTop] at hY_tend
  obtain ⟨N, hN⟩ := hY_tend δ hδ
  refine ⟨(2 : ℂ) • (A * S_part N), ?_, ?_, ?_⟩
  · have hSpM : S_part N ∈ M := by
      dsimp only [S_part, term]
      exact M.sum_mem fun k _ => M.smul_mem (M.pow_mem hBM k) _
    exact M.smul_mem (M.mul_mem hAM hSpM) _
  · have hSpsa : IsSelfAdjoint (S_part N) := by
      change star (∑ k ∈ Finset.range N, (invR : ℂ) • (B ^ k)) = S_part N
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_pow, hBsa.star_eq]
    change star ((2 : ℂ) • (A * S_part N)) = (2 : ℂ) • (A * S_part N)
    rw [star_smul, show star (2 : ℂ) = (2 : ℂ) by simp, star_mul, hSpsa.star_eq, hAsa.star_eq,
      hA_comm_Spart N]
  · simpa [dist_eq_norm] using hN N le_rfl

/-! ### Part 5: Main theorem -/

private lemma h1_main : OMA.R_mo_478297_R1.H1 := by
  intro K _ _ _ M T ξ η hξ hη hann
  obtain ⟨Q, hQ_sa, hQ_bicomm, hQξ, hQη⟩ := exists_bicommutant_proj M ξ η hann
  let Svals : Set ℝ := {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}
  have hbdd : BddAbove Svals := by
    refine ⟨2 * ‖T‖, ?_⟩
    rintro r ⟨Y, -, hY, rfl⟩
    calc
      ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (opNorm_comp_le T Y) (opNorm_comp_le Y T)
      _ ≤ ‖T‖ * 1 + 1 * ‖T‖ := by gcongr
      _ = 2 * ‖T‖ := by ring
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / (8 * (‖T‖ + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨A, hAM, hAsa, hAξ, hAη⟩ := selfAdjoint_pair_approx M hQ_sa hQ_bicomm ξ η δ hδ
  rw [hQξ] at hAξ
  rw [hQη, sub_zero] at hAη
  obtain ⟨fA, hfA_norm, hfA_ξ, hfA_η, hfA_approx⟩ := neumann_contraction_approx M hAM hAsa
  obtain ⟨Y0, hY0M, hY0sa, hY0_diff⟩ := hfA_approx δ hδ
  have h1δ_pos : 0 < 1 + δ := by linarith
  let sc : ℝ := (1 + δ)⁻¹
  have hsc_nn : 0 ≤ sc := by dsimp only [sc]; positivity
  let Y : K →L[ℂ] K := (sc : ℂ) • Y0
  have hYM : Y ∈ M := M.smul_mem hY0M _
  have hYsa : IsSelfAdjoint Y := by
    change star ((sc : ℂ) • Y0) = Y
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hY0sa.star_eq]
  have hY0_norm : ‖Y0‖ ≤ 1 + δ := by
    have htri := norm_add_le (Y0 - fA) fA
    rw [sub_add_cancel] at htri
    linarith
  have hY_norm : ‖Y‖ ≤ 1 := by
    dsimp only [Y]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hsc_nn]
    calc
      sc * ‖Y0‖ ≤ sc * (1 + δ) := mul_le_mul_of_nonneg_left hY0_norm hsc_nn
      _ = 1 := by dsimp only [sc]; exact inv_mul_cancel₀ h1δ_pos.ne'
  have hY_diff_fA : ‖Y - fA‖ ≤ 2 * δ := by
    let err_sc : ℝ := -(δ / (1 + δ))
    have hY_Y0 : Y - Y0 = (err_sc : ℂ) • Y0 := by
      dsimp only [Y]
      have hsc : (sc : ℂ) - 1 = (err_sc : ℂ) := by
        have h : sc - 1 = err_sc := by dsimp only [sc, err_sc]; field_simp [h1δ_pos.ne']; ring
        exact_mod_cast h
      rw [← hsc, sub_smul, one_smul]
    have h1 : ‖Y - Y0‖ ≤ δ := by
      rw [hY_Y0, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [err_sc]
      rw [abs_neg, abs_of_nonneg (div_nonneg hδ.le h1δ_pos.le)]
      calc
        δ / (1 + δ) * ‖Y0‖ ≤ δ / (1 + δ) * (1 + δ) :=
          mul_le_mul_of_nonneg_left hY0_norm (div_nonneg hδ.le h1δ_pos.le)
        _ = δ := div_mul_cancel₀ δ h1δ_pos.ne'
    calc
      ‖Y - fA‖ = ‖(Y - Y0) + (Y0 - fA)‖ := by congr 1; abel
      _ ≤ ‖Y - Y0‖ + ‖Y0 - fA‖ := norm_add_le _ _
      _ ≤ δ + δ := by linarith
      _ = 2 * δ := by ring
  have hYξ : ‖Y ξ - ξ‖ ≤ 4 * δ := by
    calc
      ‖Y ξ - ξ‖ = ‖(Y - fA) ξ + (fA ξ - ξ)‖ := by congr 1; simp [sub_eq_add_neg]
      _ ≤ ‖(Y - fA) ξ‖ + ‖fA ξ - ξ‖ := norm_add_le _ _
      _ ≤ ‖Y - fA‖ * ‖ξ‖ + 2 * ‖A ξ - ξ‖ := add_le_add ((Y - fA).le_opNorm ξ) (hfA_ξ ξ)
      _ ≤ 2 * δ * 1 + 2 * δ := by rw [hξ]; linarith
      _ = 4 * δ := by ring
  have hYη : ‖Y η‖ ≤ 4 * δ := by
    calc
      ‖Y η‖ = ‖(Y - fA) η + fA η‖ := by congr 1; simp
      _ ≤ ‖(Y - fA) η‖ + ‖fA η‖ := norm_add_le _ _
      _ ≤ ‖Y - fA‖ * ‖η‖ + 2 * ‖A η‖ := add_le_add ((Y - fA).le_opNorm η) (hfA_η η)
      _ ≤ 2 * δ * 1 + 2 * δ := by rw [hη]; linarith
      _ = 4 * δ := by ring
  have hcomm_diff : ⟪(T * Y - Y * T) ξ, η⟫_ℂ - ⟪T ξ, η⟫_ℂ =
      ⟪T (Y ξ - ξ), η⟫_ℂ - ⟪T ξ, Y η⟫_ℂ := by
    change ⟪T (Y ξ) - Y (T ξ), η⟫_ℂ - ⟪T ξ, η⟫_ℂ = _
    rw [inner_sub_left, map_sub, inner_sub_left, isSelfAdjoint_inner hYsa (T ξ) η]
    ring
  have herr : ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ - ⟪T ξ, η⟫_ℂ‖ ≤ ε := by
    rw [hcomm_diff]
    have h1 : ‖⟪T (Y ξ - ξ), η⟫_ℂ‖ ≤ ‖T‖ * (4 * δ) := by
      calc
        ‖⟪T (Y ξ - ξ), η⟫_ℂ‖ ≤ ‖T (Y ξ - ξ)‖ * ‖η‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖Y ξ - ξ‖) * 1 := by rw [hη]; gcongr; exact T.le_opNorm _
        _ ≤ ‖T‖ * (4 * δ) := by rw [mul_one]; gcongr
    have h2 : ‖⟪T ξ, Y η⟫_ℂ‖ ≤ ‖T‖ * (4 * δ) := by
      calc
        ‖⟪T ξ, Y η⟫_ℂ‖ ≤ ‖T ξ‖ * ‖Y η‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖ξ‖) * (4 * δ) := by gcongr; exact T.le_opNorm _
        _ = ‖T‖ * (4 * δ) := by rw [hξ, mul_one]
    have h8 : 8 * ‖T‖ * δ ≤ ε := by
      have hle : ‖T‖ ≤ ‖T‖ + 1 := by linarith
      have hpos : 0 < 8 * (‖T‖ + 1) := by positivity
      calc
        8 * ‖T‖ * δ ≤ 8 * (‖T‖ + 1) * δ := by gcongr
        _ = ε := by dsimp only [δ]; field_simp [hpos.ne']
    calc
      ‖⟪T (Y ξ - ξ), η⟫_ℂ - ⟪T ξ, Y η⟫_ℂ‖
        ≤ ‖⟪T (Y ξ - ξ), η⟫_ℂ‖ + ‖⟪T ξ, Y η⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * (4 * δ) + ‖T‖ * (4 * δ) := add_le_add h1 h2
      _ = 8 * ‖T‖ * δ := by ring
      _ ≤ ε := h8
  have hcomm_le : ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ ≤ sSup Svals := by
    have h1 : ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ ≤ ‖T * Y - Y * T‖ := by
      calc
        ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ ≤ ‖(T * Y - Y * T) ξ‖ * ‖η‖ := norm_inner_le_norm _ _
        _ ≤ (‖T * Y - Y * T‖ * ‖ξ‖) * 1 := by rw [hη]; gcongr; exact (T * Y - Y * T).le_opNorm _
        _ = ‖T * Y - Y * T‖ := by rw [hξ]; ring
    exact h1.trans (le_csSup hbdd ⟨Y, hYM, hY_norm, rfl⟩)
  have htri : ‖⟪T ξ, η⟫_ℂ‖ ≤
      ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ + ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ - ⟪T ξ, η⟫_ℂ‖ := by
    have h := norm_sub_le (⟪(T * Y - Y * T) ξ, η⟫_ℂ) (⟪(T * Y - Y * T) ξ, η⟫_ℂ - ⟪T ξ, η⟫_ℂ)
    simpa using h
  linarith

end

end OMA.P_mo_478297_R1_H1

theorem OMA.solution : OMA.R_mo_478297_R1.H1 :=
  OMA.P_mo_478297_R1_H1.h1_main
