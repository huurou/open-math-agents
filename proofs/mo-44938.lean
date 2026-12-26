import OMAStatements.S_mo_44938

open OMA.S_mo_44938

namespace OMA.P44938

open TensorProduct

/-! ### (1) -/

lemma one (K L V G : Type) [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Group G] (ρ : G →* Module.End K V) (χ : G → K)
    (B : LinearMap.BilinForm K V) (C : (L ⊗[K] V) →ₗ[L] (L ⊗[K] V))
    (hr : B.IsRefl) (hB : ∀ g x y, B (ρ g x) (ρ g y) = χ g * B x y)
    (hC : ∀ W : Submodule K V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
      ∀ z ∈ W.baseChange L, C z ∈ W.baseChange L)
    (hpos : ∀ x : V, x ≠ 0 → B.baseChange L (1 ⊗ₜ x) (C (1 ⊗ₜ x)) ≠ 0) :
    Semisimple fun g => ρ g := by
  intro W hW
  have key : ∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0 := by
    intro x hx h
    by_contra hx0
    apply hpos x hx0
    have h1 : C (1 ⊗ₜ x) ∈ W.baseChange L := hC W hW _ (Submodule.tmul_mem_baseChange_of_mem 1 hx)
    have h2 : ∀ z ∈ W.baseChange L, B.baseChange L (1 ⊗ₜ x) z = 0 := by
      intro z hz
      rw [Submodule.baseChange_eq_span] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨y, hy, rfl⟩ := hz
        have : B.baseChange L (1 ⊗ₜ x) (1 ⊗ₜ y) = 0 := by
          rw [LinearMap.BilinForm.baseChange_tmul, h y hy]; simp
        exact this
      | zero => rw [map_zero]
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, ha, smul_zero]
    exact h2 _ h1
  refine ⟨B.orthogonal W, ?_, ?_⟩
  · intro g x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
    intro y hy
    have h1 := hx _ (hW g⁻¹ y hy)
    have h2 := hB g (ρ g⁻¹ y) x
    have h3 : ρ g (ρ g⁻¹ y) = y := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    rw [h3] at h2
    show B y (ρ g x) = 0
    rw [h2, show B (ρ g⁻¹ y) x = 0 from h1, mul_zero]
  · refine LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hr ?_
    constructor
    · intro x hx
      exact Subtype.ext (key x.1 x.2 fun y hy => hx ⟨y, hy⟩)
    · intro x hx
      exact Subtype.ext (key x.1 x.2 fun y hy => hr _ _ (hx ⟨y, hy⟩))

/-! ### (2) -/

section two

variable {K : Type} [Field K]

def un (a : K) : Module.End K (Fin 4 → K) where
  toFun x := ![x 0 + a * x 1, x 1, x 2, x 3 - a * x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

lemma un_apply (a : K) (x : Fin 4 → K) : un a x = ![x 0 + a * x 1, x 1, x 2, x 3 - a * x 2] := rfl

def form (ε : K) : LinearMap.BilinForm K (Fin 4 → K) :=
  LinearMap.mk₂ K (fun x y => x 0 * y 2 + x 1 * y 3 + ε * (x 2 * y 0 + x 3 * y 1))
    (fun x x' y => by simp; ring) (fun c x y => by simp; ring)
    (fun x y y' => by simp; ring) (fun c x y => by simp; ring)

lemma form_apply (ε : K) (x y : Fin 4 → K) :
    form ε x y = x 0 * y 2 + x 1 * y 3 + ε * (x 2 * y 0 + x 3 * y 1) := rfl

lemma two (K G : Type) [Field K] [Group G] (a : G →* Multiplicative K) (ha : ∃ g, a g ≠ 1)
    (ε : K) (hε : ε = 1 ∨ ε = -1) :
    ∃ (ρ : G →* Module.End K (Fin 4 → K)) (B : LinearMap.BilinForm K (Fin 4 → K)),
      (∀ g x, ρ g x = ![x 0 + (a g).toAdd * x 1, x 1, x 2, x 3 - (a g).toAdd * x 2]) ∧
      B.Nondegenerate ∧ (∀ x y, B y x = ε * B x y) ∧ (ε = -1 → B.IsAlt) ∧
      (∀ g x y, B (ρ g x) (ρ g y) = B x y) ∧ ¬ Semisimple fun g => ρ g := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε2
  have hsym : ∀ x y, form ε y x = ε * form ε x y := by
    intro x y
    rw [form_apply, form_apply]
    linear_combination (-(x 2 * y 0 + x 3 * y 1)) * hε2
  have hnd : ∀ x, (∀ y, form ε x y = 0) → x = 0 := by
    intro x h
    have h0 := h (Pi.single 2 1)
    have h1 := h (Pi.single 3 1)
    have h2 := h (Pi.single 0 1)
    have h3 := h (Pi.single 1 1)
    simp [form_apply, hε0] at h0 h1 h2 h3
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  let ρ : G →* Module.End K (Fin 4 → K) :=
    { toFun := fun g => un (a g).toAdd
      map_one' := by
        ext x i
        fin_cases i <;> simp [un_apply]
      map_mul' := fun g h => by
        refine LinearMap.ext fun x => ?_
        rw [Module.End.mul_apply, map_mul, toAdd_mul, un_apply, un_apply, un_apply]
        ext i
        fin_cases i <;> simp <;> ring }
  have hρ : ∀ g x, ρ g x = ![x 0 + (a g).toAdd * x 1, x 1, x 2, x 3 - (a g).toAdd * x 2] :=
    fun g x => rfl
  refine ⟨ρ, form ε, hρ, ⟨hnd, fun x h => hnd x fun y => ?_⟩, hsym, ?_, ?_, ?_⟩
  · rw [hsym, h, mul_zero]
  · rintro rfl x
    rw [form_apply]; ring
  · intro g x y
    rw [hρ, hρ, form_apply, form_apply]
    simp
    ring
  · intro hss
    obtain ⟨g, hg⟩ := ha
    have hg0 : (a g).toAdd ≠ 0 := fun h => hg (by
      rw [← ofAdd_toAdd (a g), h, ofAdd_zero])
    let W : Submodule K (Fin 4 → K) :=
      LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 4 => K) 1) ⊓
        LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ : Fin 4 => K) 2)
    have hWmem : ∀ x, x ∈ W ↔ x 1 = 0 ∧ x 2 = 0 := fun x => Iff.rfl
    obtain ⟨W', hW', hc⟩ := hss W fun g x hx => by
      rw [hWmem] at hx ⊢
      show ρ g x 1 = 0 ∧ ρ g x 2 = 0
      rw [hρ]
      simpa using hx
    have hbot : ∀ x ∈ W', x = 0 := by
      intro x hx
      have h1 : ρ g x - x ∈ W' := W'.sub_mem (hW' g x hx) hx
      have h2 : ρ g x - x ∈ W := by
        rw [hWmem, hρ]
        simp
      have h3 := (Submodule.disjoint_def.1 hc.disjoint) _ h2 h1
      have h4 := congrFun h3 0
      have h5 := congrFun h3 3
      rw [hρ] at h4 h5
      simp [hg0] at h4 h5
      exact (Submodule.disjoint_def.1 hc.disjoint) x ((hWmem x).2 ⟨h4, h5⟩) hx
    have htop : W = ⊤ := by
      have := hc.sup_eq_top
      rwa [(Submodule.eq_bot_iff W').2 hbot, sup_bot_eq] at this
    have h6 : (Pi.single 1 1 : Fin 4 → K) ∈ W := by rw [htop]; trivial
    have := ((hWmem _).1 h6).1
    simp at this

end two

/-! ### (3) -/

section three

variable {V G : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Group G]
  (ρ : G →* Module.End ℚ V) (B : LinearMap.BilinForm ℚ V)

lemma trace_pos (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (S T : Module.End ℚ V) (h : ∀ x y, B (T x) y = B x (S y)) (hT : T ≠ 0) :
    0 < LinearMap.trace ℚ V (T * S) := by
  classical
  rw [LinearMap.trace_mul_comm]
  have hsymm : LinearMap.IsSymm B := ⟨fun x y => by simpa using hs x y⟩
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  have hbb : ∀ i, 0 < B (b i) (b i) := fun i => hp _ (b.ne_zero i)
  have hrepr : ∀ v i, b.repr v i = B (b i) v / B (b i) (b i) := by
    intro v i
    rw [eq_div_iff (hbb i).ne']
    conv_rhs => rw [← b.sum_repr v]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul]
    · intro j _ hj
      rw [map_smul, smul_eq_mul]
      have : B (b i) (b j) = 0 := hb (Ne.symm hj)
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace]
  have hd : ∀ i, (LinearMap.toMatrix b b (S * T)).diag i = B (T (b i)) (T (b i)) / B (b i) (b i) := by
    intro i
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, h]
    rfl
  simp only [hd]
  have hnn : ∀ i, 0 ≤ B (T (b i)) (T (b i)) / B (b i) (b i) := by
    intro i
    refine div_nonneg ?_ (hbb i).le
    by_cases h0 : T (b i) = 0
    · rw [h0]; simp
    · exact (hp _ h0).le
  obtain ⟨i, hi⟩ : ∃ i, T (b i) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hT (b.ext fun i => by rw [hcon i]; rfl)
  exact Finset.sum_pos' (fun i _ => hnn i) ⟨i, Finset.mem_univ i, div_pos (hp _ hi) (hbb i)⟩

/-- The trace form is nondegenerate on the span of the operators. -/
lemma trace_nondeg (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (T : Module.End ℚ V)
    (hT : T ∈ Submodule.span ℚ (Set.range ρ))
    (h : ∀ S ∈ Submodule.span ℚ (Set.range ρ), LinearMap.trace ℚ V (T * S) = 0) : T = 0 := by
  have hadj : ∃ S ∈ Submodule.span ℚ (Set.range ρ), ∀ x y, B (T x) y = B x (S y) := by
    clear h
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨g, rfl⟩ := hT
      refine ⟨ρ g⁻¹, Submodule.subset_span ⟨_, rfl⟩, fun x y => ?_⟩
      rw [← hB g x, ← Module.End.mul_apply (ρ g) (ρ g⁻¹), ← map_mul, mul_inv_cancel, map_one]
      rfl
    | zero => exact ⟨0, Submodule.zero_mem _, fun x y => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS, h1⟩ := ha
      obtain ⟨S', hS', h2⟩ := hb
      refine ⟨S + S', Submodule.add_mem _ hS hS', fun x y => ?_⟩
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, h1, h2]
    | smul c a _ ha =>
      obtain ⟨S, hS, h1⟩ := ha
      refine ⟨c • S, Submodule.smul_mem _ _ hS, fun x y => ?_⟩
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, h1]
  obtain ⟨S, hS, h1⟩ := hadj
  by_contra hT0
  exact (trace_pos B hs hp S T h1 hT0).ne' (h S hS)

variable (K : Type) [Field K] [Algebra ℚ K]

/-- The operators after the extension of scalars. -/
noncomputable def bc : G →* Module.End K (K ⊗[ℚ] V) where
  toFun g := (ρ g).baseChange K
  map_one' := by rw [map_one]; exact LinearMap.baseChange_one _ _
  map_mul' g h := by rw [map_mul]; exact LinearMap.baseChange_mul _ _

lemma mem_span_bc {T : Module.End ℚ V} (hT : T ∈ Submodule.span ℚ (Set.range ρ)) :
    T.baseChange K ∈ Submodule.span K (Set.range (bc ρ K)) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨g, rfl⟩ := hT
    exact Submodule.subset_span ⟨g, rfl⟩
  | zero => rw [LinearMap.baseChange_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [LinearMap.baseChange_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have : (c • a).baseChange K = (algebraMap ℚ K c) • a.baseChange K := by
      rw [LinearMap.baseChange_smul, algebraMap_smul]
    rw [this]; exact Submodule.smul_mem _ _ ha

lemma trace_nondeg_K (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (T : Module.End K (K ⊗[ℚ] V))
    (hT : T ∈ Submodule.span K (Set.range (bc ρ K)))
    (h : ∀ S ∈ Submodule.span K (Set.range (bc ρ K)),
      LinearMap.trace K (K ⊗[ℚ] V) (T * S) = 0) : T = 0 := by
  classical
  let A := Submodule.span ℚ (Set.range ρ)
  let b := Module.finBasis ℚ A
  let M : Matrix _ _ ℚ := Matrix.of fun i j => LinearMap.trace ℚ V ((b i).1 * (b j).1)
  have hM : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv0
    let x : A := ∑ i, v i • b i
    have hx : x.1 = 0 := by
      refine trace_nondeg ρ B hs hp hB x.1 x.2 fun S hS => ?_
      have h1 : ∀ j, LinearMap.trace ℚ V (x.1 * (b j).1) = 0 := by
        intro j
        have := congrFun hv j
        rw [Matrix.vecMul, dotProduct] at this
        simp only [x, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_mul, map_sum, smul_mul_assoc,
          map_smul, smul_eq_mul]
        exact this
      have h2 : S = ∑ j, b.repr ⟨S, hS⟩ j • (b j).1 := by
        have := congrArg Subtype.val (b.sum_repr ⟨S, hS⟩)
        rw [Submodule.coe_sum] at this
        exact this.symm
      rw [h2, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_smul_comm, map_smul, h1, smul_zero]
    have hx' : ∑ i, v i • b i = 0 := Subtype.ext hx
    funext i
    exact Fintype.linearIndependent_iff.1 b.linearIndependent v hx' i
  -- `T` is a combination of the extended basis
  have hc : ∃ c : _ → K, T = ∑ i, c i • ((b i).1).baseChange K := by
    have : T ∈ Submodule.span K (Set.range fun i => ((b i).1).baseChange K) := by
      refine (Submodule.span_le.2 ?_) hT
      rintro _ ⟨g, rfl⟩
      have hg : ρ g ∈ A := Submodule.subset_span ⟨g, rfl⟩
      have h2 : ρ g = ∑ j, b.repr ⟨ρ g, hg⟩ j • (b j).1 := by
        have := congrArg Subtype.val (b.sum_repr ⟨ρ g, hg⟩)
        rw [Submodule.coe_sum] at this
        exact this.symm
      have h3 : bc ρ K g = ∑ j, (algebraMap ℚ K (b.repr ⟨ρ g, hg⟩ j)) • ((b j).1).baseChange K := by
        show (ρ g).baseChange K = _
        conv_lhs => rw [h2]
        rw [← LinearMap.baseChangeHom_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.baseChangeHom_apply, LinearMap.baseChange_smul, algebraMap_smul]
      rw [h3]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 this
    exact ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := hc
  have hv : Matrix.vecMul c (M.map (algebraMap ℚ K)) = 0 := by
    funext j
    have := h _ (mem_span_bc ρ K (b j).2)
    rw [hc, Finset.sum_mul, map_sum] at this
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, ← LinearMap.baseChange_mul, LinearMap.trace_baseChange]
    rfl
  have hdet : (M.map (algebraMap ℚ K)).det ≠ 0 := by
    have : (M.map (algebraMap ℚ K)).det = algebraMap ℚ K M.det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact fun h0 => hM ((algebraMap ℚ K).injective (h0.trans (map_zero _).symm))
  have hc0 : c = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  rw [hc, hc0]
  simp

/-- A group of operators such that the trace form is nondegenerate on its span is semisimple. -/
lemma ss_of_trace {K U G : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [Group G] (S : G →* Module.End K U)
    (ht : ∀ T ∈ Submodule.span K (Set.range S),
      (∀ S' ∈ Submodule.span K (Set.range S), LinearMap.trace K U (T * S') = 0) → T = 0) :
    Semisimple fun g => S g := by
  classical
  let A : Subalgebra K (Module.End K U) := Algebra.adjoin K (Set.range S)
  have hA : ∀ T, T ∈ A ↔ T ∈ Submodule.span K (Set.range S) := by
    intro T
    have h1 := Algebra.adjoin_eq_span K (Set.range S)
    have h2 : (Submonoid.closure (Set.range S) : Set (Module.End K U)) =
        Set.range S := by
      rw [← MonoidHom.coe_mrange, Submonoid.closure_eq]
    rw [h2] at h1
    rw [← h1]; rfl
  have : Module.Finite K A :=
    Module.Finite.of_injective A.val.toLinearMap Subtype.val_injective
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have hJ : Ring.jacobson A = ⊥ := by
    rw [eq_bot_iff]
    intro T hT
    have hnil : IsNilpotent (Ring.jacobson A) := IsSemiprimaryRing.isNilpotent
    have h0 : T.1 = 0 := by
      refine ht T.1 ((hA _).1 T.2) fun S' hS => ?_
      have hTS : T * ⟨S', (hA _).2 hS⟩ ∈ Ring.jacobson A := Ideal.mul_mem_right _ _ hT
      obtain ⟨n, hn⟩ := hnil
      have h1 : (T * ⟨S', (hA _).2 hS⟩) ^ n = 0 := by
        have := Ideal.pow_mem_pow hTS n
        rw [hn] at this
        exact this
      have h2 : IsNilpotent (T.1 * S') := ⟨n, congrArg Subtype.val h1⟩
      exact (LinearMap.isNilpotent_trace_of_isNilpotent h2).eq_zero
    exact (Submodule.mem_bot A).2 (Subtype.ext h0)
  have hss : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_iff_jacobson.2 hJ
  have hmod : IsSemisimpleModule A U := inferInstance
  intro W hW
  have hWA : ∀ T ∈ A, ∀ x ∈ W, T x ∈ W := by
    intro T hT0
    have hT := (hA T).1 hT0
    clear hT0
    induction hT using Submodule.span_induction with
    | mem T hT => obtain ⟨g, rfl⟩ := hT; exact hW g
    | zero => intro x _; exact W.zero_mem
    | add a b _ _ ha hb => intro x hx; exact W.add_mem (ha x hx) (hb x hx)
    | smul c a _ ha => intro x hx; exact W.smul_mem c (ha x hx)
  let WA : Submodule A U :=
    { carrier := W, add_mem' := W.add_mem, zero_mem' := W.zero_mem
      smul_mem' := fun T x hx => hWA T.1 T.2 x hx }
  obtain ⟨Z, hZ⟩ := exists_isCompl WA
  let U' : Submodule K U :=
    { carrier := Z, add_mem' := Z.add_mem, zero_mem' := Z.zero_mem
      smul_mem' := fun c x hx => by
        have := Z.smul_mem (algebraMap K A c) hx
        exact this }
  refine ⟨U', fun g x hx => ?_, ?_⟩
  · exact Z.smul_mem (⟨S g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : A) hx
  · rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, Submodule.eq_top_iff']
    refine ⟨fun x h1 h2 => Submodule.disjoint_def.1 hZ.disjoint x h1 h2, fun x => ?_⟩
    have : x ∈ WA ⊔ Z := by rw [hZ.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.1 this
    exact Submodule.mem_sup.2 ⟨y, hy, z, hz, h⟩

lemma three (hs : ∀ x y, B x y = B y x) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    (hB : ∀ g x y, B (ρ g x) (ρ g y) = B x y) : Semisimple fun g => (ρ g).baseChange K :=
  ss_of_trace (bc ρ K) fun T hT h => trace_nondeg_K ρ B K hs hp hB T hT h

end three

end OMA.P44938

open OMA.P44938 in
theorem OMA.solution : type_of% @OMA.S_mo_44938.main :=
  ⟨one, two, fun V G K _ _ _ _ _ _ ρ B hs hp hB => three ρ B K hs hp hB⟩
