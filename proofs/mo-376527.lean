import OMAStatements.S_mo_376527

namespace OMA.P_mo_376527

open OMA.S_mo_376527 CategoryTheory TensorProduct

section center

variable {R S : Type} [CommRing R] [CommRing S]

/-- The multiplication by a scalar as an endomorphism of a module. -/
def sc (a : R) (M : ModuleCat.{0} R) : M ⟶ M := ModuleCat.ofHom (LinearMap.lsmul R M a)

lemma sc_apply (a : R) (M : ModuleCat.{0} R) (m : M) : (sc a M).hom m = a • m := rfl

lemma sc_nat (a : R) {M N : ModuleCat.{0} R} (f : M ⟶ N) : sc a M ≫ f = f ≫ sc a N := by
  ext m
  exact f.hom.map_smul a m

lemma sc_mul (a b : R) (M : ModuleCat.{0} R) : sc (a * b) M = sc b M ≫ sc a M := by
  ext m
  exact mul_smul a b m

lemma sc_add (a b : R) (M : ModuleCat.{0} R) : sc (a + b) M = sc a M + sc b M := by
  ext m
  exact add_smul a b m

lemma sc_inj {a b : R} (h : sc a (ModuleCat.of R R) = sc b (ModuleCat.of R R)) : a = b := by
  have h1 := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f.hom (1 : R)) h
  have h2 : a • (1 : R) = b • (1 : R) := h1
  simpa using h2

/-- A natural endomorphism of all modules is the multiplication by a scalar. -/
lemma natural_eq (z : ∀ M : ModuleCat.{0} R, M ⟶ M) (hz : ∀ (M N : ModuleCat.{0} R) (f : M ⟶ N), z M ≫ f = f ≫ z N) :
    ∃ a : R, ∀ M, z M = sc a M := by
  refine ⟨(z (ModuleCat.of R R)).hom (1 : R), fun M => ?_⟩
  ext m
  let f : ModuleCat.of R R ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
  have h := congrArg (fun g : ModuleCat.of R R ⟶ M => g.hom (1 : R)) (hz _ _ f)
  have h1 : f.hom ((z (ModuleCat.of R R)).hom (1 : R)) = (z M).hom (f.hom (1 : R)) := h
  have h2 : f.hom (1 : R) = m := one_smul R m
  rw [h2] at h1
  rw [← h1]
  rfl

/-- An equivalence of module categories transports scalars. -/
lemma transport (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) (a : R) : ∃ s : S, ∀ M, e.functor.map (sc a M) = sc s (e.functor.obj M) := by
  obtain ⟨s, hs⟩ := natural_eq (R := S)
    (fun N => e.counitInv.app N ≫ e.functor.map (sc a (e.inverse.obj N)) ≫ e.counit.app N) (by
      intro M N f
      have h1 := e.counit.naturality f
      have h2 := e.counitInv.naturality f
      simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h1 h2
      rw [Category.assoc, Category.assoc, ← h1, ← Category.assoc (e.functor.map _), ← e.functor.map_comp, sc_nat,
        e.functor.map_comp, Category.assoc, ← Category.assoc, ← h2, Category.assoc])
  refine ⟨s, fun M => ?_⟩
  rw [← hs]
  have h := e.counit.naturality (e.functor.map (sc a M))
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h
  have h3 : e.inverse.map (e.functor.map (sc a M)) = sc a (e.inverse.obj (e.functor.obj M)) := by
    have h4 := e.unit.naturality (sc a M)
    simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h4
    rw [sc_nat] at h4
    exact ((cancel_epi (e.unit.app M)).1 h4).symm
  rw [h3] at h
  rw [h, ← Category.assoc]
  have h5 : e.counitInv.app (e.functor.obj M) ≫ e.counit.app (e.functor.obj M) = 𝟙 _ := (e.counitIso.app (e.functor.obj M)).inv_hom_id
  exact ((congrArg (fun g => g ≫ e.functor.map (sc a M)) h5).trans (Category.id_comp _)).symm

lemma sc_inj_obj (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) {s t : S}
    (h : ∀ M, sc s (e.functor.obj M) = sc t (e.functor.obj M)) : s = t := by
  apply sc_inj
  have h1 := h (e.inverse.obj (ModuleCat.of S S))
  have h2 := sc_nat s (e.counit.app (ModuleCat.of S S))
  have h3 := sc_nat t (e.counit.app (ModuleCat.of S S))
  have h4 : sc s (e.functor.obj (e.inverse.obj (ModuleCat.of S S))) ≫ e.counit.app (ModuleCat.of S S) =
      sc t (e.functor.obj (e.inverse.obj (ModuleCat.of S S))) ≫ e.counit.app (ModuleCat.of S S) := by rw [h1]
  exact (cancel_epi (e.counit.app (ModuleCat.of S S))).1 (h2.symm.trans (h4.trans h3))

theorem ring_of_equiv (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) : Nonempty (R ≃+* S) := by
  have : e.functor.Additive := e.functor.additive_of_preserves_binary_products
  choose φ hφ using transport e
  let F : R →+* S := RingHom.mk'
    { toFun := φ
      map_one' := sc_inj_obj e fun M => by
        rw [← hφ]
        have h1 : sc (1 : R) M = 𝟙 M := by ext m; exact one_smul R m
        have h2 : sc (1 : S) (e.functor.obj M) = 𝟙 _ := by ext m; exact one_smul S m
        rw [h1, h2, e.functor.map_id]
      map_mul' := fun a b => sc_inj_obj e fun M => by
        rw [← hφ, sc_mul, sc_mul, e.functor.map_comp, hφ, hφ] }
    (fun a b => sc_inj_obj e fun M => by
      show sc (φ (a + b)) _ = sc (φ a + φ b) _
      rw [← hφ, sc_add, sc_add, e.functor.map_add, hφ, hφ])
  refine ⟨RingEquiv.ofBijective F ⟨fun a b h => ?_, fun s => ?_⟩⟩
  · have h' : φ a = φ b := h
    apply sc_inj
    apply e.functor.map_injective
    rw [hφ, hφ, h']
  · obtain ⟨a, ha⟩ := transport e.symm s
    refine ⟨a, sc_inj_obj e fun M => ?_⟩
    show sc (φ a) _ = _
    rw [← hφ]
    apply e.inverse.map_injective
    have h1 : e.inverse.map (sc s (e.functor.obj M)) = sc a (e.inverse.obj (e.functor.obj M)) := ha _
    rw [h1]
    have h4 := e.unit.naturality (sc a M)
    simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at h4
    rw [sc_nat] at h4
    exact ((cancel_epi (e.unit.app M)).1 h4).symm

end center

section kernels

variable {k X Y Z : Type} [Field k]

lemma dim_apply (K : Kernel k X Y) (x : X) (y : Y) : dimMatrix K x y = (Module.finrank k (K x y) : ℤ) := rfl

lemma iso_iff (K L : Kernel k X Y) : KernelIso K L ↔ dimMatrix K = dimMatrix L := by
  constructor
  · intro h
    ext x y
    obtain ⟨i⟩ := h x y
    rw [dim_apply, dim_apply, (FGModuleCat.isoToLinearEquiv i).finrank_eq]
  · intro h x y
    have h1 := congrFun (congrFun h x) y
    rw [dim_apply, dim_apply] at h1
    have h2 : Module.finrank k (K x y) = Module.finrank k (L x y) := by exact_mod_cast h1
    obtain ⟨i⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h2
    exact ⟨i.toFGModuleCatIso⟩

lemma dim_sum (K L : Kernel k X Y) : dimMatrix (directSum K L) = dimMatrix K + dimMatrix L := by
  ext x y
  rw [Matrix.add_apply, dim_apply, dim_apply, dim_apply]
  have : Module.finrank k (directSum K L x y) = Module.finrank k (K x y) + Module.finrank k (L x y) :=
    Module.finrank_prod
  rw [this]
  push_cast
  rfl

/-- The kernel with given dimensions. -/
noncomputable def std (n : X → Y → ℕ) : Kernel k X Y := fun x y => FGModuleCat.of k (Fin (n x y) → k)

lemma dim_std (n : X → Y → ℕ) : dimMatrix (std (k := k) n) = Matrix.of fun x y => (n x y : ℤ) := by
  ext x y
  have : Module.finrank k (std (k := k) n x y) = n x y := Module.finrank_fin_fun k
  rw [dim_apply, this]
  rfl

theorem universal {A : Type} [AddCommGroup A] (χ : Kernel k X Y → A) (hχ : IsAdditiveInvariant χ) :
    ∃! φ : Matrix X Y ℤ →+ A, ∀ K, χ K = φ (dimMatrix K) := by
  obtain ⟨hiso, hadd⟩ := hχ
  have hdim : ∀ K L, dimMatrix K = dimMatrix L → χ K = χ L := fun K L h => hiso K L ((iso_iff K L).2 h)
  let ψ : (X → Y → ℕ) → A := fun n => χ (std n)
  have hψ : ∀ m n, ψ (m + n) = ψ m + ψ n := by
    intro m n
    show χ _ = χ _ + χ _
    rw [← hadd]
    apply hdim
    rw [dim_sum, dim_std, dim_std, dim_std]
    ext x y
    show ((m x y + n x y : ℕ) : ℤ) = (m x y : ℤ) + (n x y : ℤ)
    push_cast
    rfl
  have h0 : ψ 0 = 0 := by
    have := hψ 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  let pos : Matrix X Y ℤ → X → Y → ℕ := fun M x y => (M x y).toNat
  let φ : Matrix X Y ℤ →+ A := AddMonoidHom.mk' (fun M => ψ (pos M) - ψ (pos (-M))) (by
    intro M N
    have h : pos (M + N) + (pos (-M) + pos (-N)) = pos (-(M + N)) + (pos M + pos N) := by
      funext x y
      show (M x y + N x y).toNat + ((-(M x y)).toNat + (-(N x y)).toNat) =
        (-(M x y + N x y)).toNat + ((M x y).toNat + (N x y).toNat)
      omega
    have h' := congrArg ψ h
    rw [hψ, hψ, hψ, hψ] at h'
    rw [sub_add_sub_comm, sub_eq_sub_iff_add_eq_add, h']
    abel)
  refine ⟨φ, fun K => ?_, ?_⟩
  · show χ K = ψ (pos (dimMatrix K)) - ψ (pos (-dimMatrix K))
    have h1 : pos (-dimMatrix K) = 0 := by
      funext x y
      show (-(Module.finrank k (K x y) : ℤ)).toNat = 0
      omega
    rw [h1, h0, sub_zero]
    apply hdim
    rw [dim_std]
    ext x y
    show (Module.finrank k (K x y) : ℤ) = (((Module.finrank k (K x y) : ℤ).toNat : ℕ) : ℤ)
    rfl
  · intro φ' h
    ext M
    have hM : M = (Matrix.of fun x y => (pos M x y : ℤ)) - Matrix.of fun x y => (pos (-M) x y : ℤ) := by
      ext x y
      show M x y = (((M x y).toNat : ℕ) : ℤ) - (((-(M x y)).toNat : ℕ) : ℤ)
      omega
    show φ' M = ψ (pos M) - ψ (pos (-M))
    conv_lhs => rw [hM]
    rw [map_sub, ← dim_std (k := k), ← dim_std (k := k), ← h, ← h]

lemma dim_conv [Fintype Y] (K : Kernel k X Y) (L : Kernel k Y Z) :
    dimMatrix (convolution K L) = dimMatrix K * dimMatrix L := by
  ext x z
  rw [Matrix.mul_apply, dim_apply]
  have : Module.finrank k (convolution K L x z) = ∑ y, Module.finrank k (K x y) * Module.finrank k (L y z) := by
    have h1 : Module.finrank k (convolution K L x z) = ∑ y, Module.finrank k (K x y ⊗[k] L y z) :=
      Module.finrank_pi_fintype k
    rw [h1]
    exact Finset.sum_congr rfl fun y _ => Module.finrank_tensorProduct
  rw [this]
  push_cast
  rfl

end kernels

end OMA.P_mo_376527

open OMA.S_mo_376527 OMA.P_mo_376527 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_376527.main := by
  refine ⟨fun R S _ _ => ⟨fun ⟨e⟩ => ring_of_equiv e, fun ⟨e⟩ => ⟨ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.symm⟩⟩, ?_⟩
  intro k X Y Z _ _ _ _
  exact ⟨iso_iff, ⟨fun K L h => (iso_iff K L).1 h, dim_sum⟩, fun A _ χ h => universal χ h, dim_conv⟩
