import OMAStatements.S_mo_284023

/-!
Source: https://mathoverflow.net/questions/284023
Credit: @Kay0k1

The comparison map between the Serre functors is defined by the trace pairing. Its iterates carry the
products of one ring to the products of the other.
-/

open CategoryTheory

namespace OMA.S_mo_284023

section Comparison

variable {k : Type*} [Field k] {C D : Type*} [Category C] [Category D] [Preadditive C]
  [Preadditive D] [Linear k C] [Linear k D]

lemma sep (s : Serre k C) {X Y : C} {h h' : Y ⟶ s.S.obj X}
    (H : ∀ g, s.dual X Y g h = s.dual X Y g h') : h = h' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff k (h - h')).1 fun f => ?_
  obtain ⟨g, rfl⟩ := (s.dual X Y).surjective f
  rw [map_sub, H g, sub_self]

lemma rep (s : Serre k C) {X Y : C} (l : (X ⟶ Y) →ₗ[k] k) :
    ∃ h : Y ⟶ s.S.obj X, ∀ g, s.dual X Y g h = l g := by
  haveI := s.finite Y (s.S.obj X)
  refine ⟨(Module.evalEquiv k (Y ⟶ s.S.obj X)).symm (l ∘ₗ (s.dual X Y).symm.toLinearMap),
    fun g => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  simp

lemma dual_one (s : Serre k C) {X Y : C} (g : X ⟶ Y) (h : Y ⟶ s.S.obj X) :
    s.dual X Y g h = s.dual X X (𝟙 X) (g ≫ h) := by
  rw [← s.right, Category.id_comp]

variable (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k]

variable (k) in
/-- The functor on Hom spaces as a linear equivalence. -/
noncomputable def homE (X Y : C) : (X ⟶ Y) ≃ₗ[k] (F.obj X ⟶ F.obj Y) :=
  LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩

lemma homE_apply {X Y : C} (f : X ⟶ Y) : homE k F X Y f = F.map f := rfl

lemma exists_theta (s : Serre k C) (t : Serre k D) (X : C) :
    ∃ θ : F.obj (s.S.obj X) ⟶ t.S.obj (F.obj X), ∀ (Y : C) (g : X ⟶ Y) (h : Y ⟶ s.S.obj X),
      t.dual (F.obj X) (F.obj Y) (F.map g) (F.map h ≫ θ) = s.dual X Y g h := by
  obtain ⟨θ, hθ⟩ := rep t (X := F.obj X) (Y := F.obj (s.S.obj X))
    ((s.dual X X (𝟙 X)) ∘ₗ (homE k F X (s.S.obj X)).symm.toLinearMap)
  refine ⟨θ, fun Y g h => ?_⟩
  rw [← t.right, ← F.map_comp, hθ, dual_one s g h, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← homE_apply (k := k), LinearEquiv.symm_apply_apply]

lemma theta_iso (s : Serre k C) (t : Serre k D) (X : C)
    (θ : F.obj (s.S.obj X) ⟶ t.S.obj (F.obj X))
    (hθ : ∀ (Y : C) (g : X ⟶ Y) (h : Y ⟶ s.S.obj X),
      t.dual (F.obj X) (F.obj Y) (F.map g) (F.map h ≫ θ) = s.dual X Y g h) : IsIso θ := by
  have inj : ∀ {Y : C} (h h' : Y ⟶ s.S.obj X), F.map h ≫ θ = F.map h' ≫ θ → h = h' := by
    intro Y h h' H
    refine sep s fun g => ?_
    rw [← hθ, ← hθ, H]
  have surj : ∀ {Y : C} (m : F.obj Y ⟶ t.S.obj (F.obj X)), ∃ h : Y ⟶ s.S.obj X,
      F.map h ≫ θ = m := by
    intro Y m
    obtain ⟨h, hh⟩ := rep s (X := X) (Y := Y)
      ((LinearMap.applyₗ m) ∘ₗ (t.dual (F.obj X) (F.obj Y)).toLinearMap ∘ₗ F.mapLinearMap k)
    refine ⟨h, sep t fun g => ?_⟩
    obtain ⟨g, rfl⟩ := F.map_surjective g
    rw [hθ, hh]
    rfl
  let Y := F.objPreimage (t.S.obj (F.obj X))
  let e : F.obj Y ≅ t.S.obj (F.obj X) := F.objObjPreimageIso _
  obtain ⟨h, hh⟩ := surj e.hom
  have h1 : (e.inv ≫ F.map h) ≫ θ = 𝟙 _ := by rw [Category.assoc, hh, e.inv_hom_id]
  refine ⟨e.inv ≫ F.map h, ?_, h1⟩
  obtain ⟨p, hp⟩ := F.map_surjective (θ ≫ e.inv ≫ F.map h)
  have h2 : p = 𝟙 _ := inj _ _ (by
    rw [hp, Category.assoc, h1, F.map_id, Category.comp_id, Category.id_comp])
  rw [← hp, h2, F.map_id]

theorem serre_comm (s : Serre k C) (t : Serre k D) : Nonempty (s.S ⋙ F ≅ F ⋙ t.S) := by
  choose θ hθ using exists_theta F s t
  haveI : ∀ X, IsIso (θ X) := fun X => theta_iso F s t X (θ X) (hθ X)
  refine ⟨NatIso.ofComponents (fun X => asIso (θ X)) ?_⟩
  intro X X₁ f
  change F.map (s.S.map f) ≫ θ X₁ = θ X ≫ t.S.map (F.map f)
  refine sep t fun g => ?_
  obtain ⟨g, rfl⟩ := F.map_surjective g
  have h1 : t.dual (F.obj X₁) (F.obj (s.S.obj X)) (F.map g) (θ X ≫ t.S.map (F.map f))
      = s.dual X (s.S.obj X) (f ≫ g) (𝟙 _) := by
    rw [← t.left, ← F.map_comp, ← hθ X _ (f ≫ g) (𝟙 _), F.map_id, Category.id_comp]
  rw [hθ, h1, s.left, Category.id_comp]

end Comparison

section Powers

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {T : C ⥤ C} {T' : D ⥤ D}

/-- The comparison of the powers. -/
def Th (θ : T ⋙ F ≅ F ⋙ T') : ∀ (m : ℕ) (X : C),
    F.obj ((pow T m).obj X) ≅ (pow T' m).obj (F.obj X)
  | 0, _ => Iso.refl _
  | m + 1, X => θ.app ((pow T m).obj X) ≪≫ T'.mapIso (Th θ m X)

lemma Th_nat (θ : T ⋙ F ≅ F ⋙ T') (m : ℕ) {X Y : C} (f : X ⟶ Y) :
    F.map ((pow T m).map f) ≫ (Th θ m Y).hom = (Th θ m X).hom ≫ (pow T' m).map (F.map f) := by
  induction m with
  | zero =>
    change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
    rw [Category.comp_id, Category.id_comp]
  | succ m ih =>
    change F.map (T.map ((pow T m).map f)) ≫ (θ.hom.app _ ≫ T'.map (Th θ m Y).hom)
      = (θ.hom.app _ ≫ T'.map (Th θ m X).hom) ≫ T'.map ((pow T' m).map (F.map f))
    have h1 : F.map (T.map ((pow T m).map f)) ≫ θ.hom.app _
        = θ.hom.app _ ≫ T'.map (F.map ((pow T m).map f)) := θ.hom.naturality ((pow T m).map f)
    rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← T'.map_comp, ← T'.map_comp, ih]

lemma Th_add (θ : T ⋙ F ≅ F ⋙ T') (b : ℕ) (X : C) (a : ℕ) :
    F.map (powAdd T b X a).hom ≫ (Th θ a ((pow T b).obj X)).hom ≫ (pow T' a).map (Th θ b X).hom
      = (Th θ (b + a) X).hom ≫ (powAdd T' b (F.obj X) a).hom := by
  induction a with
  | zero =>
    change F.map (𝟙 _) ≫ 𝟙 _ ≫ (Th θ b X).hom = (Th θ b X).hom ≫ 𝟙 _
    rw [F.map_id, Category.id_comp, Category.id_comp, Category.comp_id]
  | succ a ih =>
    change F.map (T.map (powAdd T b X a).hom) ≫
        (θ.hom.app _ ≫ T'.map (Th θ a ((pow T b).obj X)).hom) ≫
          T'.map ((pow T' a).map (Th θ b X).hom)
      = (θ.hom.app _ ≫ T'.map (Th θ (b + a) X).hom) ≫ T'.map (powAdd T' b (F.obj X) a).hom
    have h1 : F.map (T.map (powAdd T b X a).hom) ≫ θ.hom.app _
        = θ.hom.app _ ≫ T'.map (F.map (powAdd T b X a).hom) :=
      θ.hom.naturality (powAdd T b X a).hom
    rw [Category.assoc, Category.assoc, ← T'.map_comp, ← T'.map_comp, ← ih, ← Category.assoc, h1,
      Category.assoc, ← T'.map_comp]

lemma Th_nat_inv (θ : T ⋙ F ≅ F ⋙ T') (m : ℕ) {X Y : C} (f : X ⟶ Y) :
    (Th θ m X).inv ≫ F.map ((pow T m).map f) = (pow T' m).map (F.map f) ≫ (Th θ m Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← Th_nat, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

lemma anti_key (θ : T ⋙ F ≅ F ⋙ T') {L : C} {a b : ℕ} (x : (pow T a).obj L ⟶ L)
    (y : (pow T b).obj L ⟶ L) :
    (Th θ (b + a) L).inv ≫ F.map (antiMul T x y)
      = antiMul T' ((Th θ a L).inv ≫ F.map x) ((Th θ b L).inv ≫ F.map y) := by
  have h1 : (powAdd T' b (F.obj L) a).hom = (Th θ (b + a) L).inv ≫
      F.map (powAdd T b L a).hom ≫ (Th θ a ((pow T b).obj L)).hom ≫
        (pow T' a).map (Th θ b L).hom := by
    rw [Th_add, Iso.inv_hom_id_assoc]
  unfold antiMul
  rw [h1, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  congr 2
  rw [← Category.assoc ((pow T' a).map (Th θ b L).hom), ← (pow T' a).map_comp,
    Iso.hom_inv_id_assoc, ← Category.assoc ((pow T' a).map (F.map y)), ← Th_nat_inv,
    Category.assoc, Iso.hom_inv_id_assoc]

lemma can_key (θ : T ⋙ F ≅ F ⋙ T') {L : C} {a b : ℕ} (x : L ⟶ (pow T a).obj L)
    (y : L ⟶ (pow T b).obj L) :
    F.map (canMul T x y) ≫ (Th θ (b + a) L).hom
      = canMul T' (F.map x ≫ (Th θ a L).hom) (F.map y ≫ (Th θ b L).hom) := by
  have h1 : F.map (powAdd T b L a).inv ≫ (Th θ (b + a) L).hom
      = (Th θ a ((pow T b).obj L)).hom ≫ (pow T' a).map (Th θ b L).hom ≫
        (powAdd T' b (F.obj L) a).inv := by
    rw [← cancel_mono (powAdd T' b (F.obj L) a).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← Th_add, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  unfold canMul
  rw [F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [h1, ← Category.assoc (F.map ((pow T a).map y)), Th_nat, (pow T' a).map_comp]
  simp only [Category.assoc]

end Powers

end OMA.S_mo_284023

open OMA.S_mo_284023 in
theorem OMA.solution : type_of% @OMA.S_mo_284023.main := by
  intro k _ C D _ _ _ _ _ _ _ _ s t F _ _ _ _
  have h0 := serre_comm F s t
  refine ⟨h0, fun n L => ?_⟩
  obtain ⟨σ⟩ := h0
  let θ : s.twist n ⋙ F ≅ F ⋙ t.twist n :=
    NatIso.ofComponents (fun X => (F.commShiftIso (-n)).app (s.S.obj X) ≪≫
      (shiftFunctor D (-n)).mapIso (σ.app X)) (by
        intro X Y f
        change F.map ((shiftFunctor C (-n)).map (s.S.map f)) ≫
            ((F.commShiftIso (-n)).hom.app (s.S.obj Y) ≫ (shiftFunctor D (-n)).map (σ.hom.app Y))
          = ((F.commShiftIso (-n)).hom.app (s.S.obj X) ≫ (shiftFunctor D (-n)).map (σ.hom.app X)) ≫
            (shiftFunctor D (-n)).map (t.S.map (F.map f))
        have h1 : F.map ((shiftFunctor C (-n)).map (s.S.map f)) ≫
            (F.commShiftIso (-n)).hom.app (s.S.obj Y)
          = (F.commShiftIso (-n)).hom.app (s.S.obj X) ≫
            (shiftFunctor D (-n)).map (F.map (s.S.map f)) :=
          (F.commShiftIso (-n)).hom.naturality (s.S.map f)
        have h2 : F.map (s.S.map f) ≫ σ.hom.app Y = σ.hom.app X ≫ t.S.map (F.map f) :=
          σ.hom.naturality f
        rw [← Category.assoc, h1, Category.assoc, Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, h2])
  constructor
  · let φ : ∀ m, ((pow (s.twist n) m).obj L ⟶ L) ≃ₗ[k]
        ((pow (t.twist n) m).obj (F.obj L) ⟶ F.obj L) := fun m =>
      (homE k F _ _).trans (Linear.homCongr k (Th θ m L) (Iso.refl _))
    have hφ : ∀ m x, φ m x = (Th θ m L).inv ≫ F.map x := by
      intro m x
      change ((Th θ m L).inv ≫ F.map x) ≫ 𝟙 _ = _
      rw [Category.comp_id]
    refine ⟨φ, ?_, fun a b x y => ?_⟩
    · refine (hφ 0 (𝟙 L)).trans ?_
      change 𝟙 _ ≫ F.map (𝟙 L) = 𝟙 _
      rw [Category.id_comp, F.map_id]
    · rw [hφ, hφ, hφ]
      exact anti_key θ x y
  · let φ : ∀ m, (L ⟶ (pow (s.twist n) m).obj L) ≃ₗ[k]
        (F.obj L ⟶ (pow (t.twist n) m).obj (F.obj L)) := fun m =>
      (homE k F _ _).trans (Linear.homCongr k (Iso.refl _) (Th θ m L))
    have hφ : ∀ m x, φ m x = F.map x ≫ (Th θ m L).hom := by
      intro m x
      change (𝟙 _ ≫ F.map x) ≫ (Th θ m L).hom = _
      rw [Category.id_comp]
    refine ⟨φ, ?_, fun a b x y => ?_⟩
    · refine (hφ 0 (𝟙 L)).trans ?_
      change F.map (𝟙 L) ≫ 𝟙 _ = 𝟙 _
      rw [Category.comp_id, F.map_id]
    · rw [hφ, hφ, hφ]
      exact can_key θ x y
