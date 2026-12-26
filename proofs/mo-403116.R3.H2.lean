import OMAReductions.R_mo_403116_R3
import Mathlib

/-
Certifies `OMA.R_mo_403116_R3.H2`:
any partial projective resolution `C` of `A = Rep.trivial (ZMod 2) G (ZMod 2)`
that is projective through degree 6 and exact through degree 5 extends to a full
`ProjectiveResolution A` agreeing identically with `C` in degrees `0..6`, by
splicing the standard syzygy resolution `ChainComplex.mk'` starting from `C.d 6 5`.
-/

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : OMA.R_mo_403116_R3.H2 := by
  intro G _ _
  dsimp only
  intro C a h hEpi hExact0 hProj hExact
  let A := Rep.trivial (ZMod 2) G (ZMod 2)
  let succT : ∀ {X₀ X₁ : Rep.{0} (ZMod 2) G} (f : X₁ ⟶ X₀),
      Σ' (X₂ : Rep.{0} (ZMod 2) G) (d : X₂ ⟶ X₁), d ≫ f = 0 :=
    fun f => ⟨Projective.over (kernel f), Projective.π (kernel f) ≫ kernel.ι f, by
      rw [Category.assoc, kernel.condition, comp_zero]⟩
  let T : ChainComplex (Rep.{0} (ZMod 2) G) ℕ :=
    ChainComplex.mk' (C.X 5) (C.X 6) (C.d 6 5) succT
  have hT_d10 : T.d 1 0 = C.d 6 5 :=
    ChainComplex.mk'_d_1_0 (C.X 5) (C.X 6) (C.d 6 5) succT
  have hT_proj : ∀ k : ℕ, Projective (T.X (k + 2)) := fun k =>
    Projective.of_iso (ChainComplex.mk'XIso (C.X 5) (C.X 6) (C.d 6 5) succT k).symm
      (Projective.projective_over _)
  have hT_exact : ∀ k : ℕ, T.ExactAt (k + 1) := by
    intro k
    rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp)]
    let f := T.d (k + 1) k
    have hf0 : (Projective.π (kernel f) ≫ kernel.ι f) ≫ f = 0 := by
      rw [Category.assoc, kernel.condition, comp_zero]
    have hiso : T.sc' (k + 2) (k + 1) k ≅
        ShortComplex.mk (Projective.π (kernel f) ≫ kernel.ι f) f hf0 := by
      refine ShortComplex.isoMk
        (ChainComplex.mk'XIso (C.X 5) (C.X 6) (C.d 6 5) succT k)
        (Iso.refl _) (Iso.refl _) ?_ ?_
      · dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', T, f]
        rw [ChainComplex.mk'_d (C.X 5) (C.X 6) (C.d 6 5) succT k, Category.comp_id]
      · exact (Category.id_comp f).trans (Category.comp_id f).symm
    have hker : (ShortComplex.mk (Projective.π (kernel f) ≫ kernel.ι f) f hf0).Exact := by
      let α : ShortComplex.mk (Projective.π (kernel f) ≫ kernel.ι f) f hf0 ⟶
          ShortComplex.mk (kernel.ι f) f (kernel.condition f) :=
        { τ₁ := Projective.π (kernel f)
          τ₂ := 𝟙 _
          τ₃ := 𝟙 _ }
      rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono α]
      exact ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel f)
    exact (ShortComplex.exact_iff_of_iso hiso).2 hker
  let X : ℕ → Rep.{0} (ZMod 2) G
    | 0 => C.X 0
    | 1 => C.X 1
    | 2 => C.X 2
    | 3 => C.X 3
    | 4 => C.X 4
    | k + 5 => T.X k
  let d : ∀ n : ℕ, X (n + 1) ⟶ X n
    | 0 => C.d 1 0
    | 1 => C.d 2 1
    | 2 => C.d 3 2
    | 3 => C.d 4 3
    | 4 => C.d 5 4
    | k + 5 => T.d (k + 1) k
  have hsq : ∀ n : ℕ, d (n + 1) ≫ d n = 0 := by
    intro n
    match n with
    | 0 => exact C.d_comp_d 2 1 0
    | 1 => exact C.d_comp_d 3 2 1
    | 2 => exact C.d_comp_d 4 3 2
    | 3 => exact C.d_comp_d 5 4 3
    | 4 =>
      change T.d 1 0 ≫ C.d 5 4 = 0
      rw [hT_d10]
      exact C.d_comp_d 6 5 4
    | k + 5 => exact T.d_comp_d (k + 2) (k + 1) k
  let K : ChainComplex (Rep.{0} (ZMod 2) G) ℕ := ChainComplex.of X d hsq
  have hK_d : ∀ n : ℕ, K.d (n + 1) n = d n := fun n => ChainComplex.of_d X d n
  have hK_proj : ∀ n : ℕ, Projective (K.X n) := by
    intro n
    match n with
    | 0 => exact hProj 0 (by omega)
    | 1 => exact hProj 1 (by omega)
    | 2 => exact hProj 2 (by omega)
    | 3 => exact hProj 3 (by omega)
    | 4 => exact hProj 4 (by omega)
    | 5 => exact hProj 5 (by omega)
    | 6 => exact hProj 6 (by omega)
    | k + 7 => exact hT_proj k
  have hK_exact : ∀ n : ℕ, K.ExactAt (n + 1) := by
    intro n
    rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
    match n with
    | 0 =>
      have hC := (HomologicalComplex.exactAt_iff' C 2 1 0 (by simp) (by simp)).1 (hExact 0 (by omega))
      have hiso : K.sc' 2 1 0 ≅ C.sc' 2 1 0 :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; rw [hK_d 1]; simp [d])
          (by dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; rw [hK_d 0]; simp [d])
      exact (ShortComplex.exact_iff_of_iso hiso).2 hC
    | 1 =>
      have hC := (HomologicalComplex.exactAt_iff' C 3 2 1 (by simp) (by simp)).1 (hExact 1 (by omega))
      have hiso : K.sc' 3 2 1 ≅ C.sc' 3 2 1 :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; rw [hK_d 2]; simp [d])
          (by dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; rw [hK_d 1]; simp [d])
      exact (ShortComplex.exact_iff_of_iso hiso).2 hC
    | 2 =>
      have hC := (HomologicalComplex.exactAt_iff' C 4 3 2 (by simp) (by simp)).1 (hExact 2 (by omega))
      have hiso : K.sc' 4 3 2 ≅ C.sc' 4 3 2 :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; rw [hK_d 3]; simp [d])
          (by dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; rw [hK_d 2]; simp [d])
      exact (ShortComplex.exact_iff_of_iso hiso).2 hC
    | 3 =>
      have hC := (HomologicalComplex.exactAt_iff' C 5 4 3 (by simp) (by simp)).1 (hExact 3 (by omega))
      have hiso : K.sc' 5 4 3 ≅ C.sc' 5 4 3 :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            exact (congrArg (fun f : C.X 5 ⟶ C.X 4 => f ≫ 𝟙 (C.X 4)) (hK_d 4)).trans
              ((Category.comp_id (C.d 5 4)).trans (Category.id_comp (C.d 5 4)).symm))
          (by
            exact (congrArg (fun f : C.X 4 ⟶ C.X 3 => f ≫ 𝟙 (C.X 3)) (hK_d 3)).trans
              ((Category.comp_id (C.d 4 3)).trans (Category.id_comp (C.d 4 3)).symm))
      exact (ShortComplex.exact_iff_of_iso hiso).2 hC
    | 4 =>
      have hC := (HomologicalComplex.exactAt_iff' C 6 5 4 (by simp) (by simp)).1 (hExact 4 (by omega))
      have h5 : (K.d 6 5 : C.X 6 ⟶ C.X 5) = C.d 6 5 := (hK_d 5).trans hT_d10
      have hiso : K.sc' 6 5 4 ≅ C.sc' 6 5 4 :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by
            exact (congrArg (fun f : C.X 6 ⟶ C.X 5 => f ≫ 𝟙 (C.X 5)) h5).trans
              ((Category.comp_id (C.d 6 5)).trans (Category.id_comp (C.d 6 5)).symm))
          (by
            exact (congrArg (fun f : C.X 5 ⟶ C.X 4 => f ≫ 𝟙 (C.X 4)) (hK_d 4)).trans
              ((Category.comp_id (C.d 5 4)).trans (Category.id_comp (C.d 5 4)).symm))
      exact (ShortComplex.exact_iff_of_iso hiso).2 hC
    | k + 5 =>
      have hT := (HomologicalComplex.exactAt_iff' T (k + 2) (k + 1) k (by simp) (by simp)).1 (hT_exact k)
      have hiso : K.sc' (k + 7) (k + 6) (k + 5) ≅ T.sc' (k + 2) (k + 1) k :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; rw [hK_d (k + 6)]; simp [d])
          (by dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; rw [hK_d (k + 5)]; simp [d])
      exact (ShortComplex.exact_iff_of_iso hiso).2 hT
  have ha_sq : K.d 1 0 ≫ a = 0 := by
    rw [hK_d 0]
    exact h
  let πK : K ⟶ (ChainComplex.single₀ (Rep.{0} (ZMod 2) G)).obj A :=
    (ChainComplex.toSingle₀Equiv K A).symm ⟨a, ha_sq⟩
  have hqiso : QuasiIso πK := by
    refine ⟨fun n => ?_⟩
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · dsimp [πK]
        refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hExact0, hEpi⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · exact (congrArg (fun f : C.X 1 ⟶ C.X 0 => f ≫ 𝟙 (C.X 0)) (hK_d 0)).trans
            ((Category.comp_id (C.d 1 0)).trans (Category.id_comp (C.d 1 0)).symm)
        · exact (Category.comp_id a).trans (Category.id_comp a).symm
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt' _ (n + 1) (ChainComplex.exactAt_succ_single_obj _ _)]
      exact hK_exact n
  let P : ProjectiveResolution A :=
    { complex := K
      projective := hK_proj
      π := πK
      quasiIso := hqiso }
  let e : ∀ i : ℕ, P.complex.X i ⟶ C.X i
    | 0 => 𝟙 (C.X 0)
    | 1 => 𝟙 (C.X 1)
    | 2 => 𝟙 (C.X 2)
    | 3 => 𝟙 (C.X 3)
    | 4 => 𝟙 (C.X 4)
    | 5 => 𝟙 (C.X 5)
    | 6 => 𝟙 (C.X 6)
    | _ + 7 => 0
  refine ⟨P, e, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 | 1 | 2 | 3 | 4 => exact inferInstance
    | 5 => exact ⟨⟨𝟙 (C.X 5), Category.id_comp (𝟙 (C.X 5)), Category.id_comp (𝟙 (C.X 5))⟩⟩
    | 6 => exact ⟨⟨𝟙 (C.X 6), Category.id_comp (𝟙 (C.X 6)), Category.id_comp (𝟙 (C.X 6))⟩⟩
    | _ + 7 => omega
  · intro i hi
    match i with
    | 0 =>
      change K.d 1 0 ≫ 𝟙 (C.X 0) = 𝟙 (C.X 1) ≫ C.d 1 0
      rw [hK_d 0]
      exact (Category.comp_id (C.d 1 0)).trans (Category.id_comp (C.d 1 0)).symm
    | 1 =>
      change K.d 2 1 ≫ 𝟙 (C.X 1) = 𝟙 (C.X 2) ≫ C.d 2 1
      rw [hK_d 1]
      exact (Category.comp_id (C.d 2 1)).trans (Category.id_comp (C.d 2 1)).symm
    | 2 =>
      change K.d 3 2 ≫ 𝟙 (C.X 2) = 𝟙 (C.X 3) ≫ C.d 3 2
      rw [hK_d 2]
      exact (Category.comp_id (C.d 3 2)).trans (Category.id_comp (C.d 3 2)).symm
    | 3 =>
      change K.d 4 3 ≫ 𝟙 (C.X 3) = 𝟙 (C.X 4) ≫ C.d 4 3
      rw [hK_d 3]
      exact (Category.comp_id (C.d 4 3)).trans (Category.id_comp (C.d 4 3)).symm
    | 4 =>
      change K.d 5 4 ≫ 𝟙 (C.X 4) = 𝟙 (C.X 5) ≫ C.d 5 4
      rw [hK_d 4]
      exact (Category.comp_id (C.d 5 4)).trans (Category.id_comp (C.d 5 4)).symm
    | 5 =>
      have h5 : (K.d 6 5 : C.X 6 ⟶ C.X 5) = C.d 6 5 := (hK_d 5).trans hT_d10
      exact (congrArg (fun f : C.X 6 ⟶ C.X 5 => f ≫ 𝟙 (C.X 5)) h5).trans
        ((Category.comp_id (C.d 6 5)).trans (Category.id_comp (C.d 6 5)).symm)
    | _ + 6 => omega
