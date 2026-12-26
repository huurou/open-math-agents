import OMAStatements.S_mo_145749

open OMA.S_mo_145749 CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

theorem OMA.solution : type_of% @OMA.S_mo_145749.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1a) Q-linearization preserves bijectivity
    intro H₁ H₂ _ _ φ hbij
    let e : H₁ ≃ₗ[ℤ] H₂ :=
      LinearEquiv.ofBijective φ.toIntLinearMap hbij
    have heq : LinearMap.lTensor ℚ φ.toIntLinearMap =
        (LinearEquiv.lTensor ℚ e).toLinearMap := by
      ext q h
      rfl
    rw [heq]
    exact (LinearEquiv.lTensor ℚ e).bijective
  · -- (1b) Isogenies become two-sided units in Q ⊗_Z R
    intro R _ f g n hn hfg hgf
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    constructor
    · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hfg]
      have hcast : (n : R) = (n : ℤ) • (1 : R) := by simp
      rw [hcast, TensorProduct.tmul_smul]
      change ((n : ℤ) • (n : ℚ)⁻¹) ⊗ₜ[ℤ] (1 : R) = (1 : ℚ) ⊗ₜ[ℤ] (1 : R)
      rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hn0]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hgf]
      have hcast : (n : R) = (n : ℤ) • (1 : R) := by simp
      rw [hcast, TensorProduct.tmul_smul]
      change ((n : ℤ) • (n : ℚ)⁻¹) ⊗ₜ[ℤ] (1 : R) = (1 : ℚ) ⊗ₜ[ℤ] (1 : R)
      rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ hn0]
  · -- (2) Kernel closure ↔ Idempotent-completeness ↔ Cokernel closure
    intro B _ _ _ _ hsplitK hsplitC P hIso
    constructor
    · -- ClosedUnderKernels P ↔ IdempotentComplete P
      constructor
      · intro hK X e hX he
        let ι : kernel (𝟙 X - e) ⟶ X := kernel.ι (𝟙 X - e)
        have hcomp : e ≫ (𝟙 X - e) = 0 := by
          rw [Preadditive.comp_sub, Category.comp_id, he, sub_self]
        let r : X ⟶ kernel (𝟙 X - e) := kernel.lift (𝟙 X - e) e hcomp
        have hri : r ≫ ι = e := kernel.lift_ι (𝟙 X - e) e hcomp
        have hir : ι ≫ r = 𝟙 (kernel (𝟙 X - e)) := by
          rw [← cancel_mono ι, Category.assoc, hri, Category.id_comp]
          have h0 : ι ≫ (𝟙 X - e) = 0 := kernel.condition (𝟙 X - e)
          rw [Preadditive.comp_sub, Category.comp_id] at h0
          exact (sub_eq_zero.mp h0).symm
        exact ⟨kernel (𝟙 X - e), ι, r, hK (𝟙 X - e) hX hX, hir, hri⟩
      · intro hId X Y f hX hY
        haveI : IsSplitMono (kernel.ι f) := hsplitK f
        let ι : kernel f ⟶ X := kernel.ι f
        let ret : X ⟶ kernel f := retraction ι
        have hret : ι ≫ ret = 𝟙 (kernel f) := IsSplitMono.id ι
        let e : X ⟶ X := ret ≫ ι
        have he : e ≫ e = e := by
          simp only [e, Category.assoc]
          rw [← Category.assoc ι ret ι, hret, Category.id_comp]
        obtain ⟨K, s, r, hK, hsr, hrs⟩ := hId e hX he
        have hiso : K ≅ kernel f :=
          { hom := s ≫ ret
            inv := ι ≫ r
            hom_inv_id := by
              calc (s ≫ ret) ≫ (ι ≫ r)
                  = s ≫ (ret ≫ ι) ≫ r := by simp only [Category.assoc]
                _ = s ≫ (r ≫ s) ≫ r := by rw [hrs]
                _ = (s ≫ r) ≫ (s ≫ r) := by simp only [Category.assoc]
                _ = 𝟙 K := by rw [hsr, Category.id_comp]
            inv_hom_id := by
              calc (ι ≫ r) ≫ (s ≫ ret)
                  = ι ≫ (r ≫ s) ≫ ret := by simp only [Category.assoc]
                _ = ι ≫ (ret ≫ ι) ≫ ret := by rw [hrs]
                _ = (ι ≫ ret) ≫ (ι ≫ ret) := by simp only [Category.assoc]
                _ = 𝟙 (kernel f) := by rw [hret, Category.id_comp] }
        exact hIso hiso hK
    · -- ClosedUnderCokernels P ↔ IdempotentComplete P
      constructor
      · intro hC X e hX he
        let π : X ⟶ cokernel (𝟙 X - e) := cokernel.π (𝟙 X - e)
        have hcomp : (𝟙 X - e) ≫ e = 0 := by
          rw [Preadditive.sub_comp, Category.id_comp, he, sub_self]
        let s : cokernel (𝟙 X - e) ⟶ X := cokernel.desc (𝟙 X - e) e hcomp
        have hps : π ≫ s = e := cokernel.π_desc (𝟙 X - e) e hcomp
        have hsp : s ≫ π = 𝟙 (cokernel (𝟙 X - e)) := by
          rw [← cancel_epi π, ← Category.assoc, hps, Category.comp_id]
          have h0 : (𝟙 X - e) ≫ π = 0 := cokernel.condition (𝟙 X - e)
          rw [Preadditive.sub_comp, Category.id_comp] at h0
          exact (sub_eq_zero.mp h0).symm
        exact ⟨cokernel (𝟙 X - e), s, π, hC (𝟙 X - e) hX hX, hsp, hps⟩
      · intro hId X Y f hX hY
        haveI : IsSplitEpi (cokernel.π f) := hsplitC f
        let π : Y ⟶ cokernel f := cokernel.π f
        let sec : cokernel f ⟶ Y := section_ π
        have hsec : sec ≫ π = 𝟙 (cokernel f) := IsSplitEpi.id π
        let e : Y ⟶ Y := π ≫ sec
        have he : e ≫ e = e := by
          simp only [e, Category.assoc]
          rw [← Category.assoc sec π sec, hsec, Category.id_comp]
        obtain ⟨K, s, r, hK, hsr, hrs⟩ := hId e hY he
        have hiso : K ≅ cokernel f :=
          { hom := s ≫ π
            inv := sec ≫ r
            hom_inv_id := by
              calc (s ≫ π) ≫ (sec ≫ r)
                  = s ≫ (π ≫ sec) ≫ r := by simp only [Category.assoc]
                _ = s ≫ (r ≫ s) ≫ r := by rw [hrs]
                _ = (s ≫ r) ≫ (s ≫ r) := by simp only [Category.assoc]
                _ = 𝟙 K := by rw [hsr, Category.id_comp]
            inv_hom_id := by
              calc (sec ≫ r) ≫ (s ≫ π)
                  = sec ≫ (r ≫ s) ≫ π := by simp only [Category.assoc]
                _ = sec ≫ (π ≫ sec) ≫ π := by rw [hrs]
                _ = (sec ≫ π) ≫ (sec ≫ π) := by simp only [Category.assoc]
                _ = 𝟙 (cokernel f) := by rw [hsec, Category.id_comp] }
        exact hIso hiso hK
