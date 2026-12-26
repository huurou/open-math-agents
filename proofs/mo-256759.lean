import OMAStatements.S_mo_256759

open OMA.S_mo_256759

namespace OMA.P256759

open MeasureTheory ENNReal

variable {d : ℕ}

instance h442 : HolderTriple 4 4 2 := ⟨by
  have h : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  have h1 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [h, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rw [h1, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩

instance h221 : HolderTriple 2 2 1 := ⟨by rw [ENNReal.inv_two_add_inv_two, inv_one]⟩

theorem holder {f g : E d → E d} {A : E d → (E d →L[ℝ] E d)} (hf : MemLp f 4 volume) (hg : MemLp g 4 volume)
    (hA : MemLp A 2 volume) : Integrable (fun x => inner ℝ (f x) (A x (g x))) volume ∧
      |∫ x, inner ℝ (f x) (A x (g x))| ≤ (eLpNorm f 4 volume).toReal * (eLpNorm g 4 volume).toReal *
        (eLpNorm A 2 volume).toReal := by
  have hAg : AEStronglyMeasurable (fun x => A x (g x)) volume :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hA.1.prodMk hg.1)
  have hm : AEStronglyMeasurable (fun x => inner ℝ (f x) (A x (g x))) volume := hf.1.inner hAg
  have hp : AEStronglyMeasurable (fun x => ‖f x‖ * ‖g x‖) volume := hf.1.norm.mul hg.1.norm
  have h1 : eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 volume ≤ (1 : NNReal) * eLpNorm f 4 volume * eLpNorm g 4 volume :=
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hf.1 hg.1 (fun a b => ‖a‖ * ‖b‖) 1 (Filter.Eventually.of_forall fun x => by
      simp)
  have h2 : eLpNorm (fun x => inner ℝ (f x) (A x (g x))) 1 volume ≤
      eLpNorm (fun x => ‖f x‖ * ‖g x‖ * ‖A x‖) 1 volume := by
    refine eLpNorm_mono_ae (Filter.Eventually.of_forall fun x => ?_)
    have h3 := norm_inner_le_norm (𝕜 := ℝ) (f x) (A x (g x))
    have h4 := (A x).le_opNorm (g x)
    have h5 : ‖‖f x‖ * ‖g x‖ * ‖A x‖‖ = ‖f x‖ * ‖g x‖ * ‖A x‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h5]
    calc _ ≤ ‖f x‖ * ‖A x (g x)‖ := h3
      _ ≤ ‖f x‖ * (‖A x‖ * ‖g x‖) := by gcongr
      _ = _ := by ring
  have h3 : eLpNorm (fun x => ‖f x‖ * ‖g x‖ * ‖A x‖) 1 volume ≤
      (1 : NNReal) * eLpNorm (fun x => ‖f x‖ * ‖g x‖) 2 volume * eLpNorm A 2 volume :=
    eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hp hA.1 (fun a B => a * ‖B‖) 1 (Filter.Eventually.of_forall fun x => by
      simp)
  have h4 : eLpNorm (fun x => inner ℝ (f x) (A x (g x))) 1 volume ≤
      eLpNorm f 4 volume * eLpNorm g 4 volume * eLpNorm A 2 volume := by
    simp only [ENNReal.coe_one, one_mul] at h1 h3
    exact h2.trans (h3.trans (by gcongr))
  have hfin : eLpNorm f 4 volume * eLpNorm g 4 volume * eLpNorm A 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hf.2.ne hg.2.ne) hA.2.ne
  refine ⟨memLp_one_iff_integrable.1 ⟨hm, h4.trans_lt hfin.lt_top⟩, ?_⟩
  have h5 : ‖∫ x, inner ℝ (f x) (A x (g x))‖ₑ ≤ eLpNorm f 4 volume * eLpNorm g 4 volume * eLpNorm A 2 volume := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact h4
  have h6 := ENNReal.toReal_mono hfin h5
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, Real.norm_eq_abs] at h6
  exact h6

theorem lip {u v w : E d → E d} (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) (hw : MemLp (fderiv ℝ w) 2 volume) :
    |F u w - F v w| ≤ (norm4 u + norm4 v) * norm4 (u - v) * gradNorm w := by
  have huv := hu.sub hv
  have h1 := holder huv hu hw
  have h2 := holder hv huv hw
  have h3 : F u w - F v w = -((∫ x, inner ℝ ((u - v) x) (fderiv ℝ w x (u x))) +
      ∫ x, inner ℝ (v x) (fderiv ℝ w x ((u - v) x))) := by
    rw [← integral_add h1.1 h2.1]
    unfold F
    rw [neg_sub_neg, ← integral_sub (holder hv hv hw).1 (holder hu hu hw).1, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h3, abs_neg]
  refine (abs_add_le _ _).trans ((add_le_add h1.2 h2.2).trans (le_of_eq ?_))
  unfold norm4 gradNorm
  ring

theorem c1 {Λ : Set (E d)} {u : E d → E d} (hu : IsTest Λ u) : ContDiff ℝ 1 u := hu.1.of_le (by exact_mod_cast le_top)

theorem flux {u : E d → E d} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hdiv : ∀ x, div u x = 0)
    {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ) : ∫ x, fderiv ℝ φ x (u x) = 0 := by
  have hud : ∀ x, DifferentiableAt ℝ u x := fun x => hu.differentiable one_ne_zero x
  have hcoord : ∀ i : Fin d, ContDiff ℝ 1 (fun x => u x i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ).contDiff.comp hu
  have hcs : ∀ i : Fin d, HasCompactSupport (fun x => u x i) := fun i =>
    hc.comp_left (g := fun y : E d => y i) rfl
  have hder : ∀ (i : Fin d) x y, fderiv ℝ (fun x => u x i) x y = (fderiv ℝ u x y) i := by
    intro i x y
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ).hasFDerivAt.comp x (hud x).hasFDerivAt).fderiv
    have h2 : (fun x => u x i) = (EuclideanSpace.proj (𝕜 := ℝ) i : E d →L[ℝ] ℝ) ∘ u := rfl
    rw [h2, h1]
    rfl
  have hcφ : ∀ y, Continuous fun x => fderiv ℝ φ x y := fun y => (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcu : ∀ i y, Continuous fun x => fderiv ℝ (fun x => u x i) x y := fun i y =>
    ((hcoord i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : ∀ i : Fin d, Integrable (fun x => u x i * fderiv ℝ φ x (EuclideanSpace.single i 1)) volume := fun i =>
    ((hcoord i).continuous.mul (hcφ _)).integrable_of_hasCompactSupport (hcs i).mul_right
  have i2 : ∀ i : Fin d, Integrable (fun x => fderiv ℝ (fun x => u x i) x (EuclideanSpace.single i 1) * φ x) volume :=
    fun i => ((hcu i _).mul hφ.continuous).integrable_of_hasCompactSupport ((hcs i).fderiv_apply ℝ _).mul_right
  have i3 : ∀ i : Fin d, Integrable (fun x => u x i * φ x) volume := fun i =>
    ((hcoord i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hcs i).mul_right
  have h1 : ∀ x, fderiv ℝ φ x (u x) = ∑ i, u x i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro x
    have h2 : u x = ∑ i, u x i • (EuclideanSpace.single i (1 : ℝ) : E d) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h2]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => i1 i]
  have h3 : ∀ i : Fin d, ∫ x, u x i * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      -∫ x, fderiv ℝ (fun x => u x i) x (EuclideanSpace.single i 1) * φ x := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i2 i) (i1 i) (i3 i)
      (fun x _ => (hcoord i).differentiable one_ne_zero x) (fun x _ => hφ.differentiable one_ne_zero x)
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => i2 i]
  have h4 : ∀ x, ∑ i, fderiv ℝ (fun x => u x i) x (EuclideanSpace.single i 1) * φ x = 0 := by
    intro x
    rw [← Finset.sum_mul]
    have h5 := hdiv x
    unfold div at h5
    simp only [hder]
    rw [h5, zero_mul]
  simp only [h4, integral_zero, neg_zero]

theorem parts {Λ : Set (E d)} {u w : E d → E d} (hu : IsTest Λ u) (hw : IsTest Λ w) :
    ∫ x, inner ℝ (fderiv ℝ u x (u x)) (w x) = F u w := by
  have h1 := flux (c1 hu) hu.2.1 hu.2.2.2 ((c1 hu).inner ℝ (c1 hw))
  have hud := (c1 hu).differentiable one_ne_zero
  have hwd := (c1 hw).differentiable one_ne_zero
  have h2 : ∀ x, fderiv ℝ (fun x => inner ℝ (u x) (w x)) x (u x) =
      inner ℝ (u x) (fderiv ℝ w x (u x)) + inner ℝ (fderiv ℝ u x (u x)) (w x) := fun x =>
    fderiv_inner_apply ℝ (hud x) (hwd x) (u x)
  have c2 : Continuous fun x => fderiv ℝ w x (u x) :=
    ((c1 hw).continuous_fderiv one_ne_zero).clm_apply (c1 hu).continuous
  have c3 : Continuous fun x => fderiv ℝ u x (u x) :=
    ((c1 hu).continuous_fderiv one_ne_zero).clm_apply (c1 hu).continuous
  have s1 : HasCompactSupport (fun x => inner ℝ (u x) (fderiv ℝ w x (u x))) :=
    hu.2.1.mono fun x hx h => hx (by
      show inner ℝ (u x) (fderiv ℝ w x (u x)) = 0
      rw [h, inner_zero_left])
  have s2 : HasCompactSupport (fun x => inner ℝ (fderiv ℝ u x (u x)) (w x)) :=
    hu.2.1.mono fun x hx h => hx (by
      show inner ℝ (fderiv ℝ u x (u x)) (w x) = 0
      rw [h, map_zero, inner_zero_left])
  have i1 : Integrable (fun x => inner ℝ (u x) (fderiv ℝ w x (u x))) volume :=
    ((c1 hu).continuous.inner c2).integrable_of_hasCompactSupport s1
  have i2 : Integrable (fun x => inner ℝ (fderiv ℝ u x (u x)) (w x)) volume :=
    (c3.inner (c1 hw).continuous).integrable_of_hasCompactSupport s2
  simp only [h2] at h1
  rw [integral_add i1 i2] at h1
  unfold F
  linarith

theorem energy {Λ : Set (E d)} {u : E d → E d} (hu : IsTest Λ u) : F u u = 0 := by
  have h1 := parts hu hu
  have h2 : ∫ x, inner ℝ (fderiv ℝ u x (u x)) (u x) = ∫ x, inner ℝ (u x) (fderiv ℝ u x (u x)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
  rw [h2] at h1
  unfold F at h1 ⊢
  linarith

theorem F_smul (c : ℝ) (u w : E d → E d) : F (c • u) w = c ^ 2 * F u w := by
  unfold F
  rw [mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

theorem test_smul {Λ : Set (E d)} {u : E d → E d} (hu : IsTest Λ u) (c : ℝ) : IsTest Λ (c • u) := by
  refine ⟨contDiff_const.smul hu.1, ?_, ?_, fun x => ?_⟩
  · exact hu.2.1.mono fun x hx h => hx (by show c • u x = 0; rw [h, smul_zero])
  · have h1 : Function.support (c • u) ⊆ Function.support u := fun x hx h => hx (by
      show c • u x = 0
      rw [h, smul_zero])
    exact (closure_mono h1).trans hu.2.2.1
  · have h1 := hu.2.2.2 x
    unfold div at h1 ⊢
    rw [fderiv_const_smul ((c1 hu).differentiable one_ne_zero x)]
    simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, h1, mul_zero]

theorem not_lip {Λ : Set (E d)} (N M : (E d → E d) → ℝ) (hN : ∀ (c : ℝ) u, N (c • u) = |c| * N u)
    (h : ∀ u v w, IsTest Λ u → IsTest Λ v → IsTest Λ w → |F u w - F v w| ≤ N (u - v) * M w)
    (u w : E d → E d) (hu : IsTest Λ u) (hw : IsTest Λ w) : F u w = 0 := by
  have h1 : ∀ t : ℝ, 0 < t → t * |F u w| ≤ N u * M w := by
    intro t ht
    have h2 := h (t • u) ((0 : ℝ) • u) w (test_smul hu t) (test_smul hu 0) hw
    rw [← sub_smul, sub_zero, hN, F_smul, F_smul, abs_of_pos ht] at h2
    have h3 : |t ^ 2 * F u w - 0 ^ 2 * F u w| = t * (t * |F u w|) := by
      rw [zero_pow two_ne_zero, zero_mul, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg t)]
      ring
    rw [h3, mul_assoc] at h2
    exact le_of_mul_le_mul_left h2 ht
  by_contra hne
  have h4 : 0 < |F u w| := abs_pos.2 hne
  have h5 := h1 ((|N u * M w| + 1) / |F u w|) (by positivity)
  rw [div_mul_cancel₀ _ h4.ne'] at h5
  linarith [le_abs_self (N u * M w)]

theorem n4_nonneg (u : E d → E d) : 0 ≤ norm4 u := ENNReal.toReal_nonneg

theorem n4_smul (c : ℝ) (u : E d → E d) : norm4 (c • u) = |c| * norm4 u := by
  unfold norm4
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs]

theorem n4_add {u v : E d → E d} (hu : MemLp u 4 volume) (hv : MemLp v 4 volume) : norm4 (u + v) ≤ norm4 u + norm4 v := by
  unfold norm4
  rw [← ENNReal.toReal_add hu.2.ne hv.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu.2.ne, hv.2.ne⟩) (eLpNorm_add_le hu.1 hv.1 (by norm_num))

/-- the factor of the truncation -/
noncomputable def fac (R a : ℝ) : ℝ := if a ≤ R then 1 else R / a

theorem fac_nonneg {R a : ℝ} (hR : 0 < R) : 0 ≤ fac R a := by
  unfold fac
  split_ifs with h
  · exact zero_le_one
  · exact div_nonneg hR.le (by linarith)

theorem fac_le_one {R a : ℝ} (hR : 0 < R) : fac R a ≤ 1 := by
  unfold fac
  split_ifs with h
  · exact le_refl _
  · rw [div_le_one (by linarith)]
    linarith

theorem fac_mul {R a : ℝ} (hR : 0 < R) : fac R a * a ≤ R := by
  unfold fac
  split_ifs with h
  · linarith
  · rw [div_mul_cancel₀ _ (by linarith)]

theorem fac_diff {R a b : ℝ} (hR : 0 < R) (hb : 0 ≤ b) : |fac R a - fac R b| * b ≤ |a - b| := by
  unfold fac
  split_ifs with h1 h2 h2
  · simp
  · have hb0 : 0 < b := by linarith
    have h3 : 0 ≤ 1 - R / b := by
      rw [sub_nonneg, div_le_one hb0]
      linarith
    rw [abs_of_nonneg h3, sub_mul, div_mul_cancel₀ _ hb0.ne', abs_of_nonpos (by linarith)]
    linarith
  · have ha0 : 0 < a := by linarith
    have h3 : R / a - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one ha0]
      linarith
    rw [abs_of_nonpos h3, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - b)]
    have h4 : 0 ≤ 1 - R / a := by linarith
    have h5 : (1 - R / a) * b ≤ (1 - R / a) * a := by nlinarith
    have h6 : (1 - R / a) * a = a - R := by
      rw [sub_mul, div_mul_cancel₀ _ ha0.ne', one_mul]
    linarith
  · have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have h3 : R / a - R / b = (R / a) * ((b - a) / b) := by
      field_simp
    have h4 : R / a ≤ 1 := by
      rw [div_le_one ha0]
      linarith
    have h5 : 0 ≤ R / a := by positivity
    have h6 : |(b - a) / b| = |b - a| / b := by rw [abs_div, abs_of_pos hb0]
    rw [h3, abs_mul, h6, abs_of_nonneg h5, mul_assoc, div_mul_cancel₀ _ hb0.ne', abs_sub_comm b a]
    nlinarith [abs_nonneg (a - b)]

theorem cut_eq (R : ℝ) (u : E d → E d) : cut R u = fac R (norm4 u) • u := rfl

theorem trunc {R : ℝ} (hR : 0 < R) {u v w : E d → E d} (hu : MemLp u 4 volume) (hv : MemLp v 4 volume)
    (hw : MemLp (fderiv ℝ w) 2 volume) : (norm4 u ≤ R → F (cut R u) w = F u w) ∧
      |F (cut R u) w - F (cut R v) w| ≤ 4 * R * norm4 (u - v) * gradNorm w := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold cut
    rw [if_pos h, one_smul]
  · have hcu : MemLp (cut R u) 4 volume := hu.const_smul _
    have hcv : MemLp (cut R v) 4 volume := hv.const_smul _
    have huv := hu.sub hv
    have b1 : ∀ z : E d → E d, norm4 (cut R z) ≤ R := fun z => by
      rw [cut_eq, n4_smul, abs_of_nonneg (fac_nonneg hR)]
      exact fac_mul hR
    have b2 : |norm4 u - norm4 v| ≤ norm4 (u - v) := by
      rw [abs_le]
      constructor
      · have h1 := n4_add hu (huv.const_smul (-1 : ℝ))
        have h2 : u + (-1 : ℝ) • (u - v) = v := by
          funext x
          simp
        rw [h2, n4_smul, abs_neg, abs_one, one_mul] at h1
        linarith
      · have h1 := n4_add huv hv
        rw [sub_add_cancel] at h1
        linarith
    have b3 : norm4 (cut R u - cut R v) ≤ 2 * norm4 (u - v) := by
      have h1 : cut R u - cut R v = fac R (norm4 u) • (u - v) + (fac R (norm4 u) - fac R (norm4 v)) • v := by
        rw [cut_eq, cut_eq, smul_sub, sub_smul]
        abel
      rw [h1]
      refine (n4_add (huv.const_smul _) (hv.const_smul _)).trans ?_
      rw [n4_smul, n4_smul, abs_of_nonneg (fac_nonneg hR)]
      have h2 := fac_diff (a := norm4 u) hR (n4_nonneg v)
      have h3 : fac R (norm4 u) * norm4 (u - v) ≤ 1 * norm4 (u - v) :=
        mul_le_mul_of_nonneg_right (fac_le_one hR) (n4_nonneg _)
      linarith
    refine (lip hcu hcv hw).trans ?_
    have h4 : 0 ≤ gradNorm w := ENNReal.toReal_nonneg
    refine mul_le_mul_of_nonneg_right ?_ h4
    calc (norm4 (cut R u) + norm4 (cut R v)) * norm4 (cut R u - cut R v) ≤ (R + R) * (2 * norm4 (u - v)) :=
          mul_le_mul (add_le_add (b1 u) (b1 v)) b3 (n4_nonneg _) (by linarith)
      _ = 4 * R * norm4 (u - v) := by ring

end OMA.P256759

theorem OMA.solution : type_of% @OMA.S_mo_256759.main := fun _ _ =>
  ⟨fun _ _ hu hw => ⟨OMA.P256759.parts hu hw, OMA.P256759.energy hu⟩,
    fun _ _ _ hu hv hw => ⟨(OMA.P256759.holder hu hu hw).1, OMA.P256759.lip hu hv hw⟩,
    fun N M hN h u w hu hw => OMA.P256759.not_lip N M hN h u w hu hw,
    fun _ hR _ _ _ hu hv hw => OMA.P256759.trunc hR hu hv hw⟩
