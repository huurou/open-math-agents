import OMAStatements.S_mo_394787

namespace OMA.P_mo_394787

open OMA.S_mo_394787 InnerProductSpace

theorem palais (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (G : Type) [Group G]
    (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (S : H → ℝ) (hS : ∀ g x, S (ρ g x) = S x) (x : H) (hx : ∀ g, ρ g x = x)
    (hd : DifferentiableAt ℝ S x) (h : ∀ v, (∀ g, ρ g v = v) → fderiv ℝ S x v = 0) : fderiv ℝ S x = 0 := by
  have h1 : ∀ g v, fderiv ℝ S x (ρ g v) = fderiv ℝ S x v := by
    intro g v
    have a1 : HasFDerivAt (fun y => ρ g y) ((ρ g).toContinuousLinearEquiv : H →L[ℝ] H) x :=
      (ρ g).toContinuousLinearEquiv.hasFDerivAt
    have a2 : HasFDerivAt S (fderiv ℝ S x) (ρ g x) := by
      rw [hx g]
      exact hd.hasFDerivAt
    have a3 := a2.comp x a1
    have a4 : (S ∘ fun y => ρ g y) = S := funext fun y => hS g y
    rw [a4] at a3
    have a5 := congrArg (fun L : H →L[ℝ] ℝ => L v) a3.fderiv
    exact a5.symm
  obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℝ H).surjective (fderiv ℝ S x)
  have h2 : ∀ v, fderiv ℝ S x v = inner ℝ w v := by
    intro v
    rw [← hw, InnerProductSpace.toDual_apply_apply]
  have h3 : ∀ g, ρ g w = w := by
    intro g
    refine ext_inner_right ℝ fun v => ?_
    have b1 : ρ g (ρ g⁻¹ v) = v := by
      have : (ρ g * ρ g⁻¹) v = v := by
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      exact this
    calc inner ℝ (ρ g w) v = inner ℝ (ρ g w) (ρ g (ρ g⁻¹ v)) := by rw [b1]
      _ = inner ℝ w (ρ g⁻¹ v) := (ρ g).inner_map_map _ _
      _ = inner ℝ w v := by rw [← h2, ← h2, h1]
  have h4 := h w h3
  rw [h2, inner_self_eq_zero] at h4
  ext v
  rw [h2, h4, inner_zero_left]
  rfl

theorem shear : ∃ (ρ : ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (S : ℝ × ℝ → ℝ) (x : ℝ × ℝ),
      ρ 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧ (∀ s t, ρ (s + t) = (ρ s).comp (ρ t)) ∧
      ContDiff ℝ ⊤ S ∧ (∀ t y, S (ρ t y) = S y) ∧ (∀ t, ρ t x = x) ∧
      (∀ v, (∀ t, ρ t v = v) → fderiv ℝ S x v = 0) ∧ fderiv ℝ S x ≠ 0 := by
  let ρ : ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun t =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hρ : ∀ t (y : ℝ × ℝ), ρ t y = (y.1 + t * y.2, y.2) := fun t y => rfl
  have hf : fderiv ℝ (fun y : ℝ × ℝ => y.2) 0 = ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
  refine ⟨ρ, fun y => y.2, 0, ?_, ?_, contDiff_snd, ?_, ?_, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun y => ?_
    rw [hρ]
    simp
  · intro s t
    refine ContinuousLinearMap.ext fun y => ?_
    rw [ContinuousLinearMap.comp_apply, hρ, hρ, hρ]
    refine Prod.ext ?_ rfl
    simp only
    ring
  · intro t y
    rw [hρ]
  · intro t
    exact map_zero _
  · intro v hv
    have h1 := congrArg Prod.fst (hv 1)
    rw [hρ] at h1
    rw [hf]
    change v.2 = 0
    simp only at h1
    linarith
  · intro h
    rw [hf] at h
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h
    have h2 : (1 : ℝ) = 0 := h1
    exact one_ne_zero h2

lemma dd (c k θ : ℝ) : deriv (deriv (fun φ => c * Real.cos (k * φ))) θ = -(k ^ 2) * (c * Real.cos (k * θ)) := by
  have h1 : ∀ φ, HasDerivAt (fun φ => k * φ) k φ := fun φ => by
    simpa using (hasDerivAt_id φ).const_mul k
  have h2 : deriv (fun φ => c * Real.cos (k * φ)) = fun φ => c * (-Real.sin (k * φ) * k) := by
    funext φ
    exact ((h1 φ).cos.const_mul c).deriv
  rw [h2]
  have h3 : HasDerivAt (fun φ => c * (-Real.sin (k * φ) * k)) (c * (-(Real.cos (k * θ) * k) * k)) θ :=
    (((h1 θ).sin.neg).mul_const k).const_mul c
  rw [h3.deriv]
  ring

lemma box_mode {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : ContDiff ℝ 2 u) (k : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (θ : ℝ) : boxTot (fun y φ => u y * Real.cos (k * φ)) x θ =
      (Laplacian.laplacian u x - k ^ 2 * u x) * Real.cos (k * θ) := by
  have h1 : (fun y => u y * Real.cos (k * θ)) = Real.cos (k * θ) • u := by
    funext y
    simp [mul_comm]
  unfold boxTot
  rw [h1, dd, laplacian_smul (Real.cos (k * θ)) hu.contDiffAt, smul_eq_mul]
  ring

end OMA.P_mo_394787

open OMA.P_mo_394787 OMA.S_mo_394787 in
theorem OMA.solution : type_of% @OMA.S_mo_394787.main := by
  refine ⟨?_, shear, ?_, ?_, ?_⟩
  · intro H _ _ _ G _ ρ S hS x hx hd h
    exact palais H G ρ S hS x hx hd h
  · intro n u hu k m
    constructor
    · intro h x
      have h1 := h x 0
      rw [box_mode u hu, mul_zero, Real.cos_zero] at h1
      linarith
    · intro h x θ
      rw [box_mode u hu, h x]
      ring
  · intro n u F
    have h1 : ∀ x θ, boxTot (fun y _ => u y) x θ = Laplacian.laplacian u x := by
      intro x θ
      simp [boxTot]
    constructor
    · intro h x
      rw [← h1 x 0, h x 0]
    · intro h x θ
      rw [h1, h x]
  · intro n u hu k hk h x
    have h1 := h x 0
    have h2 := h x (Real.pi / 3 / k)
    have h3 : k * (Real.pi / 3 / k) = Real.pi / 3 := by field_simp
    rw [box_mode u hu, mul_zero, Real.cos_zero] at h1
    rw [box_mode u hu, h3, Real.cos_pi_div_three] at h2
    have h4 : u x ^ 3 = 0 := by nlinarith
    exact pow_eq_zero_iff (by norm_num) |>.1 h4
