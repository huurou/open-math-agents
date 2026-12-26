import OMAStatements.S_mo_363065

namespace OMA.P_mo_363065

open OMA.S_mo_363065 VectorField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma N_eq (J : E → E →L[ℝ] E) (x a b : E) (hJ : DifferentiableAt ℝ J x) :
    N J x a b = J x (fderiv ℝ J x a b) - J x (fderiv ℝ J x b a) - fderiv ℝ J x (J x a) b + fderiv ℝ J x (J x b) a := by
  have h1 : ∀ c, fderiv ℝ (fun y => J y c) x = (fderiv ℝ J x).flip c := by
    intro c
    have := (hJ.hasFDerivAt.clm_apply (hasFDerivAt_const c x)).fderiv
    rw [this]
    ext z
    simp
  have h2 : ∀ c : E, fderiv ℝ (fun _ : E => c) x = 0 := fun c => by simp
  simp only [N, lieBracket, h1, h2, ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, sub_zero, zero_sub,
    map_neg, zero_add, sub_self]
  abel

lemma swap01 (w : E [⋀^Fin 3]→L[ℝ] ℂ) (a b c : E) : w ![a, b, c] = -w ![b, a, c] := by
  have h := w.toAlternatingMap.map_swap ![b, a, c] (show (0 : Fin 3) ≠ 1 by decide)
  have h1 : (![b, a, c] ∘ Equiv.swap (0 : Fin 3) 1) = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [h1] at h
  exact h

lemma swap12 (w : E [⋀^Fin 3]→L[ℝ] ℂ) (a b c : E) : w ![a, b, c] = -w ![a, c, b] := by
  have h := w.toAlternatingMap.map_swap ![a, c, b] (show (1 : Fin 3) ≠ 2 by decide)
  have h1 : (![a, c, b] ∘ Equiv.swap (1 : Fin 3) 2) = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [h1] at h
  exact h

/-- The form with the last two arguments fixed. -/
noncomputable def slot (b c : E) : (E [⋀^Fin 3]→L[ℝ] ℂ) →L[ℝ] E →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun w =>
        { toFun := fun a => w ![a, b, c]
          map_add' := fun a a' => w.toMultilinearMap.cons_add ![b, c] a a'
          map_smul' := fun r a => w.toMultilinearMap.cons_smul ![b, c] r a }
      map_add' := fun w w' => rfl
      map_smul' := fun r w => rfl } (‖b‖ * ‖c‖) (by
    intro w a
    have h := w.le_opNorm ![a, b, c]
    rw [Fin.prod_univ_three] at h
    calc ‖w ![a, b, c]‖ ≤ ‖w‖ * (‖a‖ * ‖b‖ * ‖c‖) := h
      _ = ‖b‖ * ‖c‖ * ‖w‖ * ‖a‖ := by ring)

lemma slot_apply (b c : E) (w : E [⋀^Fin 3]→L[ℝ] ℂ) (a : E) : slot b c w a = w ![a, b, c] := rfl

lemma slot_sub (w : E [⋀^Fin 3]→L[ℝ] ℂ) (a a' b c : E) : w ![a - a', b, c] = w ![a, b, c] - w ![a', b, c] := by
  rw [← slot_apply, map_sub]
  rfl

lemma slot_add (w : E [⋀^Fin 3]→L[ℝ] ℂ) (a a' b c : E) : w ![a + a', b, c] = w ![a, b, c] + w ![a', b, c] := by
  rw [← slot_apply, map_add]
  rfl

lemma slot_neg (w : E [⋀^Fin 3]→L[ℝ] ℂ) (a b c : E) : w ![-a, b, c] = -w ![a, b, c] := by
  rw [← slot_apply, map_neg]
  rfl

lemma dtype (J : E → E →L[ℝ] E) (Ω : E → E [⋀^Fin 3]→L[ℝ] ℂ) (x : E) (hJ : DifferentiableAt ℝ J x)
    (hΩ : DifferentiableAt ℝ Ω x)
    (h : ∀ᶠ y in nhds x, ∀ a b c, Ω y ![J y a, b, c] = Complex.I * Ω y ![a, b, c]) (z a b c : E) :
    fderiv ℝ Ω x z ![J x a, b, c] + Ω x ![fderiv ℝ J x z a, b, c] = Complex.I * fderiv ℝ Ω x z ![a, b, c] := by
  have h1 : HasFDerivAt (fun y => slot b c (Ω y)) ((slot b c).comp (fderiv ℝ Ω x)) x :=
    (slot b c).hasFDerivAt.comp x hΩ.hasFDerivAt
  have h2 : HasFDerivAt (fun y => J y a) ((fderiv ℝ J x).flip a) x := by
    have := hJ.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
    refine this.congr_fderiv ?_
    ext z
    simp
  have h3 := h1.clm_apply h2
  have h4 : HasFDerivAt (fun y => slot b c (Ω y) a) (((slot b c).comp (fderiv ℝ Ω x)).flip a) x := by
    have := h1.clm_apply (hasFDerivAt_const a x)
    refine this.congr_fderiv ?_
    ext z
    simp
  have h5 := h4.const_mul Complex.I
  have h6 : (fun y => slot b c (Ω y) (J y a)) =ᶠ[nhds x] fun y => Complex.I * slot b c (Ω y) a := by
    filter_upwards [h] with y hy
    exact hy a b c
  have h7 := (h5.congr_of_eventuallyEq h6).unique h3
  have h8 := congrArg (fun L : E →L[ℝ] ℂ => L z) h7
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, slot_apply, smul_eq_mul] at h8
  rw [h8]
  ring

lemma ext4 (Ω : E → E [⋀^Fin 3]→L[ℝ] ℂ) (x : E) (hΩ : DifferentiableAt ℝ Ω x) (a b u v : E) :
    extDeriv Ω x ![a, b, u, v] = fderiv ℝ Ω x a ![b, u, v] - fderiv ℝ Ω x b ![a, u, v] + fderiv ℝ Ω x u ![a, b, v] -
      fderiv ℝ Ω x v ![a, b, u] := by
  have e0 : (0 : Fin 4).removeNth ![a, b, u, v] = ![b, u, v] := by
    funext i
    fin_cases i <;> rfl
  have e1 : (1 : Fin 4).removeNth ![a, b, u, v] = ![a, u, v] := by
    funext i
    fin_cases i <;> rfl
  have e2 : (2 : Fin 4).removeNth ![a, b, u, v] = ![a, b, v] := by
    funext i
    fin_cases i <;> rfl
  have e3 : (3 : Fin 4).removeNth ![a, b, u, v] = ![a, b, u] := by
    funext i
    fin_cases i <;> rfl
  have k : ∀ (w : Fin 3 → E) (z : E), fderiv ℝ (fun y => Ω y w) x z = fderiv ℝ Ω x z w := by
    intro w z
    rw [fderiv_continuousAlternatingMap_apply_const hΩ]
    rfl
  rw [extDeriv_apply hΩ, Fin.sum_univ_four, e0, e1, e2, e3, k, k, k, k]
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have m0 : ![a, b, u, v] 0 = a := rfl
  have m1 : ![a, b, u, v] 1 = b := rfl
  have m2 : ![a, b, u, v] 2 = u := rfl
  have m3 : ![a, b, u, v] 3 = v := rfl
  rw [v0, v1, v2, v3, m0, m1, m2, m3]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem core (J : E → E →L[ℝ] E) (Ω : E → E [⋀^Fin 3]→L[ℝ] ℂ) (x : E) (hJ : DifferentiableAt ℝ J x)
    (hΩ : DifferentiableAt ℝ Ω x)
    (h : ∀ᶠ y in nhds x, ∀ a b c, Ω y ![J y a, b, c] = Complex.I * Ω y ![a, b, c]) (a b u v : E) :
    dbar Ω J x a b u v = -Ω x ![N J x a b, u, v] := by
  have hx := h.self_of_nhds
  have T := dtype J Ω x hJ hΩ h
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  -- the type condition in the second slot
  have T2 : ∀ z a b c, fderiv ℝ Ω x z ![a, J x b, c] =
      Complex.I * fderiv ℝ Ω x z ![a, b, c] - Ω x ![a, fderiv ℝ J x z b, c] := by
    intro z a b c
    have t := T z b a c
    rw [swap01 (fderiv ℝ Ω x z) a (J x b) c, swap01 (fderiv ℝ Ω x z) a b c, swap01 (Ω x) a (fderiv ℝ J x z b) c]
    linear_combination -t
  have T1 : ∀ z a b c, fderiv ℝ Ω x z ![J x a, b, c] =
      Complex.I * fderiv ℝ Ω x z ![a, b, c] - Ω x ![fderiv ℝ J x z a, b, c] := by
    intro z a b c
    linear_combination T z a b c
  have X2 : ∀ a b c, Ω x ![a, J x b, c] = Complex.I * Ω x ![a, b, c] := by
    intro a b c
    rw [swap01 (Ω x) a (J x b) c, swap01 (Ω x) a b c, hx]
    ring
  rw [N_eq J x a b hJ, slot_add, slot_sub, slot_sub, hx, hx]
  unfold dbar
  simp only [ext4 Ω x hΩ, T1, T2, hx, X2]
  linear_combination (fderiv ℝ Ω x a ![b, u, v] - fderiv ℝ Ω x b ![a, u, v] +
    fderiv ℝ Ω x u ![a, b, v] - fderiv ℝ Ω x v ![a, b, u]) * hI

lemma N_type (J : E → E →L[ℝ] E) (x : E) (hJ : DifferentiableAt ℝ J x)
    (h : ∀ᶠ y in nhds x, ∀ a, J y (J y a) = -a) (a b : E) :
    N J x b a = -N J x a b ∧ N J x (J x a) b = -J x (N J x a b) := by
  have hx := h.self_of_nhds
  have D : ∀ z a, fderiv ℝ J x z (J x a) = -J x (fderiv ℝ J x z a) := by
    intro z a
    have h2 : HasFDerivAt (fun y => J y a) ((fderiv ℝ J x).flip a) x := by
      have := hJ.hasFDerivAt.clm_apply (hasFDerivAt_const a x)
      refine this.congr_fderiv ?_
      ext z
      simp
    have h3 := hJ.hasFDerivAt.clm_apply h2
    have h4 : (fun y => J y (J y a)) =ᶠ[nhds x] fun _ => -a := by
      filter_upwards [h] with y hy
      exact hy a
    have h5 := ((hasFDerivAt_const (-a) x).congr_of_eventuallyEq h4).unique h3
    have h6 := congrArg (fun L : E →L[ℝ] E => L z) h5
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply] at h6
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h6.symm
  rw [N_eq J x a b hJ, N_eq J x b a hJ, N_eq J x (J x a) b hJ]
  refine ⟨by abel, ?_⟩
  simp only [D, hx, map_neg, map_sub, map_add, ContinuousLinearMap.neg_apply]
  abel

end OMA.P_mo_363065

open OMA.P_mo_363065 OMA.S_mo_363065 in
theorem OMA.solution : type_of% @OMA.S_mo_363065.main := by
  intro E _ _ U J Ω hU hJ hΩ hJ2 hT
  have c1 : ∀ x ∈ U, ∀ a b u v, dbar Ω J x a b u v = -Ω x ![N J x a b, u, v] := by
    intro x hx a b u v
    have hn := hU.mem_nhds hx
    exact core J Ω x ((hJ x hx).differentiableAt hn) ((hΩ x hx).differentiableAt hn)
      (Filter.eventually_of_mem hn hT) a b u v
  have c2 : ∀ x ∈ U, (∀ a, (∀ u v, Ω x ![a, u, v] = 0) → a = 0) →
        ((∀ a b, N J x a b = 0) ↔ ∀ a b u v, dbar Ω J x a b u v = 0) := by
    intro x hx hnd
    constructor
    · intro h a b u v
      rw [c1 x hx, h, ← slot_apply, map_zero, neg_zero]
    · intro h a b
      refine hnd _ fun u v => ?_
      have := h a b u v
      rw [c1 x hx] at this
      exact neg_eq_zero.1 this
  refine ⟨c1, c2, ?_, ?_⟩
  · intro hnd hd x hx
    refine (c2 x hx (hnd x hx)).2 fun a b u v => ?_
    simp [dbar, hd x hx]
  · intro x hx a b
    have hn := hU.mem_nhds hx
    exact N_type J x ((hJ x hx).differentiableAt hn) (Filter.eventually_of_mem hn hJ2) a b
