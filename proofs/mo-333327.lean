import OMAStatements.S_mo_333327

open OMA.S_mo_333327 UnitAddTorus

namespace F243a

lemma coeff_mono {d : ℕ} (k m : Fin d → ℤ) :
    mFourierCoeff (mFourier k : C(UnitAddTorus (Fin d), ℂ)) m = if m = k then 1 else 0 := by
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr]
  have h : (mFourierBasis (d := Fin d)) k = mFourierLp 2 k :=
    congrFun (coe_mFourierBasis (d := Fin d)) k
  change (mFourierBasis (d := Fin d)).repr (mFourierLp 2 k) m = _
  rw [← h, HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]

lemma mFourier_neg_arg {d : ℕ} (n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    mFourier n (-x) = mFourier (-n) x := by
  rw [mFourier_neg]
  simp only [mFourier, ContinuousMap.coe_mk, map_prod, Pi.neg_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, smul_neg, fourier_neg']

lemma coeff_add {d : ℕ} (f g : C(UnitAddTorus (Fin d), ℂ)) (m : Fin d → ℤ) :
    mFourierCoeff (⇑(f + g)) m = mFourierCoeff (⇑f) m + mFourierCoeff (⇑g) m := by
  rw [← mFourierCoeff_toLp (f + g), ← mFourierCoeff_toLp f, ← mFourierCoeff_toLp g,
    ← mFourierBasis_repr, ← mFourierBasis_repr, ← mFourierBasis_repr, map_add, map_add]
  rfl

lemma coeff_smul {d : ℕ} (c : ℂ) (f : C(UnitAddTorus (Fin d), ℂ)) (m : Fin d → ℤ) :
    mFourierCoeff (⇑(c • f)) m = c * mFourierCoeff (⇑f) m := by
  unfold mFourierCoeff
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

end F243a

open F243a

theorem OMA.solution : type_of% @OMA.S_mo_333327.main := by
  intro d n
  refine ⟨?_, ?_, ?_⟩
  · intro f hf γ
    have hc : mFourierCoeff (⇑f) = fun i : Fin d → ℤ => if i = -n then (1 : ℂ) else 0 := by
      funext i
      have h := hf (-i)
      unfold trChar at h
      rw [neg_neg] at h
      rw [h]
      by_cases hi : i = -n
      · subst hi; simp
      · have : ¬ (-i = n) := fun e => hi (by rw [← e, neg_neg])
        simp [hi, this]
    have hs : Summable (mFourierCoeff (⇑f)) := by
      rw [hc]; exact (hasSum_ite_eq (-n) (1 : ℂ)).summable
    have h1 := hasSum_mFourier_series_apply_of_summable hs γ
    have e : (fun i : Fin d → ℤ => (if i = -n then (1 : ℂ) else 0) • mFourier i γ) =
        fun i => if i = -n then mFourier (-n) γ else 0 := by
      funext i
      by_cases hi : i = -n
      · subst hi; simp
      · simp [hi]
    have h2 : HasSum (fun i : Fin d → ℤ => (if i = -n then (1 : ℂ) else 0) • mFourier i γ)
        (mFourier (-n) γ) := by
      rw [e]; exact hasSum_ite_eq _ _
    rw [hc] at h1
    rw [mFourier_neg_arg]
    exact h1.unique h2
  · intro f hf htr γ
    have hf0 : ∀ g, f g = f 0 * mFourier (-n) g := by
      intro g
      have := hf g 0
      rw [add_zero, mFourier_neg_arg] at this
      rw [this]; ring
    have hfe : f = f 0 • mFourier (-n) := by
      ext g
      rw [ContinuousMap.smul_apply, smul_eq_mul]
      exact hf0 g
    have hcoef : trChar f n = f 0 := by
      have h : trChar (f 0 • mFourier (-n)) n = f 0 := by
        unfold trChar
        rw [coeff_smul, coeff_mono]
        simp
      rw [← hfe] at h
      exact h
    rw [hcoef] at htr
    rw [hf0 γ, htr, one_mul, mFourier_neg_arg]
  · intro hd
    refine ⟨mFourier (-n) + mFourier (fun _ => 1 - n ⟨0, hd⟩ ), ?_, 0, ?_⟩
    · unfold trChar
      rw [coeff_add, coeff_mono, coeff_mono]
      have : ¬ (-n = fun _ => 1 - n ⟨0, hd⟩) := by
        intro e
        have := congrFun e ⟨0, hd⟩
        simp only [Pi.neg_apply] at this
        omega
      simp [this]
    · rw [mFourier_neg_arg]
      simp only [ContinuousMap.add_apply]
      have h0 : ∀ k : Fin d → ℤ, mFourier k (0 : UnitAddTorus (Fin d)) = 1 := by
        intro k
        simp [mFourier]
      rw [h0, h0]
      norm_num
