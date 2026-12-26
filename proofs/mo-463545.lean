import OMAStatements.S_mo_463545

open OMA.S_mo_463545

private lemma char_orth_subgroup (G : Type) [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [Fintype H] (χ : AddChar G ℂ) :
    (∑ x : H, χ x.val) =
      @ite ℂ (inPerp H χ) (Classical.propDecidable _) (Fintype.card H : ℂ) 0 := by
  by_cases h : inPerp H χ
  · simp only [if_pos h]
    calc ∑ x : H, χ x.val = ∑ _x : H, (1 : ℂ) :=
          Finset.sum_congr rfl fun x _ => h x.val x.property
      _ = (Fintype.card H : ℂ) := by simp
  · simp only [if_neg h]
    unfold inPerp at h
    push_neg at h
    obtain ⟨y, hyH, hyne⟩ := h
    let S : ℂ := ∑ x : H, χ x.val
    have hshift : χ y * S = S := by
      calc χ y * ∑ x : H, χ x.val
          = ∑ x : H, χ y * χ x.val := Finset.mul_sum _ _ _
        _ = ∑ x : H, χ (y + x.val) :=
            Finset.sum_congr rfl fun x _ => (χ.map_add_eq_mul y x.val).symm
        _ = ∑ x : H, χ (⟨y, hyH⟩ + x).val := rfl
        _ = ∑ x : H, χ x.val := Equiv.sum_comp (Equiv.addLeft (⟨y, hyH⟩ : H)) (fun x : H => χ x.val)
    have hmul : (χ y - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    have hne : χ y - 1 ≠ 0 := sub_ne_zero.mpr hyne
    exact (mul_eq_zero.mp hmul).resolve_left hne

theorem OMA.solution : type_of% @OMA.S_mo_463545.main := by
  refine ⟨char_orth_subgroup, ?_, ?_, ?_, ?_⟩
  · -- (2) Translation <-> character twist
    intro G _ _ f t χ
    unfold dft
    calc ∑ x : G, f (x - t) * χ x
        = ∑ u : G, f u * χ (u + t) := by
          refine (Equiv.sum_comp (Equiv.addRight t) (fun x => f (x - t) * χ x)).symm.trans ?_
          refine Finset.sum_congr rfl fun u _ => ?_
          simp [Equiv.addRight]
      _ = ∑ u : G, χ t * (f u * χ u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [χ.map_add_eq_mul]
          ring
      _ = χ t * ∑ u : G, f u * χ u := (Finset.mul_sum _ _ _).symm
  · -- (3) Character-twisted indicator Fourier transform
    intro G _ _ H _ ψ χ f
    classical
    unfold dft
    have hsum : ∑ x : G, f x * χ x = ∑ x : H, (ψ * χ) x.val := by
      have hterm : ∀ x : G, f x * χ x =
          @ite ℂ (x ∈ H) (Classical.propDecidable _) ((ψ * χ) x) 0 := by
        intro x
        by_cases hx : x ∈ H
        · simp [f, hx, AddChar.mul_apply]
        · simp [f, hx]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : H)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro b _; exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩
      · intro _ _; rfl
    rw [hsum]
    exact char_orth_subgroup G H (ψ * χ)
  · -- (4) Exact rank-n (GL_n) Riemann-Roch exponent identity
    intro q n g h0 h1 degE hq heq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    rw [← zpow_sub₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne'] at heq
    have hlog := congrArg Real.log heq
    rw [Real.log_zpow, Real.log_zpow] at hlog
    have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
    have hreal : ((h0 : ℤ) - (h1 : ℤ) : ℝ) = (degE + (n : ℤ) * (1 - (g : ℤ)) : ℝ) := by
      exact mul_right_cancel₀ hlog_pos.ne' (by push_cast at hlog ⊢; linarith)
    exact_mod_cast hreal
  · -- (5) Shifted indicator cardinality invariance
    intro G _ _ H _ t
    classical
    have hplain : (∑ x : G, @ite ℂ (x ∈ H) (Classical.propDecidable _) 1 0) =
        (Fintype.card H : ℂ) := by
      have hsum : (∑ x : G, @ite ℂ (x ∈ H) (Classical.propDecidable _) 1 0) =
          ∑ _x : H, (1 : ℂ) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : H)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro b _; exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum]
      simp
    refine ⟨?_, hplain⟩
    have hshift := (Equiv.sum_comp (Equiv.addRight t)
      (fun x : G => @ite ℂ (x - t ∈ H) (Classical.propDecidable _) 1 0)).symm
    rw [hshift, ← hplain]
    refine Finset.sum_congr rfl fun x _ => ?_
    have heq : (Equiv.addRight t) x - t = x := by simp [Equiv.addRight]
    rw [heq]
