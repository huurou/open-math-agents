import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2

-- Credit: @bigdegenenergy

open scoped BigOperators

theorem OMA.solution :
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R3_H3_R1_H3_R2.H3 := by
  classical
  intro d hd K hK hChar a ha hD x hx
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let q := QuadraticMap.weightedSumSquares K a
  let j : Fin d := ⟨0, hd⟩
  let y : Fin d → K := Pi.single j 1
  have hy : q y ≠ 0 := by
    simpa [q, y, QuadraticMap.weightedSumSquares_apply, Pi.single_apply, ← pow_two]
      using ha j
  have hxq : q x = 0 := by
    simpa [q, QuadraticMap.weightedSumSquares_apply, ← pow_two] using hx
  let u := (CliffordAlgebra.even.ι q).bilin y x
  let v := (CliffordAlgebra.even.ι q).bilin x y
  have huv : u * v = 0 := by
    apply Subtype.ext
    change (CliffordAlgebra.ι q y * CliffordAlgebra.ι q x) *
      (CliffordAlgebra.ι q x * CliffordAlgebra.ι q y) = 0
    rw [mul_assoc, ← mul_assoc (CliffordAlgebra.ι q x),
      CliffordAlgebra.ι_sq_scalar, hxq, map_zero, zero_mul, mul_zero]
  have hι : CliffordAlgebra.ι q x = 0 := by
    let _ := hD
    rcases eq_zero_or_eq_zero_of_mul_eq_zero huv with hu | hv
    · have h := congrArg (fun w : CliffordAlgebra.even q =>
        CliffordAlgebra.ι q y * w.val) hu
      change CliffordAlgebra.ι q y *
        (CliffordAlgebra.ι q y * CliffordAlgebra.ι q x) = _ at h
      rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, ← Algebra.smul_def] at h
      exact (smul_eq_zero.mp (by simpa using h)).resolve_left hy
    · have h := congrArg (fun w : CliffordAlgebra.even q =>
        w.val * CliffordAlgebra.ι q y) hv
      change (CliffordAlgebra.ι q x * CliffordAlgebra.ι q y) *
        CliffordAlgebra.ι q y = _ at h
      rw [mul_assoc, CliffordAlgebra.ι_sq_scalar, ← Algebra.commutes, ← Algebra.smul_def] at h
      exact (smul_eq_zero.mp (by simpa using h)).resolve_left hy
  have h := congrArg (CliffordAlgebra.equivExterior q) hι
  rw [map_zero] at h
  exact (ExteriorAlgebra.ι_eq_zero_iff (R := K) x).mp
    (by simpa only [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv_apply,
      CliffordAlgebra.changeForm_ι] using h)

