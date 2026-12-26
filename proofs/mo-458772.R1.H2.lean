import OMAReductions.R_mo_458772_R1

/-!
Proof of `OMA.R_mo_458772_R1.H2`: every finite-order inner `ℂ`-algebra automorphism of a first
Weyl division algebra `D` is trivial.

We represent elements of the Weyl subalgebra `A = Algebra.adjoin ℂ {x, d}` using finitely supported
coefficient maps `(ℕ × ℕ) →₀ ℂ` evaluated at monomials `x ^ i * d ^ j`. Using the formal partial
derivatives corresponding to the inner derivations `[·, x]` and `[d, ·]` in characteristic zero,
we prove:
1. Every element of `A` lies in the range of `evalWeyl x d`, and `evalWeyl x d` is injective.
2. The center of `D` equals `Set.range (algebraMap ℂ D)` by minimizing the total degree of a
   nonzero denominator `b ∈ A` with `w * b ∈ A`.
3. For a finite-order inner automorphism `g z = c * z * c⁻¹` with `g ^ n = 1` (`n > 0`), `c ^ n`
   is central, hence equals `algebraMap ℂ D μ` for some `μ : ℂ`. Choosing `λ : ℂ` with `λ ^ n = μ`
   gives `u = algebraMap ℂ D λ⁻¹ * c` with `u ^ n = 1`. Splitting `X ^ n - 1` over `ℂ` in the
   division ring `D` forces `u ∈ Set.range (algebraMap ℂ D)`, hence `c` is central and `g = 1`.
-/

namespace OMA.Proof_mo_458772_R1_H2

open OMA.S_mo_458772

private lemma list_prod_eq_zero_of_divisionRing {D : Type*} [DivisionRing D]
    {L : List D} (h : L.prod = 0) : ∃ a ∈ L, a = 0 := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    rw [List.prod_cons, mul_eq_zero] at h
    rcases h with rfl | ht
    · exact ⟨0, List.mem_cons_self .., rfl⟩
    · obtain ⟨b, hb, rfl⟩ := ih ht
      exact ⟨0, List.mem_cons_of_mem a hb, rfl⟩

section WeylAlgebra

variable {D : Type} [DivisionRing D] [Algebra ℂ D]

omit [Algebra ℂ D] in
private lemma d_mul_x_pow (x d : D) (hcomm : d * x - x * d = 1) :
    ∀ m : ℕ, d * x ^ m = x ^ m * d + (m : D) * x ^ (m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hdx : d * x = x * d + 1 := by rw [← hcomm]; abel
    cases m with
    | zero =>
      simp [hdx]
    | succ m =>
      calc d * x ^ (m + 2)
          = (d * x ^ (m + 1)) * x := by rw [pow_succ, mul_assoc]
        _ = (x ^ (m + 1) * d + ((m + 1 : ℕ) : D) * x ^ m) * x := by rw [ih]; rfl
        _ = x ^ (m + 1) * (d * x) + ((m + 1 : ℕ) : D) * (x ^ m * x) := by
            rw [add_mul, mul_assoc, mul_assoc]
        _ = x ^ (m + 1) * (x * d + 1) + ((m + 1 : ℕ) : D) * x ^ (m + 1) := by
            rw [hdx, ← pow_succ]
        _ = x ^ (m + 2) * d + x ^ (m + 1) + ((m + 1 : ℕ) : D) * x ^ (m + 1) := by
            rw [mul_add, mul_one, ← mul_assoc, ← pow_succ]
        _ = x ^ (m + 2) * d + ((m + 2 : ℕ) : D) * x ^ (m + 1) := by
            rw [show ((m + 2 : ℕ) : D) = 1 + ((m + 1 : ℕ) : D) by
              rw [show m + 2 = 1 + (m + 1) by omega]; push_cast; rfl,
              add_mul, one_mul, add_assoc]

omit [Algebra ℂ D] in
private lemma d_pow_mul_x (x d : D) (hcomm : d * x - x * d = 1) :
    ∀ m : ℕ, d ^ m * x = x * d ^ m + (m : D) * d ^ (m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hdx : d * x = x * d + 1 := by rw [← hcomm]; abel
    cases m with
    | zero =>
      simp [hdx]
    | succ m =>
      calc d ^ (m + 2) * x
          = d * (d ^ (m + 1) * x) := by rw [pow_succ', mul_assoc]
        _ = d * (x * d ^ (m + 1) + ((m + 1 : ℕ) : D) * d ^ m) := by rw [ih]; rfl
        _ = (d * x) * d ^ (m + 1) + (d * ((m + 1 : ℕ) : D)) * d ^ m := by
            rw [mul_add, ← mul_assoc, ← mul_assoc]
        _ = (x * d + 1) * d ^ (m + 1) + ((m + 1 : ℕ) : D) * (d * d ^ m) := by
            rw [hdx, ← Nat.cast_comm, mul_assoc]
        _ = x * d ^ (m + 2) + d ^ (m + 1) + ((m + 1 : ℕ) : D) * d ^ (m + 1) := by
            rw [add_mul, one_mul, mul_assoc, ← pow_succ', ← pow_succ']
        _ = x * d ^ (m + 2) + ((m + 2 : ℕ) : D) * d ^ (m + 1) := by
            rw [show ((m + 2 : ℕ) : D) = 1 + ((m + 1 : ℕ) : D) by
              rw [show m + 2 = 1 + (m + 1) by omega]; push_cast; rfl,
              add_mul, one_mul, add_assoc]

private noncomputable def evalWeyl (x d : D) (f : (ℕ × ℕ) →₀ ℂ) : D :=
  f.sum fun p c => algebraMap ℂ D c * x ^ p.1 * d ^ p.2

private lemma evalWeyl_zero (x d : D) : evalWeyl x d 0 = 0 := by
  simp [evalWeyl]

private lemma evalWeyl_add (x d : D) (f g : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (f + g) = evalWeyl x d f + evalWeyl x d g := by
  unfold evalWeyl
  rw [Finsupp.sum_add_index']
  · intro p
    simp
  · intro p c₁ c₂
    simp only [map_add, add_mul]

private lemma evalWeyl_smul (x d : D) (a : ℂ) (f : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (a • f) = algebraMap ℂ D a * evalWeyl x d f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [evalWeyl_zero]
  | add f g ihf ihg =>
    rw [smul_add, evalWeyl_add, evalWeyl_add, ihf, ihg, mul_add]
  | single p c =>
    simp only [Finsupp.smul_single, smul_eq_mul, evalWeyl, Finsupp.sum_single_index,
      map_zero, zero_mul, map_mul, mul_assoc]

private lemma evalWeyl_single (x d : D) (i j : ℕ) (c : ℂ) :
    evalWeyl x d (Finsupp.single (i, j) c) = algebraMap ℂ D c * x ^ i * d ^ j := by
  simp [evalWeyl]

private noncomputable def derivD (f : (ℕ × ℕ) →₀ ℂ) : (ℕ × ℕ) →₀ ℂ :=
  Finsupp.onFinset (f.support.image fun p => (p.1, p.2 - 1))
    (fun p => ((p.2 + 1 : ℕ) : ℂ) * f (p.1, p.2 + 1))
    (by
      intro p hp
      have hne : f (p.1, p.2 + 1) ≠ 0 := fun h => hp (by simp [h])
      exact Finset.mem_image.mpr ⟨(p.1, p.2 + 1), Finsupp.mem_support_iff.mpr hne, by simp⟩)

private noncomputable def derivX (f : (ℕ × ℕ) →₀ ℂ) : (ℕ × ℕ) →₀ ℂ :=
  Finsupp.onFinset (f.support.image fun p => (p.1 - 1, p.2))
    (fun p => ((p.1 + 1 : ℕ) : ℂ) * f (p.1 + 1, p.2))
    (by
      intro p hp
      have hne : f (p.1 + 1, p.2) ≠ 0 := fun h => hp (by simp [h])
      exact Finset.mem_image.mpr ⟨(p.1 + 1, p.2), Finsupp.mem_support_iff.mpr hne, by simp⟩)

private lemma derivD_apply (f : (ℕ × ℕ) →₀ ℂ) (p : ℕ × ℕ) :
    derivD f p = ((p.2 + 1 : ℕ) : ℂ) * f (p.1, p.2 + 1) := rfl

private lemma derivX_apply (f : (ℕ × ℕ) →₀ ℂ) (p : ℕ × ℕ) :
    derivX f p = ((p.1 + 1 : ℕ) : ℂ) * f (p.1 + 1, p.2) := rfl

private lemma derivD_zero : derivD 0 = 0 := by
  ext p
  simp [derivD_apply]

private lemma derivD_add (f g : (ℕ × ℕ) →₀ ℂ) : derivD (f + g) = derivD f + derivD g := by
  ext p
  simp [derivD_apply, mul_add]

private lemma derivX_zero : derivX 0 = 0 := by
  ext p
  simp [derivX_apply]

private lemma derivX_add (f g : (ℕ × ℕ) →₀ ℂ) : derivX (f + g) = derivX f + derivX g := by
  ext p
  simp [derivX_apply, mul_add]

private lemma derivD_single (i j : ℕ) (c : ℂ) :
    derivD (Finsupp.single (i, j) c) =
      if j = 0 then 0 else Finsupp.single (i, j - 1) ((j : ℂ) * c) := by
  cases j with
  | zero =>
    ext ⟨a, b⟩
    simp [derivD_apply]
  | succ j =>
    ext ⟨a, b⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, derivD_apply, Finsupp.single_apply,
      Prod.mk.injEq, Nat.succ_inj]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · simp

private lemma derivX_single (i j : ℕ) (c : ℂ) :
    derivX (Finsupp.single (i, j) c) =
      if i = 0 then 0 else Finsupp.single (i - 1, j) ((i : ℂ) * c) := by
  cases i with
  | zero =>
    ext ⟨a, b⟩
    simp [derivX_apply]
  | succ i =>
    ext ⟨a, b⟩
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, derivX_apply, Finsupp.single_apply,
      Prod.mk.injEq, Nat.succ_inj]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · simp

private lemma evalWeyl_derivD (x d : D) (hcomm : d * x - x * d = 1) (f : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (derivD f) = evalWeyl x d f * x - x * evalWeyl x d f := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivD_zero, evalWeyl_zero]
  | add f g ihf ihg =>
    rw [derivD_add, evalWeyl_add, evalWeyl_add, ihf, ihg, add_mul, mul_add]
    abel
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [derivD_single, evalWeyl_single]
    have hcx : x * algebraMap ℂ D c = algebraMap ℂ D c * x := (Algebra.commutes c x).symm
    have hcomm_xi : x * (algebraMap ℂ D c * x ^ i * d ^ j) =
        algebraMap ℂ D c * x ^ i * (x * d ^ j) := by
      calc x * (algebraMap ℂ D c * x ^ i * d ^ j)
          = (x * algebraMap ℂ D c) * x ^ i * d ^ j := by simp only [mul_assoc]
        _ = (algebraMap ℂ D c * x) * x ^ i * d ^ j := by rw [hcx]
        _ = algebraMap ℂ D c * (x * x ^ i) * d ^ j := by simp only [mul_assoc]
        _ = algebraMap ℂ D c * (x ^ i * x) * d ^ j := by rw [pow_mul_comm']
        _ = algebraMap ℂ D c * x ^ i * (x * d ^ j) := by simp only [mul_assoc]
    cases j with
    | zero =>
      simp only [↓reduceIte, evalWeyl_zero]
      rw [hcomm_xi, pow_zero, mul_one, mul_one, sub_self]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, evalWeyl_single]
      rw [hcomm_xi, mul_assoc (algebraMap ℂ D c * x ^ i), d_pow_mul_x x d hcomm (j + 1)]
      simp only [Nat.add_sub_cancel, mul_add, add_sub_cancel_left]
      have hcast : algebraMap ℂ D (((j + 1 : ℕ) : ℂ) * c) =
          algebraMap ℂ D c * ((j + 1 : ℕ) : D) := by
        rw [mul_comm, map_mul, map_natCast]
      rw [hcast]
      calc algebraMap ℂ D c * ((j + 1 : ℕ) : D) * x ^ i * d ^ j
          = algebraMap ℂ D c * (((j + 1 : ℕ) : D) * x ^ i) * d ^ j := by simp only [mul_assoc]
        _ = algebraMap ℂ D c * (x ^ i * ((j + 1 : ℕ) : D)) * d ^ j := by
            rw [Nat.cast_comm]
        _ = algebraMap ℂ D c * x ^ i * (((j + 1 : ℕ) : D) * d ^ j) := by
            simp only [mul_assoc]

private lemma evalWeyl_derivX (x d : D) (hcomm : d * x - x * d = 1) (f : (ℕ × ℕ) →₀ ℂ) :
    evalWeyl x d (derivX f) = d * evalWeyl x d f - evalWeyl x d f * d := by
  induction f using Finsupp.induction_linear with
  | zero => simp [derivX_zero, evalWeyl_zero]
  | add f g ihf ihg =>
    rw [derivX_add, evalWeyl_add, evalWeyl_add, ihf, ihg, mul_add, add_mul]
    abel
  | single p c =>
    rcases p with ⟨i, j⟩
    rw [derivX_single, evalWeyl_single]
    have hcd : d * algebraMap ℂ D c = algebraMap ℂ D c * d := (Algebra.commutes c d).symm
    have hright : algebraMap ℂ D c * x ^ i * d ^ j * d =
        algebraMap ℂ D c * (x ^ i * d) * d ^ j := by
      calc algebraMap ℂ D c * x ^ i * d ^ j * d
          = algebraMap ℂ D c * x ^ i * (d ^ j * d) := by simp only [mul_assoc]
        _ = algebraMap ℂ D c * x ^ i * (d * d ^ j) := by rw [pow_mul_comm']
        _ = algebraMap ℂ D c * (x ^ i * d) * d ^ j := by simp only [mul_assoc]
    have hleft : d * (algebraMap ℂ D c * x ^ i * d ^ j) =
        algebraMap ℂ D c * (d * x ^ i) * d ^ j := by
      calc d * (algebraMap ℂ D c * x ^ i * d ^ j)
          = (d * algebraMap ℂ D c) * x ^ i * d ^ j := by simp only [mul_assoc]
        _ = (algebraMap ℂ D c * d) * x ^ i * d ^ j := by rw [hcd]
        _ = algebraMap ℂ D c * (d * x ^ i) * d ^ j := by simp only [mul_assoc]
    cases i with
    | zero =>
      simp only [↓reduceIte, evalWeyl_zero]
      rw [hleft, hright, pow_zero, mul_one, one_mul, sub_self]
    | succ i =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, evalWeyl_single]
      rw [hleft, hright, d_mul_x_pow x d hcomm (i + 1)]
      simp only [Nat.add_sub_cancel, mul_add, add_mul, add_sub_cancel_left]
      have hcast : algebraMap ℂ D (((i + 1 : ℕ) : ℂ) * c) =
          algebraMap ℂ D c * ((i + 1 : ℕ) : D) := by
        rw [mul_comm, map_mul, map_natCast]
      rw [hcast]
      simp only [mul_assoc]

private lemma mem_range_evalWeyl_of_mem_adjoin (x d : D) (hcomm : d * x - x * d = 1)
    {a : D} (ha : a ∈ Algebra.adjoin ℂ ({x, d} : Set D)) :
    ∃ f : (ℕ × ℕ) →₀ ℂ, evalWeyl x d f = a := by
  let S : Set D := Set.range (evalWeyl x d)
  have hS_add : ∀ {u v : D}, u ∈ S → v ∈ S → u + v ∈ S := by
    rintro u v ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, evalWeyl_add x d f g⟩
  have hS_smul : ∀ (c : ℂ) {u : D}, u ∈ S → algebraMap ℂ D c * u ∈ S := by
    rintro c u ⟨f, rfl⟩
    exact ⟨c • f, evalWeyl_smul x d c f⟩
  have hS_one : (1 : D) ∈ S := by
    refine ⟨Finsupp.single (0, 0) 1, ?_⟩
    simp [evalWeyl_single]
  have hS_mul_d : ∀ {u : D}, u ∈ S → u * d ∈ S := by
    rintro u ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ?_⟩
      simp [evalWeyl_zero]
    | add f g ihf ihg =>
      rw [evalWeyl_add, add_mul]
      exact hS_add ihf ihg
    | single p c =>
      rcases p with ⟨i, j⟩
      refine ⟨Finsupp.single (i, j + 1) c, ?_⟩
      rw [evalWeyl_single, evalWeyl_single, pow_succ, ← mul_assoc]
  have hS_mul_x : ∀ {u : D}, u ∈ S → u * x ∈ S := by
    rintro u ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, ?_⟩
      simp [evalWeyl_zero]
    | add f g ihf ihg =>
      rw [evalWeyl_add, add_mul]
      exact hS_add ihf ihg
    | single p c =>
      rcases p with ⟨i, j⟩
      rw [evalWeyl_single, mul_assoc, d_pow_mul_x x d hcomm j, mul_add]
      have h1 : algebraMap ℂ D c * x ^ i * (x * d ^ j) ∈ S := by
        refine ⟨Finsupp.single (i + 1, j) c, ?_⟩
        rw [evalWeyl_single, pow_succ]
        simp only [mul_assoc]
      have h2 : algebraMap ℂ D c * x ^ i * ((j : D) * d ^ (j - 1)) ∈ S := by
        refine ⟨Finsupp.single (i, j - 1) (c * (j : ℂ)), ?_⟩
        rw [evalWeyl_single, map_mul, map_natCast]
        calc algebraMap ℂ D c * (j : D) * x ^ i * d ^ (j - 1)
            = algebraMap ℂ D c * ((j : D) * x ^ i) * d ^ (j - 1) := by simp only [mul_assoc]
          _ = algebraMap ℂ D c * (x ^ i * (j : D)) * d ^ (j - 1) := by rw [Nat.cast_comm]
          _ = algebraMap ℂ D c * x ^ i * ((j : D) * d ^ (j - 1)) := by simp only [mul_assoc]
      exact hS_add h1 h2
  let M : Subalgebra ℂ D :=
    { carrier := {b : D | ∀ u ∈ S, u * b ∈ S}
      mul_mem' := fun hb₁ hb₂ u hu => by
        rw [← mul_assoc]
        exact hb₂ _ (hb₁ u hu)
      one_mem' := fun u hu => by simpa using hu
      add_mem' := fun hb₁ hb₂ u hu => by
        rw [mul_add]
        exact hS_add (hb₁ u hu) (hb₂ u hu)
      zero_mem' := fun u _ => by
        refine ⟨0, ?_⟩
        simp [evalWeyl_zero]
      algebraMap_mem' := fun c u hu => by
        rw [← Algebra.commutes c u]
        exact hS_smul c hu }
  have hadj : Algebra.adjoin ℂ ({x, d} : Set D) ≤ M := by
    apply Algebra.adjoin_le
    intro b hb
    rcases hb with rfl | rfl
    · intro u hu; exact hS_mul_x hu
    · intro u hu; exact hS_mul_d hu
  have haM : a ∈ M := hadj ha
  simpa [S] using haM 1 hS_one

private def totalDeg (f : (ℕ × ℕ) →₀ ℂ) : ℕ :=
  f.support.sup fun p => p.1 + p.2

private lemma totalDeg_derivD_lt {f : (ℕ × ℕ) →₀ ℂ} (hpos : 0 < totalDeg f) :
    totalDeg (derivD f) < totalDeg f := by
  change (derivD f).support.sup (fun p => p.1 + p.2) < totalDeg f
  rw [Finset.sup_lt_iff hpos]
  intro p hp
  have hne : ((p.2 + 1 : ℕ) : ℂ) * f (p.1, p.2 + 1) ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hf : (p.1, p.2 + 1) ∈ f.support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hle : p.1 + (p.2 + 1) ≤ totalDeg f :=
    Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hf
  omega

private lemma totalDeg_derivX_lt {f : (ℕ × ℕ) →₀ ℂ} (hpos : 0 < totalDeg f) :
    totalDeg (derivX f) < totalDeg f := by
  change (derivX f).support.sup (fun p => p.1 + p.2) < totalDeg f
  rw [Finset.sup_lt_iff hpos]
  intro p hp
  have hne : ((p.1 + 1 : ℕ) : ℂ) * f (p.1 + 1, p.2) ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hf : (p.1 + 1, p.2) ∈ f.support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hle : (p.1 + 1) + p.2 ≤ totalDeg f :=
    Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hf
  omega

private lemma exists_deriv_ne_zero {f : (ℕ × ℕ) →₀ ℂ} (hpos : 0 < totalDeg f) :
    derivD f ≠ 0 ∨ derivX f ≠ 0 := by
  have hex : ∃ p ∈ f.support, 0 < p.1 + p.2 := by
    by_contra hall
    push Not at hall
    have hle : totalDeg f ≤ 0 := Finset.sup_le fun p hp => hall p hp
    omega
  obtain ⟨⟨i, j⟩, hij, hsum⟩ := hex
  have hfij : f (i, j) ≠ 0 := Finsupp.mem_support_iff.mp hij
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · right
    have hi : 0 < i := by omega
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    intro h0
    have hval := congrArg (fun g : (ℕ × ℕ) →₀ ℂ => g (i', 0)) h0
    simp only [derivX_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hval
    rcases hval with hnat | hzero
    · omega
    · exact hfij hzero
  · left
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
    intro h0
    have hval := congrArg (fun g : (ℕ × ℕ) →₀ ℂ => g (i, j')) h0
    simp only [derivD_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hval
    rcases hval with hnat | hzero
    · omega
    · exact hfij hzero

private lemma evalWeyl_of_totalDeg_eq_zero (x d : D) {f : (ℕ × ℕ) →₀ ℂ} (h0 : totalDeg f = 0) :
    evalWeyl x d f = algebraMap ℂ D (f (0, 0)) := by
  have hsub : f.support ⊆ {(0, 0)} := by
    intro p hp
    have hle : p.1 + p.2 ≤ 0 := h0 ▸ Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) hp
    have hp0 : p = (0, 0) := Prod.ext (by omega) (by omega)
    exact Finset.mem_singleton.mpr hp0
  have heq : f = Finsupp.single (0, 0) (f (0, 0)) := by
    ext p
    by_cases hp : p = (0, 0)
    · subst hp; simp
    · rw [Finsupp.single_apply, if_neg (Ne.symm hp)]
      by_contra hne
      have hmem := hsub (Finsupp.mem_support_iff.mpr hne)
      exact hp (Finset.mem_singleton.mp hmem)
  conv_lhs => rw [heq]
  simp [evalWeyl_single]

private lemma evalWeyl_injective (x d : D) (hcomm : d * x - x * d = 1) :
    Function.Injective (evalWeyl x d) := by
  have hker : ∀ n : ℕ, ∀ f : (ℕ × ℕ) →₀ ℂ, totalDeg f = n → evalWeyl x d f = 0 → f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hn hzero
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have hval := evalWeyl_of_totalDeg_eq_zero x d hn
        rw [hzero] at hval
        have hc0 : f (0, 0) = 0 := (algebraMap ℂ D).injective (by rw [map_zero]; exact hval.symm)
        ext p
        by_cases hp : p = (0, 0)
        · subst hp; simp [hc0]
        · by_contra hne
          have hle : p.1 + p.2 ≤ 0 :=
            hn ▸ Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + q.2) (Finsupp.mem_support_iff.mpr hne)
          exact hp (Prod.ext (by omega) (by omega))
      · rcases exists_deriv_ne_zero (hn ▸ hpos) with hd | hx
        · exfalso
          have hdz : evalWeyl x d (derivD f) = 0 := by
            rw [evalWeyl_derivD x d hcomm, hzero, zero_mul, mul_zero, sub_self]
          exact hd (ih _ (hn ▸ totalDeg_derivD_lt (hn ▸ hpos)) (derivD f) rfl hdz)
        · exfalso
          have hxz : evalWeyl x d (derivX f) = 0 := by
            rw [evalWeyl_derivX x d hcomm, hzero, mul_zero, zero_mul, sub_self]
          exact hx (ih _ (hn ▸ totalDeg_derivX_lt (hn ▸ hpos)) (derivX f) rfl hxz)
  intro f g hfg
  have hsub : evalWeyl x d (f - g) = 0 := by
    have h1 : evalWeyl x d (f - g) + evalWeyl x d g = evalWeyl x d f := by
      rw [← evalWeyl_add, sub_add_cancel]
    rw [hfg] at h1
    exact add_right_cancel (h1.trans (zero_add _).symm)
  exact sub_eq_zero.mp (hker _ (f - g) rfl hsub)

private lemma center_eq_scalars (hD : IsFirstWeylDivisionAlgebra D)
    {w : D} (hw : ∀ z : D, w * z = z * w) :
    ∃ μ : ℂ, w = algebraMap ℂ D μ := by
  classical
  obtain ⟨x, d, hcomm, hfrac⟩ := hD
  have hinj := evalWeyl_injective x d hcomm
  let P : ℕ → Prop := fun n =>
    ∃ f g : (ℕ × ℕ) →₀ ℂ, f ≠ 0 ∧ totalDeg f = n ∧ w * evalWeyl x d f = evalWeyl x d g
  have hexP : ∃ n, P n := by
    obtain ⟨a, ha, b, hb, hb0, hwb⟩ := hfrac w
    obtain ⟨g, rfl⟩ := mem_range_evalWeyl_of_mem_adjoin x d hcomm ha
    obtain ⟨f, rfl⟩ := mem_range_evalWeyl_of_mem_adjoin x d hcomm hb
    refine ⟨totalDeg f, f, g, ?_, rfl, ?_⟩
    · intro hf0; exact hb0 (by rw [hf0, evalWeyl_zero])
    · rw [hwb, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
  let n₀ := Nat.find hexP
  obtain ⟨f, g, hf0, hdegf, hwg⟩ := Nat.find_spec hexP
  have hn₀ : n₀ = 0 := by
    by_contra hne0
    have hpos : 0 < totalDeg f := by omega
    rcases exists_deriv_ne_zero hpos with hd | hx
    · have hlt : totalDeg (derivD f) < n₀ := by
        have := totalDeg_derivD_lt hpos; omega
      refine Nat.find_min hexP hlt ⟨derivD f, derivD g, hd, rfl, ?_⟩
      rw [evalWeyl_derivD x d hcomm, evalWeyl_derivD x d hcomm, mul_sub, ← mul_assoc, hwg]
      congr 1
      calc w * (x * evalWeyl x d f)
          = (w * x) * evalWeyl x d f := by rw [mul_assoc]
        _ = (x * w) * evalWeyl x d f := by rw [hw x]
        _ = x * (w * evalWeyl x d f) := by rw [mul_assoc]
        _ = x * evalWeyl x d g := by rw [hwg]
    · have hlt : totalDeg (derivX f) < n₀ := by
        have := totalDeg_derivX_lt hpos; omega
      refine Nat.find_min hexP hlt ⟨derivX f, derivX g, hx, rfl, ?_⟩
      rw [evalWeyl_derivX x d hcomm, evalWeyl_derivX x d hcomm, mul_sub,
        ← mul_assoc w (evalWeyl x d f) d, hwg]
      congr 1
      calc w * (d * evalWeyl x d f)
          = (w * d) * evalWeyl x d f := by rw [mul_assoc]
        _ = (d * w) * evalWeyl x d f := by rw [hw d]
        _ = d * (w * evalWeyl x d f) := by rw [mul_assoc]
        _ = d * evalWeyl x d g := by rw [hwg]
  have hdegf0 : totalDeg f = 0 := hdegf.trans hn₀
  have hfeq : evalWeyl x d f = algebraMap ℂ D (f (0, 0)) := evalWeyl_of_totalDeg_eq_zero x d hdegf0
  have hc0 : f (0, 0) ≠ 0 := by
    intro h0
    have hev0 : evalWeyl x d f = 0 := by rw [hfeq, h0, map_zero]
    exact hf0 (hinj (hev0.trans (evalWeyl_zero x d).symm))
  let h : (ℕ × ℕ) →₀ ℂ := (f (0, 0))⁻¹ • g
  have hwh : w = evalWeyl x d h := by
    rw [evalWeyl_smul, ← hwg, hfeq, ← mul_assoc, Algebra.commutes (f (0, 0))⁻¹ w, mul_assoc,
      ← map_mul, inv_mul_cancel₀ hc0, map_one, mul_one]
  have hdh : derivD h = 0 := by
    apply hinj
    rw [evalWeyl_zero, evalWeyl_derivD x d hcomm, ← hwh, hw x, sub_self]
  have hxh : derivX h = 0 := by
    apply hinj
    rw [evalWeyl_zero, evalWeyl_derivX x d hcomm, ← hwh, hw d, sub_self]
  have hdegh0 : totalDeg h = 0 := by
    by_contra hne
    rcases exists_deriv_ne_zero (Nat.pos_of_ne_zero hne) with hd | hx
    · exact hd hdh
    · exact hx hxh
  exact ⟨h (0, 0), hwh.trans (evalWeyl_of_totalDeg_eq_zero x d hdegh0)⟩

private lemma algEquiv_pow_inner (g : D ≃ₐ[ℂ] D) (c : D)
    (hg : ∀ z : D, g z = c * z * c⁻¹) :
    ∀ k : ℕ, ∀ z : D, (g ^ k) z = c ^ k * z * (c ^ k)⁻¹ := by
  intro k
  induction k with
  | zero =>
    intro z
    simp
  | succ k ih =>
    intro z
    rw [pow_succ', AlgEquiv.mul_apply, hg, ih, pow_succ', mul_inv_rev]
    simp only [mul_assoc]

end WeylAlgebra

end OMA.Proof_mo_458772_R1_H2

theorem OMA.solution : OMA.R_mo_458772_R1.H2 := by
  intro D _ _ hD g n hn hgn ⟨c, hc0, hg⟩
  have hcn_comm : ∀ z : D, c ^ n * z = z * c ^ n := by
    intro z
    have h1 := OMA.Proof_mo_458772_R1_H2.algEquiv_pow_inner g c hg n z
    rw [hgn, AlgEquiv.one_apply] at h1
    have hcn0 : c ^ n ≠ 0 := pow_ne_zero n hc0
    calc c ^ n * z = c ^ n * z * (c ^ n)⁻¹ * c ^ n := by
          rw [mul_assoc, inv_mul_cancel₀ hcn0, mul_one]
      _ = z * c ^ n := by rw [← h1]
  obtain ⟨μ, hμ⟩ := OMA.Proof_mo_458772_R1_H2.center_eq_scalars hD hcn_comm
  have hμ0 : μ ≠ 0 := by
    intro h0
    have : c ^ n = 0 := by rw [hμ, h0, map_zero]
    exact pow_ne_zero n hc0 this
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq μ hn
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hn)] at hlam
    exact hμ0 hlam.symm
  let u : D := algebraMap ℂ D lam⁻¹ * c
  have hun : u ^ n = 1 := by
    have hcomm_u : Commute (algebraMap ℂ D lam⁻¹) c := Algebra.commutes lam⁻¹ c
    rw [hcomm_u.mul_pow, ← map_pow, hμ, ← map_mul, inv_pow, hlam, inv_mul_cancel₀ hμ0, map_one]
  let P : Polynomial ℂ := Polynomial.X ^ n - 1
  have hPmonic : P.Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt hn)
  have hPsplits : P.Splits := IsAlgClosed.splits P
  have hPeq : P = (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have h := hPsplits.eq_prod_roots
    rw [hPmonic.leadingCoeff, map_one, one_mul] at h
    exact h
  let L : List ℂ := P.roots.toList
  have hPList : P = (L.map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [hPeq]
    have hcoe : (L : Multiset ℂ) = P.roots := Multiset.coe_toList P.roots
    rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
  have haeval0 : Polynomial.aeval u P = 0 := by
    simp [P, hun]
  rw [hPList, map_list_prod, List.map_map] at haeval0
  obtain ⟨a, ha, ha0⟩ := OMA.Proof_mo_458772_R1_H2.list_prod_eq_zero_of_divisionRing haeval0
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp ha
  simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero] at ha0
  have hc_scalar : c = algebraMap ℂ D (lam * r) := by
    rw [map_mul, ← ha0]
    dsimp only [u]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam0, map_one, one_mul]
  ext z
  rw [hg z, AlgEquiv.one_apply, hc_scalar, Algebra.commutes (lam * r) z, mul_assoc,
    ← hc_scalar, mul_inv_cancel₀ hc0, mul_one]
