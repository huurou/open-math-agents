import OMAStatements.S_mo_433350

namespace OMA.P_mo_433350

open Polynomial OMA.S_mo_433350

lemma fmul_apply (u v : F) : fmul u v = (u.1 * v.1, u.1 * v.2 + u.2 * v.1) := rfl
lemma fd_apply (n : ℕ) (c : ℚ) (u : F) : fd n c u = (c • (u.2 * X ^ (n + 1)), 0) := rfl

lemma fdeg_even {n i : ℕ} {u : F} (h : u ∈ fdeg n i) (hi : i % 2 = 0) : u.2 = 0 := by
  ext k
  by_contra hk
  have := h.2 k (by simpa using hk)
  omega

lemma fdeg_odd {n i : ℕ} {u : F} (h : u ∈ fdeg n i) (hi : i % 2 = 1) : u.1 = 0 := by
  ext k
  by_contra hk
  have := h.1 k (by simpa using hk)
  omega

lemma coeff_mul_ne {p q : ℚ[X]} {k : ℕ} (h : (p * q).coeff k ≠ 0) :
    ∃ i j, i + j = k ∧ p.coeff i ≠ 0 ∧ q.coeff j ≠ 0 := by
  rw [coeff_mul] at h
  obtain ⟨⟨i, j⟩, h1, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, j, by simpa using h1, left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩

lemma fspan (n : ℕ) : ⨆ k, fdeg n k = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have h1 : ∀ a : ℚ[X], ((a, 0) : F) ∈ ⨆ k, fdeg n k := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial i r =>
      refine Submodule.mem_iSup_of_mem (2 * i) ⟨fun j hj => ?_, fun j hj => by simp at hj⟩
      rw [coeff_monomial] at hj
      by_cases h : i = j
      · rw [h]
      · simp [h] at hj
  have h2 : ∀ a : ℚ[X], ((0, a) : F) ∈ ⨆ k, fdeg n k := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => simpa using add_mem hp hq
    | monomial i r =>
      refine Submodule.mem_iSup_of_mem (2 * i + (2 * n + 1)) ⟨fun j hj => by simp at hj, fun j hj => ?_⟩
      rw [coeff_monomial] at hj
      by_cases h : i = j
      · rw [h]
      · simp [h] at hj
  simpa using add_mem (h1 a) (h2 b)

lemma findep (n : ℕ) : iSupIndep (fdeg n) := by
  intro k
  rw [Submodule.disjoint_def]
  intro u hu hu'
  let N : Submodule ℚ F :=
    { carrier := {u | (∀ i, 2 * i = k → u.1.coeff i = 0) ∧ ∀ i, 2 * i + (2 * n + 1) = k → u.2.coeff i = 0}
      add_mem' := fun h h' => ⟨fun i hi => by simp [h.1 i hi, h'.1 i hi], fun i hi => by simp [h.2 i hi, h'.2 i hi]⟩
      zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
      smul_mem' := fun c _ h => ⟨fun i hi => by simp [h.1 i hi], fun i hi => by simp [h.2 i hi]⟩ }
  have hN : (⨆ j, ⨆ (_ : j ≠ k), fdeg n j) ≤ N := by
    refine iSup_le fun j => iSup_le fun hj v hv => ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_contra h; exact hj ((hv.1 i h).symm.trans hi)
    · by_contra h; exact hj ((hv.2 i h).symm.trans hi)
  have h := hN hu'
  refine Prod.ext ?_ ?_ <;> ext i
  · by_contra h'; exact h' (by simpa using h.1 i (hu.1 i (by simpa using h')))
  · by_contra h'; exact h' (by simpa using h.2 i (hu.2 i (by simpa using h')))

lemma f_mul_deg (n : ℕ) : ∀ i j, ∀ u ∈ fdeg n i, ∀ v ∈ fdeg n j, fmul u v ∈ fdeg n (i + j) := by
  rintro i j u ⟨h1, h2⟩ v ⟨h3, h4⟩
  rw [fmul_apply]
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨a, b, h, ha, hb⟩ := coeff_mul_ne hk
    have := h1 a ha; have := h3 b hb; omega
  · by_cases h : (u.1 * v.2).coeff k = 0
    · have hk : (u.2 * v.1).coeff k ≠ 0 := fun h' => hk (by simp [h, h'])
      obtain ⟨a, b, h, ha, hb⟩ := coeff_mul_ne hk
      have := h2 a ha; have := h3 b hb; omega
    · obtain ⟨a, b, h, ha, hb⟩ := coeff_mul_ne h
      have := h1 a ha; have := h4 b hb; omega

lemma f_one_deg (n : ℕ) : ((1, 0) : F) ∈ fdeg n 0 := by
  refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
  by_contra h
  exact hi (by simp [coeff_one]; omega)

lemma f_one_mul  : ∀ u : F, fmul (1, 0) u = u := by
  intro u
  rw [fmul_apply]; ext <;> simp

lemma f_assoc  : ∀ u v w : F, fmul (fmul u v) w = fmul u (fmul v w) := by
  intro u v w
  simp only [fmul_apply]
  refine Prod.ext (mul_assoc _ _ _) ?_
  change u.1 * v.1 * w.2 + (u.1 * v.2 + u.2 * v.1) * w.1 = u.1 * (v.1 * w.2 + v.2 * w.1) + u.2 * (v.1 * w.1)
  ring

lemma f_comm (n : ℕ) : ∀ i j, ∀ u ∈ fdeg n i, ∀ v ∈ fdeg n j, fmul u v = (-1 : ℚ) ^ (i * j) • fmul v u := by
  intro i j u hu v hv
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have he : Even (i * j) := (Nat.even_iff.2 hi).mul_right j
    rw [he.neg_one_pow, one_smul]
    simp only [fmul_apply]
    refine Prod.ext (mul_comm _ _) ?_
    change u.1 * v.2 + u.2 * v.1 = v.1 * u.2 + v.2 * u.1
    ring
  · rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · have he : Even (i * j) := (Nat.even_iff.2 hj).mul_left i
      rw [he.neg_one_pow, one_smul]
      simp only [fmul_apply]
      refine Prod.ext (mul_comm _ _) ?_
      change u.1 * v.2 + u.2 * v.1 = v.1 * u.2 + v.2 * u.1
      ring
    · simp only [fmul_apply, fdeg_odd hu hi, fdeg_odd hv hj]
      simp

lemma f_d_deg (n : ℕ) (c : ℚ) : ∀ i, ∀ u ∈ fdeg n i, fd n c u ∈ fdeg n (i + 1) := by
  rintro i u ⟨_, h2⟩
  rw [fd_apply]
  refine ⟨fun k hk => ?_, fun k hk => by simp at hk⟩
  have hk' : (u.2 * X ^ (n + 1)).coeff k ≠ 0 := fun h => hk (by simp only [coeff_smul, h, smul_zero])
  rw [coeff_mul_X_pow'] at hk'
  by_cases h : n + 1 ≤ k
  · rw [if_pos h] at hk'
    have := h2 _ hk'; omega
  · rw [if_neg h] at hk'; exact absurd rfl hk'

lemma f_d_d (n : ℕ) (c : ℚ) : ∀ u : F, fd n c (fd n c u) = 0 := by
  intro u
  simp [fd_apply]

lemma f_leibniz (n : ℕ) (c : ℚ) : ∀ i, ∀ u ∈ fdeg n i, ∀ v : F, fd n c (fmul u v) = fmul (fd n c u) v + (-1 : ℚ) ^ i • fmul u (fd n c v) := by
  intro i u hu v
  simp only [fmul_apply, fd_apply]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · rw [(Nat.even_iff.2 hi).neg_one_pow, one_smul, fdeg_even hu hi]
    refine Prod.ext ?_ ?_
    · simp [mul_assoc]
    · simp
  · rw [(Nat.odd_iff.2 hi).neg_one_pow, fdeg_odd hu hi]
    refine Prod.ext ?_ ?_
    · simp; ring_nf
    · simp [mul_assoc, mul_comm, mul_left_comm]

lemma cdga (n : ℕ) (c : ℚ) : IsCDGA (Sul n c) where
  indep := findep n
  span := fspan n
  mul_deg := f_mul_deg n
  one_deg := f_one_deg n
  one_mul := f_one_mul
  assoc := f_assoc
  comm := f_comm n
  d_deg := f_d_deg n c
  d_d := f_d_d n c
  leibniz := f_leibniz n c

/-- All cocycles of degree k are coboundaries. -/
def Van (k : ℕ) (S : DGA) : Prop := ∀ u ∈ S.deg k, S.d u = 0 → ∃ v, S.d v = u

lemma van_iff {k : ℕ} {S T : DGA} (h : QIso S T) : Van k S ↔ Van k T := by
  obtain ⟨f, _, _, f3, f4, f5, f6⟩ := h
  constructor
  · intro h w hw hd
    obtain ⟨u, hu, hu0, v, hv⟩ := f6 k w hw hd
    obtain ⟨t, rfl⟩ := h u hu hu0
    refine ⟨v + f t, ?_⟩
    rw [map_add, ← hv, ← f4]; abel
  · intro h u hu hd
    exact f5 k u hu hd (h (f u) (f3 k u hu) (by rw [← f4, hd, map_zero]))

lemma van_equiv {k : ℕ} {S T : DGA} (h : Equivalent S T) : Van k S ↔ Van k T := by
  induction h with
  | rel _ _ h => exact van_iff h
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

lemma van_c (n : ℕ) {c : ℚ} (hc : c ≠ 0) : Van (2 * n + 2) (Sul n c) := by
  intro u hu _
  have h2 : u.2 = 0 := fdeg_even hu (by omega)
  refine ⟨((0, C (c⁻¹ * u.1.coeff (n + 1))) : F), ?_⟩
  change fd n c _ = u
  rw [fd_apply]
  refine Prod.ext ?_ h2.symm
  ext i
  change (c • (C (c⁻¹ * u.1.coeff (n + 1)) * X ^ (n + 1))).coeff i = u.1.coeff i
  rw [coeff_smul, coeff_C_mul_X_pow]
  by_cases h : i = n + 1
  · rw [if_pos h, h, smul_eq_mul, mul_inv_cancel_left₀ hc]
  · rw [if_neg h, smul_zero]
    by_contra h'
    have := hu.1 i (Ne.symm h')
    omega

lemma not_van_0 (n : ℕ) : ¬ Van (2 * n + 2) (Sul n 0) := by
  intro h
  obtain ⟨v, hv⟩ := h ((X ^ (n + 1), 0) : F) ⟨fun i hi => by
    have hi : (X ^ (n + 1) : ℚ[X]).coeff i ≠ 0 := hi
    rw [coeff_X_pow] at hi
    by_cases h : i = n + 1
    · omega
    · simp [h] at hi, fun i hi => by simp at hi⟩ (by
    change fd n 0 _ = 0
    rw [fd_apply]; simp)
  have key : ∀ v : F, fd n 0 v ≠ (X ^ (n + 1), 0) := by
    intro v hv
    rw [fd_apply, zero_smul] at hv
    have := congrArg Prod.fst hv
    exact pow_ne_zero (n + 1) X_ne_zero this.symm
  exact key v hv

lemma pos_X' (n : ℕ) (p : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) : ((p * X ^ m, 0) : F) ∈ ⨆ k, fdeg n (k + 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : ((((p + q) * X ^ m, 0) : F)) = ((p * X ^ m, 0) : F) + ((q * X ^ m, 0) : F) := by
      ext <;> simp [add_mul]
    rw [this]; exact add_mem hp hq
  | monomial i r =>
    refine Submodule.mem_iSup_of_mem (2 * (i + m) - 1) ?_
    refine ⟨fun j hj => ?_, fun j hj => by simp at hj⟩
    have hj : (monomial i r * X ^ m).coeff j ≠ 0 := hj
    rw [coeff_mul_X_pow'] at hj
    by_cases h : m ≤ j
    · rw [if_pos h, coeff_monomial] at hj
      by_cases h' : i = j - m
      · omega
      · simp [h'] at hj
    · simp [h] at hj

lemma pos_X (n : ℕ) (c : ℚ) (p : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) : ((p * X ^ m, 0) : F) ∈ pos (Sul n c) := pos_X' n p m hm

lemma pos_x (n : ℕ) (c : ℚ) : ((X, 0) : F) ∈ pos (Sul n c) := by
  have h := pos_X' n 1 1 le_rfl
  rw [one_mul, pow_one] at h
  exact h

lemma d_pos3 (n : ℕ) (hn : 2 ≤ n) (c : ℚ) (u : F) : fd n c u ∈ pos3 (Sul n c) := by
  refine Submodule.subset_span ⟨(X, 0), pos_x n c, (X, 0), pos_x n c,
    ((c • u.2) * X ^ (n - 1), 0), pos_X n c _ (n - 1) (by omega), ?_⟩
  change _ = fmul (fmul (X, 0) (X, 0)) _
  rw [fd_apply]
  simp only [fmul_apply]
  refine Prod.ext ?_ (by simp)
  change c • (u.2 * X ^ (n + 1)) = X * X * (c • u.2 * X ^ (n - 1))
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, smul_mul_assoc, mul_smul_comm]
  congr 1; ring

lemma d_pos2 (n : ℕ) (hn : 1 ≤ n) (c : ℚ) (u : F) : fd n c u ∈ pos2 (Sul n c) := by
  refine Submodule.subset_span ⟨(X, 0), pos_x n c, ((c • u.2) * X ^ n, 0), pos_X n c _ n hn, ?_⟩
  change _ = fmul (X, 0) _
  rw [fd_apply]
  simp only [fmul_apply]
  refine Prod.ext ?_ (by simp)
  change c • (u.2 * X ^ (n + 1)) = X * (c • u.2 * X ^ n)
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1; ring

lemma pos_dvd (n : ℕ) (c : ℚ) {u : F} (h : u ∈ pos (Sul n c)) : X ∣ u.1 := by
  let N : Submodule ℚ F :=
    { carrier := {u | u.1.coeff 0 = 0}
      add_mem' := fun {a b} h h' => by
        have h : a.1.coeff 0 = 0 := h
        have h' : b.1.coeff 0 = 0 := h'
        simp [h, h']
      zero_mem' := by simp
      smul_mem' := fun c a h => by
        have h : a.1.coeff 0 = 0 := h
        simp [h] }
  have hN : pos (Sul n c) ≤ N := iSup_le fun k v hv => by
    change v.1.coeff 0 = 0
    by_contra h
    have := hv.1 0 h
    omega
  exact X_dvd_iff.2 (hN h)

lemma not_pos3 {c : ℚ} (hc : c ≠ 0) : fd 1 c ((0, 1) : F) ∉ pos3 (Sul 1 c) := by
  intro h
  let N : Submodule ℚ F :=
    { carrier := {u | X ^ 3 ∣ u.1}
      add_mem' := fun h h' => dvd_add h h'
      zero_mem' := dvd_zero _
      smul_mem' := fun c u h => by
        change X ^ 3 ∣ c • u.1
        rw [← C_mul']; exact Dvd.dvd.mul_left h _ }
  have hN : pos3 (Sul 1 c) ≤ N := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, hu, v, hv, t, ht, rfl⟩
    change X ^ 3 ∣ u.1 * v.1 * t.1
    have := mul_dvd_mul (mul_dvd_mul (pos_dvd 1 c hu) (pos_dvd 1 c hv)) (pos_dvd 1 c ht)
    rwa [show (X : ℚ[X]) * X * X = X ^ 3 by ring] at this
  have h1 : X ^ 3 ∣ (c • ((1 : ℚ[X]) * X ^ (1 + 1))) := hN h
  rw [X_pow_dvd_iff] at h1
  have := h1 2 (by norm_num)
  simp [hc] at this

lemma iso_c (n : ℕ) {c c' : ℚ} (hc : c ≠ 0) (hc' : c' ≠ 0) : QIso (Sul n c) (Sul n c') := by
  have key : ∀ {c c' : ℚ}, c ≠ 0 → c' ≠ 0 → ∀ u : F, fd n c' ((u.1, (c / c') • u.2) : F) = fd n c u := by
    intro c c' _ hc' u
    rw [fd_apply, fd_apply]
    refine Prod.ext ?_ rfl
    change c' • ((c / c') • u.2 * X ^ (n + 1)) = c • (u.2 * X ^ (n + 1))
    rw [smul_mul_assoc, smul_smul, mul_div_cancel₀ _ hc']
  let f : F →ₗ[ℚ] F := LinearMap.prodMap LinearMap.id ((c / c') • LinearMap.id)
  have hf : ∀ u : F, f u = (u.1, (c / c') • u.2) := fun u => rfl
  have hr : c / c' ≠ 0 := div_ne_zero hc hc'
  have fd1 : ∀ u : F, (fd n c u).2 = 0 := fun u => rfl
  have com : ∀ u : F, f (fd n c u) = fd n c' (f u) := by
    intro u
    rw [hf (fd n c u), hf u, key hc hc' u]
    refine Prod.ext rfl ?_
    change (c / c') • (fd n c u).2 = (fd n c u).2
    rw [fd1, smul_zero]
  have surj : ∀ w : F, f ((w.1, (c / c')⁻¹ • w.2) : F) = w := by
    intro w
    rw [hf]
    refine Prod.ext rfl ?_
    change (c / c') • (c / c')⁻¹ • w.2 = w.2
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  have inj : Function.Injective f := by
    intro u v h
    rw [hf, hf] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (smul_right_injective _ hr h2)
  have cocyc : ∀ w : F, fd n c' w = 0 → fd n c ((w.1, (c / c')⁻¹ • w.2) : F) = 0 := by
    intro w hd
    refine inj ?_
    rw [com, surj, hd, map_zero]
  have bd : ∀ w : F, w - f ((w.1, (c / c')⁻¹ • w.2) : F) = fd n c' 0 := by
    intro w
    rw [map_zero, surj, sub_self]
  refine ⟨f, ?_, fun u v => ?_, fun k u hu => ?_, com, fun k u _ _ => ?_, fun k w hw hd => ?_⟩
  · change f ((1, 0) : F) = (1, 0)
    rw [hf]; simp
  · change f (fmul u v) = fmul (f u) (f v)
    simp only [hf, fmul_apply]
    refine Prod.ext rfl ?_
    change (c / c') • (u.1 * v.2 + u.2 * v.1) = u.1 * ((c / c') • v.2) + (c / c') • u.2 * v.1
    rw [smul_add, mul_smul_comm, smul_mul_assoc]
  · refine ⟨hu.1, fun i hi => hu.2 i fun h => hi ?_⟩
    change ((c / c') • u.2).coeff i = 0
    rw [coeff_smul, h, smul_zero]
  · rintro ⟨w, hw⟩
    have hw : fd n c' w = f u := hw
    rw [← surj w, ← com] at hw
    exact ⟨_, inj hw⟩
  · have hd : fd n c' w = 0 := hd
    refine ⟨((w.1, (c / c')⁻¹ • w.2) : F), ⟨hw.1, fun i hi => hw.2 i fun h => hi ?_⟩, ?_, 0, ?_⟩
    · change ((c / c')⁻¹ • w.2).coeff i = 0
      rw [coeff_smul, h, smul_zero]
    · exact cocyc w hd
    · exact (bd w)

theorem main :
    (∀ (n : ℕ) (c : ℚ), IsCDGA (Sul n c)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ c : ℚ, c ≠ 0 →
      (∀ u, (Sul n 0).d u ∈ pos3 (Sul n 0)) ∧ (∀ u, (Sul n c).d u ∈ pos3 (Sul n c)) ∧
      ¬ Equivalent (Sul n 0) (Sul n c)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ c : ℚ, (∀ u, (Sul n c).d u ∈ pos2 (Sul n c)) ∧
      ∀ c' : ℚ, c ≠ 0 → c' ≠ 0 → QIso (Sul n c) (Sul n c')) ∧
    ∀ c : ℚ, c ≠ 0 → ∃ u, (Sul 1 c).d u ∉ pos3 (Sul 1 c) := by
  exact ⟨cdga, fun n hn c hc => ⟨d_pos3 n hn 0, d_pos3 n hn c, fun h => not_van_0 n ((van_equiv h).2 (van_c n hc))⟩,
    fun n hn c => ⟨d_pos2 n hn c, fun _ hc hc' => iso_c n hc hc'⟩,
    fun _ hc => ⟨((0, 1) : F), not_pos3 hc⟩⟩

end OMA.P_mo_433350

theorem OMA.solution : type_of% @OMA.S_mo_433350.main := by
  exact OMA.P_mo_433350.main
