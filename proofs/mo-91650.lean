import OMAStatements.S_mo_91650
import Mathlib

open OMA.S_mo_91650

private lemma proj_of_mem {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
    {i j : ℕ} {a : A} (ha : a ∈ 𝒜 i) : GradedRing.proj 𝒜 j a = if j = i then a else 0 := by
  by_cases h : j = i
  · subst h
    simp only [↓reduceIte, GradedRing.proj_apply]
    have hd : DirectSum.decompose 𝒜 a j = ⟨a, ha⟩ := by
      have := DirectSum.decompose_of_mem_same 𝒜 ha
      exact Subtype.ext this
    rw [hd]
  · simp only [h, ↓reduceIte, GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 ha (Ne.symm h)

open Classical in
private lemma sum_proj {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜] (a : A) :
    ∑ i ∈ (DirectSum.decompose 𝒜 a).support, GradedRing.proj 𝒜 i a = a := by
  simpa [GradedRing.proj_apply] using DirectSum.sum_support_decompose 𝒜 a

theorem OMA.solution : type_of% @OMA.S_mo_91650.main := by
  classical
  refine ⟨?_, ?_⟩
  · -- First part: rational coefficients
    intro K A _ _ 𝒜 _ d deg ch td χ hdeg_supp htd hHRR
    obtain ⟨u, rfl⟩ := htd
    have hmatch : ∀ x : K, x ∈ numIdeal χ ↔ ch x ∈ numIdeal deg := by
      intro x
      constructor
      · intro hx b
        let y : K := ch.symm (b * (u⁻¹ : Aˣ))
        have h0 : χ (x * y) = 0 := hx y
        rw [hHRR, ch.map_mul] at h0
        simpa [y, mul_assoc] using h0
      · intro hx y
        rw [hHRR, ch.map_mul, mul_assoc]
        exact hx (ch y * (u : A))
    have hmap_eq : Ideal.map ch.toRingHom (numIdeal χ) = numIdeal deg := by
      ext b
      rw [Ideal.mem_map_iff_of_surjective ch.toRingHom ch.surjective]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hmatch x).mp hx
      · intro hb
        exact ⟨ch.symm b, (hmatch _).mpr (by simpa using hb), by simp⟩
    have hquot : Nonempty ((K ⧸ numIdeal χ) ≃+* (A ⧸ numIdeal deg)) :=
      ⟨Ideal.quotientEquiv (numIdeal χ) (numIdeal deg) ch hmap_eq.symm⟩
    have hdeg_mul_eq : ∀ (a b : A) (i j : ℕ), i + j ≠ d →
        deg (GradedRing.proj 𝒜 i a * GradedRing.proj 𝒜 j b) = 0 := by
      intro a b i j hne
      have hmem : GradedRing.proj 𝒜 i a * GradedRing.proj 𝒜 j b ∈ 𝒜 (i + j) :=
        SetLike.mul_mem_graded (GradedRing.proj_apply 𝒜 i a ▸ (DirectSum.decompose 𝒜 a i).2)
          (GradedRing.proj_apply 𝒜 j b ▸ (DirectSum.decompose 𝒜 b j).2)
      exact hdeg_supp (i + j) hne _ hmem
    have hhom : ∀ a ∈ numIdeal deg, ∀ i : ℕ, GradedRing.proj 𝒜 i a ∈ numIdeal deg := by
      intro a ha i b
      rw [← sum_proj 𝒜 b, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i + j = d
      · have h0 : deg (a * GradedRing.proj 𝒜 j b) = 0 := ha _
        have hexp : deg (a * GradedRing.proj 𝒜 j b) =
            ∑ k ∈ (DirectSum.decompose 𝒜 a).support,
              deg (GradedRing.proj 𝒜 k a * GradedRing.proj 𝒜 j b) := by
          conv_lhs => rw [← sum_proj 𝒜 a]
          rw [Finset.sum_mul, map_sum]
        rw [hexp] at h0
        by_cases hmem : i ∈ (DirectSum.decompose 𝒜 a).support
        · rw [Finset.sum_eq_single i] at h0
          · exact h0
          · intro k _ hki
            exact hdeg_mul_eq a b k j (by omega)
          · intro hi; exact absurd hmem hi
        · have hzero : GradedRing.proj 𝒜 i a = 0 := by
            simp only [GradedRing.proj_apply]
            have : DirectSum.decompose 𝒜 a i = 0 := by
              by_contra hne
              exact hmem (DFinsupp.mem_support_iff.mpr hne)
            simp [this]
          simp [hzero]
      · exact hdeg_mul_eq a b i j hij
    have hpair : ∀ p : ℕ, ∀ a ∈ 𝒜 p,
        (p ≤ d → (a ∈ numIdeal deg ↔ ∀ b ∈ 𝒜 (d - p), deg (a * b) = 0)) ∧
        (d < p → a ∈ numIdeal deg) := by
      intro p a ha
      constructor
      · intro hp
        constructor
        · intro hmem b _
          exact hmem b
        · intro hzero b
          rw [← sum_proj 𝒜 b, Finset.mul_sum, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          have hbj : GradedRing.proj 𝒜 j b ∈ 𝒜 j :=
            GradedRing.proj_apply 𝒜 j b ▸ (DirectSum.decompose 𝒜 b j).2
          by_cases hj : j = d - p
          · subst hj; exact hzero _ hbj
          · exact hdeg_supp (p + j) (by omega) _ (SetLike.mul_mem_graded ha hbj)
      · intro hp b
        rw [← sum_proj 𝒜 b, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hbj : GradedRing.proj 𝒜 j b ∈ 𝒜 j :=
          GradedRing.proj_apply 𝒜 j b ▸ (DirectSum.decompose 𝒜 b j).2
        exact hdeg_supp (p + j) (by omega) _ (SetLike.mul_mem_graded ha hbj)
    have hgr : ∀ p : ℕ, ∀ x ∈ fil 𝒜 ch p,
        GradedRing.proj 𝒜 p (ch x) ∈ numIdeal deg ↔ ∃ n ∈ numIdeal χ, x - n ∈ fil 𝒜 ch (p + 1) := by
      intro p x hx
      have hp_mem : GradedRing.proj 𝒜 p (ch x) ∈ 𝒜 p :=
        GradedRing.proj_apply 𝒜 p (ch x) ▸ (DirectSum.decompose 𝒜 (ch x) p).2
      constructor
      · intro hnum
        let n : K := ch.symm (GradedRing.proj 𝒜 p (ch x))
        refine ⟨n, (hmatch n).mpr (by simpa [n] using hnum), ?_⟩
        intro i hi
        rw [map_sub, map_sub]
        have hcn : ch n = GradedRing.proj 𝒜 p (ch x) := by simp [n]
        rw [hcn, proj_of_mem 𝒜 hp_mem]
        by_cases hip : i = p
        · subst hip; simp
        · simp [hip, hx i (by omega)]
      · rintro ⟨n, hn, hfil⟩
        have h0 : GradedRing.proj 𝒜 p (ch (x - n)) = 0 := hfil p (by omega)
        rw [map_sub, map_sub, sub_eq_zero] at h0
        rw [h0]
        exact hhom (ch n) ((hmatch n).mp hn) p
    have hsurj : ∀ p : ℕ, ∀ a ∈ 𝒜 p, ∃ x ∈ fil 𝒜 ch p, GradedRing.proj 𝒜 p (ch x) = a := by
      intro p a ha
      refine ⟨ch.symm a, ?_, ?_⟩
      · intro i hi
        rw [ch.apply_symm_apply, proj_of_mem 𝒜 ha, if_neg (by omega)]
      · rw [ch.apply_symm_apply, proj_of_mem 𝒜 ha, if_pos rfl]
    exact ⟨hmatch, hquot, hhom, hpair, hgr, hsurj⟩
  · -- Second part: integer coefficients
    intro K _ χ F pt hpt hχpt hF
    have htf : ∀ (m : ℤ) (x : K), m ≠ 0 → m • x ∈ numIdeal χ → x ∈ numIdeal χ := by
      intro m x hm hmx y
      have h0 : χ (m • x * y) = 0 := hmx y
      rw [smul_mul_assoc, map_zsmul, smul_eq_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hm
    have hsat : ∀ (m : ℤ) (x : K), m ≠ 0 → (∃ f ∈ F, m • x - f ∈ numIdeal χ) →
        ∃ f ∈ F, x - f ∈ numIdeal χ := by
      rintro m x hm ⟨f, hf, hdiff⟩
      have h0 : χ ((m • x - f) * 1) = 0 := hdiff 1
      rw [mul_one, map_sub, map_zsmul, smul_eq_mul] at h0
      have hχf : χ f = m * χ x := (sub_eq_zero.mp h0).symm
      have hfnum : f - χ f • pt ∈ numIdeal χ := hF f hf
      have hmx_num : m • (x - χ x • pt) ∈ numIdeal χ := by
        have heq : m • (x - χ x • pt) = (m • x - f) + (f - χ f • pt) := by
          rw [hχf, smul_sub, ← mul_smul]; abel
        rw [heq]
        exact (numIdeal χ).add_mem hdiff hfnum
      exact ⟨χ x • pt, F.zsmul_mem hpt (χ x), htf m _ hm hmx_num⟩
    have hcyc : ∀ y ∈ F, ∃! k : ℤ, y - k • pt ∈ numIdeal χ := by
      intro y hy
      refine ⟨χ y, hF y hy, fun k hk => ?_⟩
      have h0 : χ ((y - k • pt) * 1) = 0 := hk 1
      rw [mul_one, map_sub, map_zsmul, smul_eq_mul, hχpt, mul_one] at h0
      exact (sub_eq_zero.mp h0).symm
    exact ⟨htf, hsat, hcyc⟩
