import OMAStatements.S_mo_136829

namespace OMA.P_mo_136829

open OMA.S_mo_136829 Topology

variable {n : ℕ}

lemma prod_act (σ : Fin (n + 1) → ℂˣ) (h : ∏ i, σ i = 1) (t : Fin (n + 1) → ℂ) :
    ∏ i, actBase σ t i = ∏ i, t i := by
  have : ∏ i, (σ i : ℂ) = 1 := by rw [← Units.coe_prod, h, Units.val_one]
  simp only [actBase, Finset.prod_mul_distrib, this, one_mul]

/-- Two points with the same zero set and the same product, are in one orbit. -/
lemma orbit {t t' : Fin (n + 1) → ℂ} (hz : ∀ i, t i = 0 ↔ t' i = 0) (hp : ∏ i, t i = ∏ i, t' i) :
    rel actBase t t' := by
  classical
  by_cases h : ∃ i0, t i0 = 0
  · obtain ⟨i0, h0⟩ := h
    let τ : Fin (n + 1) → ℂˣ := fun i => if h : t i = 0 then 1 else Units.mk0 (t' i / t i)
      (div_ne_zero (fun h' => h ((hz i).2 h')) h)
    refine ⟨Function.update τ i0 (∏ i ∈ Finset.univ.erase i0, τ i)⁻¹, ?_, ?_⟩
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), Function.update_self]
      have : ∏ x ∈ Finset.univ.erase i0, Function.update τ i0 (∏ i ∈ Finset.univ.erase i0, τ i)⁻¹ x =
          ∏ i ∈ Finset.univ.erase i0, τ i :=
        Finset.prod_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [this]
      exact inv_mul_cancel _
    · ext i
      by_cases hi : i = i0
      · subst hi
        simp [actBase, h0, (hz _).1 h0]
      · simp only [actBase, Function.update_of_ne hi, τ]
        split_ifs with h1
        · rw [h1, (hz i).1 h1]; simp
        · simp [div_mul_cancel₀ _ h1]
  · push Not at h
    have h' : ∀ i, t' i ≠ 0 := fun i hi => h i ((hz i).2 hi)
    refine ⟨fun i => Units.mk0 (t' i / t i) (div_ne_zero (h' i) (h i)), ?_, ?_⟩
    · ext
      rw [Units.coe_prod]
      simp only [Units.val_mk0, Finset.prod_div_distrib, Units.val_one]
      rw [hp, div_self (Finset.prod_ne_zero_iff.2 fun i _ => h' i)]
    · ext i
      simp [actBase, div_mul_cancel₀ _ (h i)]

lemma relU {t t' : U n} : rel actU t t' ↔ rel actBase t.1 t'.1 :=
  exists_congr fun _ => and_congr_right fun _ => Subtype.ext_iff

lemma zero_of_rel {t t' : Fin (n + 1) → ℂ} (h : rel actBase t t') : ∀ i, t i = 0 ↔ t' i = 0 := by
  obtain ⟨σ, -, rfl⟩ := h
  intro i
  simp [actBase]

lemma prod_of_rel {t t' : Fin (n + 1) → ℂ} (h : rel actBase t t') : ∏ i, t i = ∏ i, t' i := by
  obtain ⟨σ, h, rfl⟩ := h
  exact (prod_act σ h t).symm

/-- The curve through the i-th coordinate hyperplane. -/
def cv (i : Fin (n + 1)) (z : ℂ) : U n :=
  ⟨Function.update (fun _ => 1) i z, fun a b ha hb => by
    have : ∀ c, Function.update (fun _ => (1 : ℂ)) i z c = 0 → c = i := by
      intro c hc
      by_contra h
      rw [Function.update_of_ne h] at hc
      exact one_ne_zero hc
    rw [this a ha, this b hb]⟩

lemma cv_cont (i : Fin (n + 1)) : Continuous (cv (n := n) i) :=
  Continuous.subtype_mk (f := fun z : ℂ => Function.update (fun _ => (1 : ℂ)) i z)
    (continuous_const.update i continuous_id) _

lemma cv_prod (i : Fin (n + 1)) (z : ℂ) : ∏ j, (cv i z).1 j = z := by
  classical
  simp only [cv]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp

lemma cv_zero (i j : Fin (n + 1)) (z : ℂ) : (cv i z).1 j = 0 ↔ j = i ∧ z = 0 := by
  by_cases h : j = i
  · subst h; simp [cv]
  · simp [cv, h]

def qm (n : ℕ) : Quot (rel (actU (n := n))) → ℂ :=
  Quot.lift (fun t => ∏ i, t.1 i) fun _ _ h => prod_of_rel (relU.1 h)

lemma U_cont : Continuous fun t : U n => t.1 := continuous_subtype_val

lemma prod_cont : Continuous fun t : U n => ∏ i, t.1 i :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).comp U_cont

lemma qm_cont : Continuous (qm n) := continuous_quot_lift _ prod_cont

/-- The local section through the i-th coordinate hyperplane. -/
def sec (i : Fin (n + 1)) (z : ℂ) : Quot (rel (actU (n := n))) := Quot.mk _ (cv i z)

lemma sec_cont (i : Fin (n + 1)) : Continuous (sec (n := n) i) := continuous_quot_mk.comp (cv_cont i)

lemma qm_sec (i : Fin (n + 1)) (z : ℂ) : qm n (sec i z) = z := cv_prod i z

lemma rel_eq {t t' : U n} (h : (Quot.mk (rel actU) t) = Quot.mk _ t') :
    (∀ i, t.1 i = 0 ↔ t'.1 i = 0) ∧ ∏ i, t.1 i = ∏ i, t'.1 i := by
  refine ⟨fun i => ?_, congrArg (qm n) h⟩
  have := congrArg (Quot.lift (fun t : U n => (t.1 i = 0)) fun a b hab => propext (zero_of_rel (relU.1 hab) i)) h
  exact iff_of_eq this

lemma mk_eq_sec (t : U n) (i : Fin (n + 1)) (h : ∀ j, j ≠ i → t.1 j ≠ 0) :
    Quot.mk _ t = sec i (∏ j, t.1 j) := by
  refine Quot.sound (relU.2 (orbit (fun j => ?_) (cv_prod i _).symm))
  rw [cv_zero, Finset.prod_eq_zero_iff]
  constructor
  · intro hj
    exact ⟨by_contra fun h' => h j h' hj, j, Finset.mem_univ _, hj⟩
  · rintro ⟨rfl, l, -, hl⟩
    by_cases hlj : l = j
    · rwa [hlj] at hl
    · exact absurd hl (h l hlj)

lemma sec_open (i : Fin (n + 1)) : IsOpenMap (sec (n := n) i) := by
  intro W hW
  have : (Quot.mk (rel actU)) ⁻¹' (sec i '' W) =
      {t : U n | (∀ j, j ≠ i → t.1 j ≠ 0) ∧ ∏ j, t.1 j ∈ W} := by
    ext t
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨h1, h2⟩ := rel_eq h
      refine ⟨fun j hj h0 => hj ((cv_zero i j z).1 ((h1 j).2 h0)).1, ?_⟩
      rw [← h2, cv_prod]
      exact hz
    · rintro ⟨h1, h2⟩
      exact ⟨_, h2, (mk_eq_sec t i h1).symm⟩
  rw [← isQuotientMap_quot_mk.isOpen_preimage, this]
  refine IsOpen.inter (s := {t : U n | ∀ j, j ≠ i → t.1 j ≠ 0}) ?_ (hW.preimage prod_cont)
  have : {t : U n | ∀ j, j ≠ i → t.1 j ≠ 0} = ⋂ j : {j // j ≠ i}, {t : U n | t.1 j ≠ 0} := by
    ext t; simp
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun ((continuous_apply _).comp U_cont) continuous_const

lemma sec_inj (i : Fin (n + 1)) : Function.Injective (sec (n := n) i) :=
  Function.LeftInverse.injective (qm_sec i)

lemma exists_sec (x : Quot (rel (actU (n := n)))) : ∃ i, x = sec i (qm n x) := by
  induction x using Quot.ind with
  | mk t =>
    by_cases h : ∃ i, t.1 i = 0
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, mk_eq_sec t i fun j hj h0 => hj (t.2 j i h0 hi)⟩
    · push Not at h
      exact ⟨0, mk_eq_sec t 0 fun j _ => h j⟩

lemma qm_loc : IsLocalHomeomorph (qm n) := by
  refine IsLocalHomeomorph.mk _ fun x => ?_
  obtain ⟨i, hi⟩ := exists_sec x
  have he : IsOpenEmbedding (sec (n := n) i) :=
    .of_continuous_injective_isOpenMap (sec_cont i) (sec_inj i) (sec_open i)
  refine ⟨(he.toOpenPartialHomeomorph _).symm, ?_, ?_⟩
  · simp only [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨_, hi.symm⟩
  · intro y hy
    simp only [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [qm_sec]
    exact ((he.toOpenPartialHomeomorph _).left_inv (x := z) (by simp)).symm

lemma sec_ne {i j : Fin (n + 1)} (h : (sec i 0 : Quot (rel (actU (n := n)))) = sec j 0) : i = j :=
  ((cv_zero j i 0).1 (((rel_eq h).1 i).1 ((cv_zero i i 0).2 ⟨rfl, rfl⟩))).1

lemma sec_eq {i j : Fin (n + 1)} {z : ℂ} (hz : z ≠ 0) : rel actU (cv i z) (cv j z) :=
  relU.2 (orbit (fun l => by rw [cv_zero, cv_zero]; simp [hz]) (by rw [cv_prod, cv_prod]))

theorem main : type_of% @OMA.S_mo_136829.main := by
  intro n
  refine ⟨?_, ⟨qm n, fun _ => rfl, fun z => ⟨sec 0 z, qm_sec 0 z⟩, qm_loc, ?_, ?_⟩, ?_, ?_⟩
  · intro σ t hσ h
    have h1 : ∀ i, t.1 i ≠ 0 → σ i = 1 := by
      intro i hi
      have h2 := congrFun (congrArg Subtype.val h) i
      ext
      exact mul_right_cancel₀ hi (h2.trans (one_mul _).symm)
    by_cases h0 : ∃ i, t.1 i = 0
    · obtain ⟨i, hi⟩ := h0
      have h2 : ∀ j, j ≠ i → σ j = 1 := fun j hj => h1 j fun h' => hj (t.2 j i h' hi)
      rw [Finset.prod_eq_single i (fun j _ hj => h2 j hj) (by simp)] at hσ
      funext j
      by_cases hj : j = i
      · rw [hj, hσ]; rfl
      · exact h2 j hj
    · push Not at h0
      funext j
      exact h1 j (h0 j)
  · intro s hs
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨sec 0 s, qm_sec 0 s⟩, ?_⟩
    rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := exists_sec x
    have hx' : qm n x = s := hx
    rw [hx'] at hi
    exact Subtype.ext (hi.trans (Quot.sound (sec_eq hs)))
  · have : Function.Bijective (fun i : Fin (n + 1) => (⟨sec i 0, qm_sec i 0⟩ : qm n ⁻¹' {0})) := by
      constructor
      · intro i j h
        exact sec_ne (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        obtain ⟨i, hi⟩ := exists_sec x
        have hx' : qm n x = 0 := hx
        rw [hx'] at hi
        exact ⟨i, Subtype.ext hi.symm⟩
    rw [← Nat.card_eq_of_bijective _ this, Nat.card_eq_fintype_card, Fintype.card_fin]
  · classical
    let zs : Quot (rel (actBase (n := n))) → Finset (Fin (n + 1)) :=
      Quot.lift (fun t => Finset.univ.filter fun i => t i = 0) fun a b h => by
        ext i
        simp [zero_of_rel h i]
    let f : {z : Quot (rel (actBase (n := n))) // ∃ t, z = Quot.mk _ t ∧ ∏ i, t i = 0} →
        {S : Finset (Fin (n + 1)) // S ≠ ∅} := fun z => ⟨zs z.1, by
      obtain ⟨z, t, rfl, ht⟩ := z
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 ht
      exact Finset.ne_empty_of_mem (a := i) (by simp [zs, hi])⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨_, t, rfl, ht⟩ ⟨_, t', rfl, ht'⟩ h
        have h1 : zs (Quot.mk _ t) = zs (Quot.mk _ t') := congrArg Subtype.val h
        refine Subtype.ext (Quot.sound (orbit (fun i => ?_) (ht.trans ht'.symm)))
        have := congrArg (fun S => i ∈ S) h1
        simpa [zs] using this
      · rintro ⟨S, hS⟩
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
        refine ⟨⟨Quot.mk _ fun j => if j ∈ S then 0 else 1, _, rfl,
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])⟩, Subtype.ext ?_⟩
        ext j
        simp [f, zs]
    rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    simp
  · intro hn M _ act p s hp hs h1 h2 h3 q hq hsep
    let i : Fin (n + 1) := 0
    let j : Fin (n + 1) := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    let P : Fin (n + 1) → ℂ → Quot (rel act) := fun l z => Quot.mk _ (s (cv l z))
    have hP : ∀ l, Continuous (P l) := fun l => continuous_quot_mk.comp (hs.comp (cv_cont l))
    have hne : P i 0 ≠ P j 0 := by
      intro h
      have h4 : ∀ a b, rel act a b → (p a i = 0) = (p b i = 0) := by
        rintro a _ ⟨σ, hσ, rfl⟩
        rw [h1 σ a hσ]
        simp [actBase]
      have h5 := congrArg (Quot.lift (fun m => (p m i = 0)) h4) h
      have h6 : ((cv i 0).1 i = 0) = ((cv j 0).1 i = 0) := by
        rw [← h3 (cv i 0), ← h3 (cv j 0)]; exact h5
      have h7 := (cv_zero j i 0).1 (h6.mp ((cv_zero i i 0).2 ⟨rfl, rfl⟩))
      exact hij h7.1
    have hqP : ∀ l, q (P l 0) = 0 := by
      intro l
      rw [hq, h3, cv_prod]
    obtain ⟨V, W, hV, hW, hiV, hjW, hd⟩ := hsep (P i 0) (P j 0) ((hqP i).trans (hqP j).symm) hne
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), P i z ∈ V ∧ P j z ∈ W :=
      ((hP i).continuousAt.eventually (hV.mem_nhds hiV)).and ((hP j).continuousAt.eventually (hW.mem_nhds hjW))
    obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] 0)).exists
    have : P i z = P j z := by
      obtain ⟨σ, hσ, h⟩ := sec_eq (i := i) (j := j) (hz0 : z ≠ 0)
      exact Quot.sound ⟨σ, hσ, by rw [← h2 σ _ hσ, ← h]⟩
    exact Set.disjoint_left.1 hd hz1 (this ▸ hz2)

end OMA.P_mo_136829

theorem OMA.solution : type_of% @OMA.S_mo_136829.main := by
  exact OMA.P_mo_136829.main
