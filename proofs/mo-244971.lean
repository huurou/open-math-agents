import OMAStatements.S_mo_244971

open OMA.S_mo_244971 Filter Topology

namespace OMA.P244971

lemma gen_iff {p : ℝ → Prop} : Gen p ↔ ∀ᶠ x in residual ℝ, p x := by
  unfold Gen IsMeagre
  have : {x | ¬ p x}ᶜ = {x | p x} := by ext x; simp
  rw [this]; rfl

lemma isCat_mul {g h : Equiv.Perm ℝ} (hg : IsCat g) (hh : IsCat h) : IsCat (g * h) := by
  refine ⟨hg.1.comp hh.1, hh.2.1.comp hg.2.1, fun A => ?_⟩
  have : (⇑(g * h)) '' A = g '' (h '' A) := by
    rw [Set.image_image]; rfl
  rw [this, hg.2.2, hh.2.2]

lemma isCat_inv {g : Equiv.Perm ℝ} (hg : IsCat g) : IsCat g⁻¹ := by
  refine ⟨hg.2.1, hg.1, fun A => ?_⟩
  rw [← hg.2.2 ((⇑g⁻¹) '' A), Set.image_image]
  simp

def GG : Subgroup (Equiv.Perm ℝ) where
  carrier := {g | IsCat g}
  mul_mem' := fun h1 h2 => isCat_mul h1 h2
  one_mem' := ⟨measurable_id, measurable_id, fun A => by simp⟩
  inv_mem' := fun h => isCat_inv h

lemma mem_GG {g : Equiv.Perm ℝ} : g ∈ GG ↔ IsCat g := Iff.rfl

lemma meagre_singleton (y : ℝ) : IsMeagre ({y} : Set ℝ) :=
  residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton y)

lemma isCat_swap (y z : ℝ) : IsCat (Equiv.swap y z) := by
  have hm : Measurable (Equiv.swap y z) := by
    have : (⇑(Equiv.swap y z)) = fun x => if x = y then z else if x = z then y else x := by
      funext x; exact Equiv.swap_apply_def y z x
    rw [this]
    exact Measurable.ite (measurableSet_singleton y) measurable_const
      (Measurable.ite (measurableSet_singleton z) measurable_const measurable_id)
  have key : ∀ A : Set ℝ, IsMeagre A → IsMeagre (Equiv.swap y z '' A) := by
    intro A hA
    refine ((hA.union (meagre_singleton y)).union (meagre_singleton z)).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Equiv.swap_apply_def]
    split_ifs
    · right; rfl
    · left; right; rfl
    · left; left; exact hx
  refine ⟨hm, by simpa using hm, fun A => ⟨fun h => ?_, key A⟩⟩
  have := key _ h
  rw [Set.image_image] at this
  simpa using this

lemma isCat_homeo (h : ℝ ≃ₜ ℝ) : IsCat h.toEquiv := by
  refine ⟨h.continuous.measurable, h.symm.continuous.measurable, fun A => ?_⟩
  have key : ∀ (k : ℝ ≃ₜ ℝ) (B : Set ℝ), IsMeagre B → IsMeagre (k ⁻¹' B) := fun k B hB =>
    hB.preimage_of_isOpenMap k.continuous k.isOpenMap
  constructor
  · intro hA
    have := key h _ hA
    rwa [show (⇑h.toEquiv '' A) = h '' A from rfl, h.injective.preimage_image] at this
  · intro hA
    have := key h.symm _ hA
    rwa [← h.image_eq_preimage_symm] at this

/-- An increasing continuous map onto the line, as an element of the group. -/
lemma exists_isCat (f : ℝ → ℝ) (hm : StrictMono f) (hc : Continuous f)
    (hs : Function.Surjective f) : ∃ g : Equiv.Perm ℝ, IsCat g ∧ ∀ x, g x = f x :=
  ⟨(StrictMono.orderIsoOfSurjective f hm hs).toHomeomorph.toEquiv,
    isCat_homeo _, fun _ => rfl⟩

lemma surj_of_dist (f : ℝ → ℝ) (hc : Continuous f) (hb : Tendsto f atBot atBot)
    (ht : Tendsto f atTop atTop) : Function.Surjective f := hc.surjective ht hb

/-- A family of homeomorphisms supported on an open set `J`, pairwise different at every point of
`J`. -/
lemma exists_flow (J : Set ℝ) (hJ : IsOpen J) (hJne : Jᶜ.Nonempty) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ g : Equiv.Perm ℝ, IsCat g ∧ ∀ x, g x = x + t * Metric.infDist x Jᶜ := by
  have hlip : ∀ x y : ℝ, |Metric.infDist x Jᶜ - Metric.infDist y Jᶜ| ≤ |x - y| := by
    intro x y
    have := (Metric.lipschitz_infDist_pt (Jᶜ)).dist_le_mul x y
    simpa [Real.dist_eq] using this
  have hm : StrictMono fun x : ℝ => x + t * Metric.infDist x Jᶜ := by
    intro x y hxy
    have h1 := abs_le.1 (hlip x y)
    have h2 : |x - y| = y - x := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    rw [h2] at h1
    show x + t * _ < y + t * _
    nlinarith [ht.1, ht.2, h1.1, h1.2]
  have hc : Continuous fun x : ℝ => x + t * Metric.infDist x Jᶜ :=
    continuous_id.add (continuous_const.mul (Metric.continuous_infDist_pt _))
  obtain ⟨p, hp⟩ := hJne
  refine exists_isCat _ hm hc (surj_of_dist _ hc ?_ ?_)
  · have hle : ∀ x : ℝ, x ≤ p → x + t * Metric.infDist x Jᶜ ≤ (1 - t) * x + t * p := by
      intro x hx
      have h1 : Metric.infDist x Jᶜ ≤ dist x p := Metric.infDist_le_dist_of_mem hp
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)] at h1
      nlinarith [ht.1]
    have hl : Tendsto (fun x : ℝ => (1 - t) * x + t * p) atBot atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot (by linarith [ht.2]))
    exact tendsto_atBot_mono' _ ((eventually_le_atBot p).mono hle) hl
  · refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    have := Metric.infDist_nonneg (x := x) (s := Jᶜ)
    have := mul_nonneg ht.1.le this
    show x ≤ _
    linarith

/-- The key step: a nontrivial element of the group has uncountably many conjugates modulo meagre
sets. -/
lemma trivial_of_normal (C : Subgroup (Equiv.Perm ℝ)) (hC : C ≤ GG)
    (hQ : ∃ Q : Set (Equiv.Perm ℝ), Q.Countable ∧ ∀ c ∈ C, ∃ q ∈ Q, Gen fun x => c x = q x)
    (hn : ∀ g ∈ GG, ∀ c ∈ C, g * c * g⁻¹ ∈ C) (c : Equiv.Perm ℝ) (hc : c ∈ C) :
    Gen fun x => c x = x := by
  by_contra hcon
  -- localize
  have hloc : ∃ (I J : Set ℝ), IsOpen J ∧ Disjoint I J ∧ Jᶜ.Nonempty ∧
      ¬ IsMeagre {x | x ∈ I ∧ c x ∈ J} := by
    by_contra hno
    push Not at hno
    apply hcon
    have h1 : IsMeagre (⋃ q : ℚ, {x : ℝ | x ∈ Set.Iio (q:ℝ) ∧ c x ∈ Set.Ioi (q:ℝ)}) :=
      isMeagre_iUnion fun q => hno _ _ isOpen_Ioi
        (Set.disjoint_left.2 fun x (hx : x < q) (hx' : (q:ℝ) < x) => lt_asymm hx hx') ⟨q, by simp⟩
    have h2 : IsMeagre (⋃ q : ℚ, {x : ℝ | x ∈ Set.Ioi (q:ℝ) ∧ c x ∈ Set.Iio (q:ℝ)}) :=
      isMeagre_iUnion fun q => hno _ _ isOpen_Iio
        (Set.disjoint_left.2 fun x (hx : (q:ℝ) < x) (hx' : x < q) => lt_asymm hx hx') ⟨q, by simp⟩
    refine (h1.union h2).mono ?_
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact Or.inr (Set.mem_iUnion.2 ⟨q, hq2, hq1⟩)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact Or.inl (Set.mem_iUnion.2 ⟨q, hq1, hq2⟩)
  obtain ⟨I, J, hJ, hIJ, hJne, hA⟩ := hloc
  obtain ⟨Q, hQc, hQ⟩ := hQ
  choose! h hhG hhx using fun (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) => exists_flow J hJ hJne t ht
  have hconj : ∀ t ∈ Set.Ioo (0:ℝ) 1, h t * c * (h t)⁻¹ ∈ C := fun t ht => hn _ (hhG t ht) c hc
  choose! q hqQ hq using fun (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) => hQ _ (hconj t ht)
  have hval : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ x, x ∈ I → c x ∈ J →
      (h t * c * (h t)⁻¹) x = c x + t * Metric.infDist (c x) Jᶜ := by
    intro t ht x hx hcx
    have hx0 : h t x = x := by
      rw [hhx t ht, Metric.infDist_zero_of_mem (show x ∈ Jᶜ from Set.disjoint_left.1 hIJ hx)]
      ring
    have : (h t)⁻¹ x = x := by
      rw [Equiv.Perm.inv_eq_iff_eq]; exact hx0.symm
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, this, hhx t ht]
  have hinj : Set.InjOn q (Set.Ioo (0:ℝ) 1) := by
    intro s hs t ht hst
    by_contra hne
    apply hA
    have h1 := gen_iff.1 (hq s hs)
    have h2 := gen_iff.1 (hq t ht)
    have h3 : Gen fun x => ¬ (x ∈ I ∧ c x ∈ J) := by
      rw [gen_iff]
      filter_upwards [h1, h2] with x hx1 hx2 hx
      rw [hst, ← hx2, hval s hs x hx.1 hx.2, hval t ht x hx.1 hx.2] at hx1
      have hpos : 0 < Metric.infDist (c x) Jᶜ :=
        (hJ.isClosed_compl.notMem_iff_infDist_pos hJne).1 (by simpa using hx.2)
      exact hne (mul_right_cancel₀ hpos.ne' (by linarith))
    simpa [Gen] using h3
  have hcount : (Set.Ioo (0:ℝ) 1).Countable :=
    Set.MapsTo.countable_of_injOn (fun t ht => hqQ t ht) hinj hQc
  exact (Cardinal.Real.Ioo_countable_iff.1 hcount).not_gt one_pos

lemma gen_exists {p : ℝ → Prop} (hp : Gen p) {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, p x := by
  obtain ⟨x, hx, hx'⟩ := (dense_of_mem_residual (gen_iff.1 hp)).inter_open_nonempty U hU hne
  exact ⟨x, hx, hx'⟩

/-- A nonmeagre set with the Baire property contains almost all of some interval. -/
lemma exists_interval {P : Set ℝ} (hP : BaireMeasurableSet P) (hm : ¬ IsMeagre P) :
    ∃ a b : ℝ, a < b ∧ Gen fun x => x ∈ Set.Ioo a b → x ∈ P := by
  obtain ⟨U, hU, hPU⟩ := hP.residualEq_isOpen
  have hne : U.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    apply hm
    have : Gen fun x => ¬ x ∈ P := by
      rw [gen_iff]
      filter_upwards [hPU.mem_iff] with x hx hxP
      have := hx.1 hxP
      rw [he] at this
      exact this
    simpa [Gen] using this
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds hx)
  refine ⟨a, b, hab.1.trans hab.2, ?_⟩
  rw [gen_iff]
  filter_upwards [hPU.mem_iff] with y hy hyI
  exact hy.2 (hsub hyI)

/-- The homeomorphism that is the identity below `m` and stretches the line above `m`. -/
lemma exists_stretch (m K : ℝ) (hK : 0 ≤ K) :
    ∃ g : Equiv.Perm ℝ, IsCat g ∧ ∀ x, g x = x + K * max 0 (x - m) := by
  have hm : StrictMono fun x : ℝ => x + K * max 0 (x - m) := by
    intro x y hxy
    have : max 0 (x - m) ≤ max 0 (y - m) := max_le_max le_rfl (by linarith)
    have := mul_le_mul_of_nonneg_left this hK
    show x + _ < y + _
    linarith
  have hc : Continuous fun x : ℝ => x + K * max 0 (x - m) := by fun_prop
  refine exists_isCat _ hm hc (surj_of_dist _ hc ?_ ?_)
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot m] with x hx
    rw [max_eq_left (by linarith)]; simp
  · refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    have := mul_nonneg hK (le_max_left 0 (x - m))
    show x ≤ _
    linarith

/-- Two different pieces cannot both contain almost all of an interval. -/
lemma no_two {ι : Type} (P : ι → Set ℝ) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hperm : ∀ g ∈ GG, ∀ i, ∃ j, Gen fun x => x ∈ g '' P i ↔ x ∈ P j) (i j : ι) (hij : i ≠ j)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d) (hac : a ≤ c)
    (hi : Gen fun x => x ∈ Set.Ioo a b → x ∈ P i)
    (hj : Gen fun x => x ∈ Set.Ioo c d → x ∈ P j) : False := by
  have hbc : b ≤ c := by
    by_contra hbc
    push Not at hbc
    obtain ⟨x, hx, h1, h2⟩ := gen_exists (p := fun x => (x ∈ Set.Ioo a b → x ∈ P i) ∧
      (x ∈ Set.Ioo c d → x ∈ P j)) (gen_iff.2 ((gen_iff.1 hi).and (gen_iff.1 hj)))
      (U := Set.Ioo c (min b d)) isOpen_Ioo (Set.nonempty_Ioo.2 (lt_min hbc hcd))
    exact Set.disjoint_left.1 (hd i j hij)
      (h1 ⟨lt_of_le_of_lt hac hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩)
      (h2 ⟨hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩)
  set m := (a + b) / 2 with hm
  set u := (m + b) / 2 with hu
  set v := (c + d) / 2 with hv
  have hum : 0 < u - m := by rw [hu, hm]; linarith
  obtain ⟨g, hg, hgx⟩ := exists_stretch m ((v - u) / (u - m))
    (div_nonneg (by rw [hv, hu, hm]; linarith) hum.le)
  have hgu : g u = v := by
    rw [hgx, max_eq_right hum.le, div_mul_cancel₀ _ hum.ne']; ring
  have hgid : ∀ x, x ≤ m → g x = x := by
    intro x hx
    rw [hgx, max_eq_left (by linarith)]; ring
  obtain ⟨k, hk⟩ := hperm g hg i
  -- the image of `P i` contains almost all of the image of the interval
  have himg : Gen fun x => x ∈ g '' Set.Ioo a b → x ∈ g '' P i := by
    have h1 : IsMeagre (g '' {x | ¬ (x ∈ Set.Ioo a b → x ∈ P i)}) := (hg.2.2 _).2 hi
    refine h1.mono ?_
    rintro x hx
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
    obtain ⟨⟨y, hy, rfl⟩, h2⟩ := hx
    exact ⟨y, Classical.not_imp.2 ⟨hy, fun h => h2 ⟨y, h, rfl⟩⟩, rfl⟩
  have hall := (gen_iff.1 hi).and ((gen_iff.1 hj).and ((gen_iff.1 hk).and (gen_iff.1 himg)))
  -- `k = i`
  have hki : k = i := by
    obtain ⟨x, hx, h1, -, h3, h4⟩ := gen_exists (gen_iff.2 hall) (U := Set.Ioo a m) isOpen_Ioo
      (Set.nonempty_Ioo.2 (by rw [hm]; linarith))
    have hxab : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans (by rw [hm]; linarith)⟩
    by_contra hne
    exact Set.disjoint_left.1 (hd k i hne) (h3.1 (h4 ⟨x, hxab, hgid x hx.2.le⟩)) (h1 hxab)
  have hkj : k = j := by
    have hcont : Continuous g := by
      have : (⇑g) = fun x => x + (v - u) / (u - m) * max 0 (x - m) := funext hgx
      rw [this]; fun_prop
    have hopen : IsOpen (g ⁻¹' Set.Ioo c d ∩ Set.Ioo a b) :=
      (isOpen_Ioo.preimage hcont).inter isOpen_Ioo
    have hall' : Gen fun y => (g y ∈ Set.Ioo c d → g y ∈ P j) ∧
        (g y ∈ g '' P i ↔ g y ∈ P k) ∧ (g y ∈ g '' Set.Ioo a b → g y ∈ g '' P i) := by
      have h1 : IsMeagre {x | ¬ ((x ∈ Set.Ioo c d → x ∈ P j) ∧
        (x ∈ g '' P i ↔ x ∈ P k) ∧ (x ∈ g '' Set.Ioo a b → x ∈ g '' P i))} :=
        gen_iff.2 (hall.mono fun x hx => hx.2)
      have h2 := (hg.2.2 (g ⁻¹' {x | ¬ ((x ∈ Set.Ioo c d → x ∈ P j) ∧
        (x ∈ g '' P i ↔ x ∈ P k) ∧ (x ∈ g '' Set.Ioo a b → x ∈ g '' P i))})).1
        (by rwa [Set.image_preimage_eq _ g.surjective])
      exact h2
    obtain ⟨y, hy, h2, h3, h4⟩ := gen_exists hall' hopen
      ⟨u, by
        refine ⟨?_, ?_, ?_⟩
        · show g u ∈ Set.Ioo c d
          rw [hgu]; constructor <;> rw [hv] <;> linarith
        · rw [hu, hm]; linarith
        · rw [hu, hm]; linarith⟩
    by_contra hne
    exact Set.disjoint_left.1 (hd k j hne) (h3.1 (h4 ⟨y, hy.2, rfl⟩)) (h2 hy.1)
  exact hij (hki.symm.trans hkj)

end OMA.P244971

open OMA.P244971

theorem OMA.solution : type_of% @OMA.S_mo_244971.main := by
  have hone : ∀ C : Subgroup (Equiv.Perm ℝ), C ≤ GG → (C : Set (Equiv.Perm ℝ)).Countable →
      (∀ g ∈ GG, ∀ c ∈ C, g * c * g⁻¹ ∈ C) → C = ⊥ := by
    intro C _ hCc hn
    rw [Subgroup.eq_bot_iff_forall]
    intro c hc
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, c x ≠ x := by
      by_contra h
      push Not at h
      exact hne (Equiv.ext h)
    let F : ℝ → Equiv.Perm ℝ := fun z => Equiv.swap (c x) z * c * (Equiv.swap (c x) z)⁻¹
    have hF : ∀ z, z ≠ x → F z x = z := by
      intro z hz
      show Equiv.swap (c x) z (c ((Equiv.swap (c x) z)⁻¹ x)) = z
      rw [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hx.symm hz.symm, Equiv.swap_apply_left]
    have hinj : Set.InjOn F {x}ᶜ := by
      intro z hz w hw hzw
      rw [← hF z hz, ← hF w hw, hzw]
    have : ({x}ᶜ : Set ℝ).Countable :=
      Set.MapsTo.countable_of_injOn (fun z _ => hn _ (isCat_swap (c x) z) c hc) hinj hCc
    have huniv : (Set.univ : Set ℝ).Countable := by
      rw [← Set.compl_union_self {x}]
      exact this.union (Set.countable_singleton x)
    exact Cardinal.not_countable_real huniv
  refine ⟨GG, fun g => mem_GG, hone, ?_, ?_, ?_⟩
  · intro C U hC hU hCc hcomm hgen
    have hC0 : C = ⊥ := by
      refine hone C hC hCc ?_
      intro g hg c hc
      obtain ⟨c', hc', u, hu, rfl⟩ := hgen g hg
      have : c' * u * c * (c' * u)⁻¹ = c' * c * c'⁻¹ := by
        rw [mul_assoc c' u c, ← hcomm c hc u hu]; group
      rw [this]
      exact C.mul_mem (C.mul_mem hc' hc) (C.inv_mem hc')
    refine ⟨hC0, le_antisymm hU fun g hg => ?_⟩
    obtain ⟨c', hc', u, hu, rfl⟩ := hgen g hg
    rw [hC0, Subgroup.mem_bot] at hc'
    rw [hc', one_mul]; exact hu
  · intro C hC hQ hn
    have h1 := trivial_of_normal C hC hQ hn
    refine ⟨h1, fun U hU hgen g hg => ?_⟩
    obtain ⟨c, hc, u, hu, h⟩ := hgen g hg
    refine ⟨u, hu, ?_⟩
    have h2 : Gen fun x => c (u x) = u x := by
      have h3 := ((hU hu).2.2 (u ⁻¹' {x | ¬ c x = x})).1
        (by rw [Set.image_preimage_eq _ u.surjective]; exact h1 c hc)
      exact h3
    rw [gen_iff] at h h2 ⊢
    filter_upwards [h, h2] with x hx hx2
    rw [hx, hx2]
  · intro ι _ P hP hd hcov hperm
    have hex : ∃ i, ¬ IsMeagre (P i) := by
      by_contra h
      push Not at h
      have h1 : IsMeagre (⋃ i, P i) := isMeagre_iUnion h
      have h2 : Gen fun x => ¬ ∃ i, x ∈ P i := by
        refine h1.mono ?_
        intro x hx
        simpa using hx
      obtain ⟨x, -, hx1, hx2⟩ := gen_exists (p := fun x => (∃ i, x ∈ P i) ∧ ¬ ∃ i, x ∈ P i)
        (gen_iff.2 ((gen_iff.1 hcov).and (gen_iff.1 h2))) isOpen_univ Set.univ_nonempty
      exact hx2 hx1
    obtain ⟨i, hi⟩ := hex
    have hoth : ∀ j, j ≠ i → IsMeagre (P j) := by
      intro j hji
      by_contra hj
      obtain ⟨a, b, hab, h1⟩ := exists_interval (hP i) hi
      obtain ⟨c, d, hcd, h2⟩ := exists_interval (hP j) hj
      rcases le_total a c with h | h
      · exact no_two P hd hperm i j hji.symm a b c d hab hcd h h1 h2
      · exact no_two P hd hperm j i hji c d a b hcd hab h h2 h1
    have hgen : Gen fun x => x ∈ P i := by
      have h1 : IsMeagre (⋃ j : {j // j ≠ i}, P j) := isMeagre_iUnion fun j => hoth j j.2
      refine (IsMeagre.union h1 hcov).mono ?_
      intro x hx
      by_cases h : ∃ j, x ∈ P j
      · obtain ⟨j, hj⟩ := h
        left
        exact Set.mem_iUnion.2 ⟨⟨j, fun h => hx (h ▸ hj)⟩, hj⟩
      · right; exact h
    refine ⟨i, hgen, fun g hg => ?_⟩
    have h1 : Gen fun x => x ∈ g '' P i := by
      have := (hg.2.2 {x | ¬ x ∈ P i}).2 hgen
      refine this.mono ?_
      intro x hx
      exact ⟨g.symm x, fun h => hx ⟨_, h, by simp⟩, by simp⟩
    rw [gen_iff] at hgen h1 ⊢
    filter_upwards [hgen, h1] with x hx hx1
    exact ⟨fun _ => hx, fun _ => hx1⟩
