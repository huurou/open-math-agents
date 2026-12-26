import OMAStatements.S_mo_335483

/-!
# Uniformization of constant colorings of ladder systems at successors of singulars

Source: https://mathoverflow.net/questions/335483
Credit: @Kay0k1
-/

namespace Mo335483

open OMA.S_mo_335483 Cardinal Set

variable {lam : Cardinal.{0}} {S : Set Ordinal.{0}} {c : Ordinal.{0} → Set Ordinal.{0}}

lemma small_mono {A B : Set Ordinal.{0}} (h : A ⊆ B) (hB : Small lam B) : Small lam A :=
  lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset h) hB

lemma lim_lam (hl : ℵ₀ ≤ lam) : Order.IsSuccLimit lam.ord := Cardinal.isSuccLimit_ord hl

lemma inf_cof (hl : ℵ₀ ≤ lam) : ℵ₀ ≤ lam.ord.cof :=
  (Cardinal.isRegular_cof (lim_lam hl)).aleph0_le

lemma reg_lift (hl : ℵ₀ ≤ lam) : (Cardinal.lift.{1, 0} lam.ord.cof).IsRegular :=
  (Cardinal.isRegular_cof (lim_lam hl)).lift

lemma small_union (hl : ℵ₀ ≤ lam) {A B : Set Ordinal.{0}} (hA : Small lam A) (hB : Small lam B) :
    Small lam (A ∪ B) :=
  lt_of_le_of_lt (Cardinal.mk_union_le A B) (Cardinal.add_lt_of_lt (reg_lift hl).aleph0_le hA hB)

lemma lim_S (hl : ℵ₀ ≤ lam) {α : Ordinal.{0}} (h : α ∈ CofSet lam) : Order.IsSuccLimit α := by
  have := inf_cof hl
  rw [← h.2] at this
  exact Ordinal.one_lt_cof_iff.1 (Cardinal.one_lt_aleph0.trans_le this)

lemma bdd (hl : ℵ₀ ≤ lam) {α : Ordinal.{0}} (h : α ∈ CofSet lam) {A : Set Ordinal.{0}}
    (hA : A ⊆ Iio α) (hs : Small lam A) : ∃ β < α, ∀ γ ∈ A, γ < β := by
  have h1 : sSup A < α := by
    refine Ordinal.sSup_lt_of_lt_cof ?_ hA
    rw [← Ordinal.lift_cof, h.2]
    exact hs
  refine ⟨Order.succ (sSup A), (lim_S hl h).succ_lt h1, fun γ hγ => Order.lt_succ_of_le ?_⟩
  exact le_csSup ⟨α, fun x hx => (hA hx).le⟩ hγ

lemma ladder_big (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam) (hc : LadderSystem lam S c) {α : Ordinal.{0}}
    (hα : α ∈ S) : ¬ Small lam (c α) := by
  intro h
  obtain ⟨β, h1, h2⟩ := bdd hl (hS hα) (hc α hα).1 h
  obtain ⟨γ, h3, h4⟩ := (hc α hα).2.1 β h1
  exact absurd (h2 γ h3) (not_lt.2 h4)

open Classical in
lemma part1 (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam) (hW : WeakDiamond lam S)
    (hc : LadderSystem lam S c) : ∃ g : Ordinal.{0} → Bool, ∀ F : Ordinal.{0} → Bool,
      StatIn (Order.succ lam).ord {α ∈ S | ¬ Small lam {β ∈ c α | F β ≠ g α}} := by
  obtain ⟨g, hg⟩ := hW (fun α h => decide (α ∈ S ∧ ¬ Small lam {β ∈ c α | h β ≠ true})) (by
    intro α h h' H
    by_cases hα : α ∈ S
    · have : {β ∈ c α | h β ≠ true} = {β ∈ c α | h' β ≠ true} := by
        ext β
        simp only [mem_ofPred_eq]
        refine and_congr_right fun hβ => ?_
        rw [H β ((hc α hα).1 hβ)]
      simp only [this]
    · simp [hα])
  refine ⟨g, fun F C hC => ?_⟩
  obtain ⟨α, ⟨h1, h2⟩, h3⟩ := hg F C hC
  refine ⟨α, ⟨h1, fun hs => ?_⟩, h3⟩
  by_cases h : Small lam {β ∈ c α | F β ≠ true}
  · have hg' : g α = false := by
      rw [← h2]
      exact decide_eq_false fun hh => hh.2 h
    rw [hg'] at hs
    refine ladder_big hl hS hc h1 (small_mono ?_ (small_union hl h hs))
    intro β hβ
    cases hF : F β
    · left
      exact ⟨hβ, by simp [hF]⟩
    · right
      exact ⟨hβ, by simp [hF]⟩
  · have hg' : g α = true := by
      rw [← h2]
      simp only [decide_eq_true_eq]
      exact ⟨h1, h⟩
    rw [hg'] at hs
    exact h hs

lemma part2 (hD : Diamond lam S) : WeakDiamond lam S := by
  obtain ⟨h, hh⟩ := hD
  intro P hP
  refine ⟨fun α => P α (h α), fun F C hC => ?_⟩
  obtain ⟨α, ⟨h1, h2⟩, h3⟩ := hh F C hC
  exact ⟨α, ⟨h1, hP α _ _ h2⟩, h3⟩

lemma exists_ladder (hS : S ⊆ CofSet lam) : ∃ c, LadderSystem lam S c := by
  have key : ∀ α ∈ S, ∃ A : Set Ordinal.{0}, A ⊆ Iio α ∧ (∀ β < α, ∃ γ ∈ A, β ≤ γ) ∧
      ∀ β < α, Small lam (A ∩ Iio β) := by
    intro α hα
    obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := α) rfl
    refine ⟨range fun i => (f i).1, ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact (f i).2
    · intro β hβ
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨β, hβ⟩
      exact ⟨_, ⟨i, rfl⟩, hi⟩
    · intro β hβ
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hf.isCofinal_range ⟨β, hβ⟩
      have h1 : (range fun i => (f i).1) ∩ Iio β ⊆
          (fun i : Iio α.cof.ord => (f i).1) '' {i | i.1 < j.1} := by
        rintro _ ⟨⟨i, rfl⟩, hi⟩
        refine ⟨i, ?_, rfl⟩
        have h2 : f i < f j := lt_of_lt_of_le hi hj
        exact hf.strictMono.lt_iff_lt.1 h2
      have h3 : #{i : Iio α.cof.ord | i.1 < j.1} ≤ #(Iio j.1) :=
        Cardinal.mk_le_of_injective (f := fun i => ⟨i.1.1, i.2⟩) fun a b h =>
          Subtype.ext (Subtype.ext (congrArg (fun x : Iio j.1 => x.1) h))
      refine (Cardinal.mk_le_mk_of_subset h1).trans_lt (Cardinal.mk_image_le.trans_lt
        (h3.trans_lt ?_))
      rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt, ← (hS hα).2]
      exact Cardinal.lt_ord.1 j.2
  choose! c hc using key
  exact ⟨c, hc⟩

lemma club_all : ClubIn (Order.succ lam).ord (Iio (Order.succ lam).ord) :=
  ⟨subset_rfl, fun β hβ => ⟨β, hβ, le_rfl⟩, fun _ h _ _ => h⟩

lemma part3 (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam)
    (hU : ∀ c, LadderSystem lam S c → ConstUnif Bool lam S c) : ¬ WeakDiamond lam S := by
  intro hW
  obtain ⟨c, hc⟩ := exists_ladder hS
  obtain ⟨g, hg⟩ := part1 hl hS hW hc
  obtain ⟨F, hF⟩ := hU c hc g
  obtain ⟨α, ⟨h1, h2⟩, -⟩ := hg F _ club_all
  exact h2 (hF α h1)

lemma part4 (hl : ℵ₀ ≤ lam) (hU : ConstUnif Bool lam S c) (Θ : Type) (hΘ : #Θ < lam.ord.cof) :
    ConstUnif (Θ → Bool) lam S c := by
  intro g
  choose F hF using fun ξ : Θ => hU fun α => g α ξ
  refine ⟨fun β ξ => F ξ β, fun α hα => ?_⟩
  have h1 : {β ∈ c α | (fun ξ => F ξ β) ≠ g α} ⊆
      ⋃ ξ : ULift.{1, 0} Θ, {β ∈ c α | F ξ.down β ≠ g α ξ.down} := by
    rintro β ⟨h1, h2⟩
    obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 h2
    exact mem_iUnion.2 ⟨⟨ξ⟩, h1, hξ⟩
  refine small_mono h1 ((Cardinal.card_iUnion_lt_iff_forall_of_isRegular (reg_lift hl) ?_).2
    fun ξ => hF ξ.down α hα)
  rw [Cardinal.mk_uLift]
  exact Cardinal.lift_lt.2 hΘ

/-- Tails of the ladders in an open interval can be made pairwise disjoint. -/
lemma tails (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam) (hN : NonReflecting lam S)
    (hc : LadderSystem lam S c) (δ : Ordinal.{0}) : δ < (Order.succ lam).ord → ∀ γ : Ordinal.{0},
    ∃ d : Ordinal.{0} → Ordinal.{0}, (∀ α ∈ S, γ < α → α < δ → γ ≤ d α ∧ d α < α) ∧
      ∀ α ∈ S, ∀ β ∈ S, γ < α → α < β → β < δ → Disjoint (c α \ Iio (d α)) (c β \ Iio (d β)) := by
  induction δ using Ordinal.limitRecOn with
  | zero => exact fun _ γ => ⟨fun _ => 0, fun α _ _ h => absurd h not_lt_zero,
      fun α _ β _ _ _ h => absurd h not_lt_zero⟩
  | add_one δ ih =>
    intro hδ γ
    obtain ⟨d, h1, h2⟩ := ih ((Order.lt_add_one_iff.2 le_rfl).trans hδ) γ
    by_cases hd : δ ∈ S ∧ γ < δ
    · have key : ∀ α ∈ S, γ < α → α < δ → ∃ e, d α ≤ e ∧ e < α ∧ ∀ x ∈ c δ, x < α → x < e := by
        intro α hα h3 h4
        obtain ⟨e, h5, h6⟩ := bdd hl (hS hα) inter_subset_right ((hc δ hd.1).2.2 α h4)
        exact ⟨max (d α) e, le_max_left _ _, max_lt (h1 α hα h3 h4).2 h5,
          fun x hx hxa => lt_max_of_lt_right (h6 x ⟨hx, hxa⟩)⟩
      choose! e he using key
      refine ⟨fun α => if α = δ then γ else e α, ?_, ?_⟩
      · intro α hα h3 h4
        by_cases h : α = δ
        · subst h
          simpa using h3
        · have h5 : α < δ := lt_of_le_of_ne (Order.lt_add_one_iff.1 h4) h
          simp only [h, if_false]
          exact ⟨(h1 α hα h3 h5).1.trans (he α hα h3 h5).1, (he α hα h3 h5).2.1⟩
      · intro α hα β hβ h3 h4 h5
        have h6 : α < δ := h4.trans_le (Order.lt_add_one_iff.1 h5)
        rw [Set.disjoint_left]
        simp only [h6.ne, if_false]
        by_cases h : β = δ
        · subst h
          rintro x ⟨hx1, hx2⟩ ⟨hx3, -⟩
          exact hx2 ((he α hα h3 h6).2.2 x hx3 ((hc α hα).1 hx1))
        · have h7 : β < δ := lt_of_le_of_ne (Order.lt_add_one_iff.1 h5) h
          simp only [h, if_false]
          rintro x ⟨hx1, hx2⟩ ⟨hx3, hx4⟩
          have k1 : x ∈ c α \ Iio (d α) :=
            ⟨hx1, fun hx => hx2 (lt_of_lt_of_le hx (he α hα h3 h6).1)⟩
          have k2 : x ∈ c β \ Iio (d β) :=
            ⟨hx3, fun hx => hx4 (lt_of_lt_of_le hx (he β hβ (h3.trans h4) h7).1)⟩
          exact Set.disjoint_left.1 (h2 α hα β hβ h3 h4 h7) k1 k2
    · refine ⟨d, ?_, ?_⟩
      · intro α hα h3 h4
        have h5 : α ≠ δ := by
          rintro rfl
          exact hd ⟨hα, h3⟩
        exact h1 α hα h3 (lt_of_le_of_ne (Order.lt_add_one_iff.1 h4) h5)
      · intro α hα β hβ h3 h4 h5
        have h6 : β ≠ δ := by
          rintro rfl
          exact hd ⟨hβ, h3.trans h4⟩
        exact h2 α hα β hβ h3 h4 (lt_of_le_of_ne (Order.lt_add_one_iff.1 h5) h6)
  | limit δ hlim ih =>
    intro hδ γ
    obtain ⟨C, hC, hCS⟩ := hN δ hδ hlim
    -- for `α` in `S` let `p α` be the last point of `C ∪ {γ}` below `α`, `q α` the next point
    have hp : ∀ α ∈ S, γ < α → α < δ → ∃ p q, γ ≤ p ∧ p < α ∧ α < q ∧ q ∈ C ∧
        (∀ x ∈ C, x < α → x ≤ p) ∧ (∀ x ∈ C, α < x → q ≤ x) ∧ (p = γ ∨ p ∈ C) := by
      intro α hα h3 h4
      have hαC : α ∉ C := fun h => Set.disjoint_left.1 hCS h hα
      obtain ⟨q0, hq0, hq0'⟩ := hC.2.1 α h4
      have hne : {x ∈ C | α < x}.Nonempty :=
        ⟨q0, hq0, lt_of_le_of_ne hq0' fun h => hαC (h ▸ hq0)⟩
      have hq := csInf_mem hne
      have hb : ¬ ∀ β < α, ∃ x ∈ C, β < x ∧ x < α := fun h =>
        hαC (hC.2.2 α h4 (ne_bot_of_gt h3) h)
      push Not at hb
      obtain ⟨b, hb1, hb2⟩ := hb
      -- the supremum of `C` below `α`
      let T : Set Ordinal.{0} := insert γ {x ∈ C | x < α}
      have hT : ∀ x ∈ T, x ≤ max γ b := by
        rintro x (rfl | ⟨hx1, hx2⟩)
        · exact le_max_left _ _
        · refine le_max_of_le_right (le_of_not_gt fun h => ?_)
          exact absurd (hb2 x hx1 h) (not_le.2 hx2)
      have hTb : BddAbove T := ⟨_, hT⟩
      have hTn : T.Nonempty := ⟨γ, mem_insert _ _⟩
      have hs : sSup T < α := lt_of_le_of_lt (csSup_le hTn hT) (max_lt h3 hb1)
      have hsm : sSup T ∈ T := by
        by_contra hn
        have h0 : γ < sSup T := lt_of_le_of_ne (le_csSup hTb (mem_insert _ _))
          fun h => hn (h ▸ mem_insert _ _)
        apply hn
        right
        refine ⟨hC.2.2 _ (hs.trans h4) (ne_bot_of_gt h0) fun β hβ => ?_, hs⟩
        obtain ⟨x, hx, hx'⟩ := exists_lt_of_lt_csSup hTn (max_lt hβ h0)
        have hx2 : x < sSup T := lt_of_le_of_ne (le_csSup hTb hx) fun h => hn (h ▸ hx)
        rcases hx with rfl | hx
        · exact absurd hx' (not_lt.2 (le_max_right _ _))
        · exact ⟨x, hx.1, (le_max_left _ _).trans_lt hx', hx2⟩
      refine ⟨sSup T, sInf {x ∈ C | α < x}, le_csSup hTb (mem_insert _ _), hs, hq.2, hq.1,
        fun x hx hxa => le_csSup hTb (Or.inr ⟨hx, hxa⟩), fun x hx hxa => csInf_le' ⟨hx, hxa⟩, ?_⟩
      rcases hsm with h | h
      · exact Or.inl h
      · exact Or.inr h.1
    choose! p q hpq using hp
    have hE : ∀ q' < δ, ∀ p', ∃ d : Ordinal.{0} → Ordinal.{0},
        (∀ α ∈ S, p' < α → α < q' → p' ≤ d α ∧ d α < α) ∧
        ∀ α ∈ S, ∀ β ∈ S, p' < α → α < β → β < q' →
          Disjoint (c α \ Iio (d α)) (c β \ Iio (d β)) :=
      fun q' hq' p' => ih q' hq' (hq'.trans hδ) p'
    choose! E hE1 hE2 using hE
    refine ⟨fun α => E (q α) (p α) α, ?_, ?_⟩
    · intro α hα h3 h4
      obtain ⟨a1, a2, a3, a4, -⟩ := hpq α hα h3 h4
      obtain ⟨b1, b2⟩ := hE1 (q α) (hC.1 a4) (p α) α hα a2 a3
      exact ⟨a1.trans b1, b2⟩
    · intro α hα β hβ h3 h4 h5
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hpq α hα h3 (h4.trans h5)
      obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hpq β hβ (h3.trans h4) h5
      by_cases hqb : q α < β
      · -- different intervals
        have h6 : q α ≤ p β := b5 _ a4 hqb
        rw [Set.disjoint_left]
        rintro x ⟨hx1, -⟩ ⟨-, hx2⟩
        refine hx2 ?_
        have h7 := (hE1 (q β) (hC.1 b4) (p β) β hβ b2 b3).1
        exact ((hc α hα).1 hx1 : x < α).trans (a3.trans_le (h6.trans h7))
      · have hqb' : β < q α := lt_of_le_of_ne (not_lt.1 hqb)
          fun h => Set.disjoint_left.1 hCS (h ▸ a4) hβ
        have e1 : q α = q β := le_antisymm (a6 _ b4 (h4.trans b3)) (b6 _ a4 hqb')
        have e2 : p α = p β := by
          apply le_antisymm
          · rcases a7 with h | h
            · rw [h]
              exact b1
            · exact b5 _ h (a2.trans h4)
          · rcases b7 with h | h
            · rw [h]
              exact a1
            · refine a5 _ h (lt_of_not_ge fun hn => ?_)
              rcases hn.eq_or_lt with hn | hn
              · exact Set.disjoint_left.1 hCS h (hn ▸ hα)
              · exact absurd (a6 _ h hn) (not_le.2 (b2.trans hqb'))
        have := hE2 (q β) (hC.1 b4) (p β) α hα β hβ (e2 ▸ a2) h4 b3
        simp only [e1, e2]
        exact this

open Classical in
lemma part5 (hl : ℵ₀ ≤ lam) (hS : S ⊆ CofSet lam) (hN : NonReflecting lam S)
    (hc : LadderSystem lam S c) (δ : Ordinal.{0}) (hδ : δ < (Order.succ lam).ord) :
    (∃ d : Ordinal.{0} → Ordinal.{0}, (∀ α ∈ S, α < δ → d α < α) ∧
        ∀ α ∈ S, ∀ β ∈ S, α < δ → β < δ → α ≠ β → Disjoint (c α \ Iio (d α)) (c β \ Iio (d β))) ∧
      ∀ (X : Type) (f : Ordinal.{0} → Ordinal.{0} → X), Nonempty X →
        ∃ F, Uniformizes lam {α ∈ S | α < δ} c f F := by
  have hpos : ∀ α ∈ S, 0 < α := fun α hα => (lim_S hl (hS hα)).bot_lt
  obtain ⟨d, h1, h2⟩ := tails hl hS hN hc δ hδ 0
  have h3 : ∀ α ∈ S, ∀ β ∈ S, α < δ → β < δ → α ≠ β →
      Disjoint (c α \ Iio (d α)) (c β \ Iio (d β)) := by
    intro α hα β hβ h3 h4 h5
    rcases lt_or_gt_of_ne h5 with h | h
    · exact h2 α hα β hβ (hpos α hα) h h4
    · exact (h2 β hβ α hα (hpos β hβ) h h3).symm
  refine ⟨⟨d, fun α hα h => (h1 α hα (hpos α hα) h).2, h3⟩, fun X f ⟨x0⟩ => ?_⟩
  refine ⟨fun β => if h : ∃ α ∈ S, α < δ ∧ β ∈ c α \ Iio (d α) then f h.choose β else x0, ?_⟩
  rintro α ⟨hα, hαδ⟩
  refine small_mono ?_ ((hc α hα).2.2 (d α) (h1 α hα (hpos α hα) hαδ).2)
  rintro β ⟨hβ, hF⟩
  refine ⟨hβ, ?_⟩
  by_contra hn
  apply hF
  have hex : ∃ α ∈ S, α < δ ∧ β ∈ c α \ Iio (d α) := ⟨α, hα, hαδ, hβ, hn⟩
  have he : hex.choose = α := by
    obtain ⟨g1, g2, g3⟩ := hex.choose_spec
    by_contra hne
    exact Set.disjoint_left.1 (h3 _ g1 α hα g2 hαδ hne) g3 ⟨hβ, hn⟩
  simp only [hex, dif_pos]
  rw [he]

end Mo335483

open OMA.S_mo_335483 Mo335483 in
theorem OMA.solution : type_of% @OMA.S_mo_335483.main := by
  intro lam hl S hS
  refine ⟨fun hW c hc => part1 hl hS hW hc, part2, fun _ => ⟨exists_ladder hS, fun hU =>
    ⟨part3 hl hS hU, fun hD => part3 hl hS hU (part2 hD)⟩⟩, fun c _ hU Θ hΘ => part4 hl hU Θ hΘ,
    fun hN c hc δ hδ => part5 hl hS hN hc δ hδ⟩
