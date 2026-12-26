import OMAStatements.S_mo_252894

open OMA.S_mo_252894 Ordinal

namespace OMA.P252894

section wo
variable {W : Type} [LinearOrder W] [WellFoundedLT W]

lemma ordOf_lt {a b : W} : ordOf a < ordOf b ↔ a < b := typein_lt_typein (fun u v : W => u < v)

lemma ordOf_le {a b : W} : ordOf a ≤ ordOf b ↔ a ≤ b := by
  rw [← not_lt, ordOf_lt, not_lt]

lemma exists_ordOf {o : Ordinal.{0}} (h : o < type (fun u v : W => u < v)) : ∃ b : W, ordOf b = o :=
  typein_surj _ h

lemma ordOf_lt_type (a : W) : ordOf a < type (fun u v : W => u < v) := typein_lt_type _ a

end wo

lemma add_lt_opow {a b c : Ordinal.{0}} (ha : a < ω ^ c) (hb : b < ω ^ c) : a + b < ω ^ c :=
  isPrincipal_add_omega0_opow c ha hb

variable {L : System} {x : ℕ → ℕ}

lemma len_eq {W : Type} (l : List (ℕ × W)) :
    ((List.range l.length).map x).length = (l.map Prod.fst).length := by simp

lemma inTree_nil {W : Type} [LinearOrder W] : InTree L x ([] : List (ℕ × W)) :=
  ⟨by simp, fun i j hi _ => absurd hi (by simp)⟩

lemma inTree_one {W : Type} [LinearOrder W] (a : W) : InTree L x [(0, a)] := by
  refine ⟨by simp, fun i j hi hj => ?_⟩
  obtain rfl : i = 0 := by simpa using hi
  obtain rfl : j = 0 := by simpa using hj
  simpa using L.irrefl _ _ (len_eq (x := x) [(0, a)]) 0 (by simp)

/-! ### Upper bound -/

lemma exists_desc {W : Type} [LinearOrder W] (h : WellFounded (Child L x W))
    (l : List (ℕ × W)) : ∀ b < (h.apply l).rank,
      ∃ m, InTree L x (l ++ m) ∧ (h.apply (l ++ m)).rank = b := by
  induction l using h.induction with
  | _ l ih =>
    intro b hb
    obtain ⟨l', hl', hle⟩ : ∃ l', Child L x W l' l ∧ b ≤ (h.apply l').rank := by
      by_contra hcon
      push Not at hcon
      refine absurd hb (not_lt.2 ?_)
      rw [Acc.rank_eq]
      exact Ordinal.iSup_le fun c => Order.succ_le_of_lt (hcon c.1 c.2)
    have hl2 := hl'
    obtain ⟨-, h2, p, rfl⟩ := hl'
    rcases hle.lt_or_eq with h3 | h3
    · obtain ⟨m, hm, hm'⟩ := ih _ hl2 b h3
      refine ⟨[p] ++ m, ?_, ?_⟩
      · rwa [← List.append_assoc]
      · rw [← hm']; congr 1; simp
    · exact ⟨[p], h2, h3.symm⟩

lemma entries_le {W : Type} [LinearOrder W] (a : W) (m : List (ℕ × W))
    (h : InTree L x ([(0, a)] ++ m)) : ∀ p ∈ m, p.2 ≤ a := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have h1 := h.2 (i + 1) 0 (by simp; omega) (by simp)
  have h2 := L.top _ _ (len_eq (x := x) ([(0, a)] ++ m)) (i + 1) (by simp; omega) (by omega)
  have := h1.2 h2
  simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_cons_zero] at this
  exact this.le

lemma upper {W : Type} [LinearOrder W] [WellFoundedLT W] (a : W)
    (h : WellFounded (Child L x W)) :
    (h.apply [(0, a)]).rank.card ≤ max Cardinal.aleph0 (ordOf a).card := by
  choose! m hm hm' using exists_desc h [(0, a)]
  let F : Set.Iio (h.apply [(0, a)]).rank → List (ℕ × Set.Iic a) := fun b =>
    (m b).pmap (fun p hp => (p.1, ⟨p.2, hp⟩)) (entries_le a (m b) (hm b b.2))
  have hF : Function.Injective F := by
    intro b c hbc
    have h1 : ∀ b, (F b).map (fun p => (p.1, (p.2 : W))) = m b := by
      intro b
      simp only [F, List.map_pmap]
      simp
    have h2 : m b = m c := by rw [← h1 b, ← h1 c, hbc]
    apply Subtype.ext
    rw [← hm' b b.2, ← hm' c c.2, h2]
  have h1 := Cardinal.mk_le_of_injective (α := Set.Iio (h.apply [(0, a)]).rank)
    (β := ULift.{1} (List (ℕ × Set.Iic a))) (f := fun b => ⟨F b⟩)
    (fun b c hbc => hF (congrArg ULift.down hbc))
  rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_uLift, Cardinal.lift_le] at h1
  refine h1.trans ((Cardinal.mk_list_le_max _).trans (max_le (le_max_left _ _) ?_))
  rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id]
  have h2 : Cardinal.mk (Set.Iic a) ≤ (ordOf a).card + 1 := by
    have h3 : (Set.Iic a) = insert a (Set.Iio a) := by
      ext b; simp [le_iff_eq_or_lt]
    rw [h3]
    refine (Cardinal.mk_insert_le).trans ?_
    gcongr
    exact (card_typein (r := fun u v : W => u < v) a).le
  refine (Cardinal.mul_le_max _ _).trans (max_le (max_le (le_max_left _ _) ?_) (le_max_left _ _))
  refine h2.trans ((Cardinal.add_le_max _ _).trans (max_le (max_le (le_max_right _ _) ?_)
    (le_max_left _ _)))
  exact Cardinal.one_le_aleph0.trans (le_max_left _ _)

/-! ### Lower bound -/

/-- Below every entry of the node there is a gap of length `ω ^ c`. -/
def Spaced {W : Type} [LinearOrder W] [WellFoundedLT W] (l : List (ℕ × W)) (c : Ordinal.{0}) :
    Prop :=
  ∀ (i : ℕ) (hi : i < l.length), ∃ o : Ordinal.{0},
    (∀ (j : ℕ) (hj : j < l.length), l[j].2 < l[i].2 → ordOf l[j].2 < o) ∧ o + ω ^ c ≤ ordOf l[i].2

lemma extend {W : Type} [LinearOrder W] [WellFoundedLT W] (l : List (ℕ × W)) (hl : InTree L x l)
    (hne : l ≠ []) (c d : Ordinal.{0}) (hs : Spaced l c) (hd : d < c) :
    ∃ b : W, InTree L x (l ++ [(0, b)]) ∧ Spaced (l ++ [(0, b)]) d := by
  have hk : 0 < l.length := List.length_pos_iff.2 hne
  -- the order on the longer sequence
  set s' := (List.range (l.length + 1)).map x with hs'
  set t' := l.map Prod.fst ++ [0] with ht'
  have hlen : s'.length = t'.length := by simp [hs', ht']
  have hsl : s'.length = l.length + 1 := by simp [hs']
  have hcoh : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      l[i].2 < l[j].2 ↔ L.lt s' t' i j := by
    intro i j hi hj
    rw [hl.2 i j hi hj]
    refine L.coherent _ _ _ _ (len_eq l) hlen ?_ ?_ i (by simpa using hi) j (by simpa using hj)
    · rw [hs', List.range_succ, List.map_append]; exact List.prefix_append _ _
    · exact List.prefix_append _ _
  have hirr := L.irrefl s' t' hlen
  have htr := L.trans s' t' hlen
  have htot := L.total s' t' hlen
  -- the immediate successor of the new index
  obtain ⟨i, ⟨hi, hki⟩, hmin⟩ : ∃ i, (∃ hi : i < l.length, L.lt s' t' l.length i) ∧
      ∀ (j : ℕ) (hj : j < l.length), L.lt s' t' l.length j → ¬ L.lt s' t' j i := by
    have hwf : WellFounded (InvImage (· < ·) fun i : Fin l.length => l[i].2) :=
      InvImage.wf _ wellFounded_lt
    obtain ⟨i, hi, hmin⟩ := hwf.has_min {i | L.lt s' t' l.length i}
      ⟨⟨0, hk⟩, L.top s' t' hlen _ (by omega) (by omega)⟩
    refine ⟨i, ⟨i.2, hi⟩, fun j hj hj' hji => hmin ⟨j, hj⟩ hj' ?_⟩
    exact (hcoh j i hj i.2).2 hji
  obtain ⟨o, ho, hoi⟩ := hs i hi
  have hpos : ∀ e : Ordinal.{0}, 0 < ω ^ e := fun e => opow_pos e omega0_pos
  have hdc : ω ^ d < ω ^ c := (opow_lt_opow_iff_right one_lt_omega0).2 hd
  have hone : (1 : Ordinal.{0}) < ω ^ c := by
    refine lt_of_le_of_lt ?_ hdc
    exact Order.one_le_iff_pos.2 (hpos d)
  have hbi : o + ω ^ d < ordOf l[i].2 :=
    lt_of_lt_of_le ((add_lt_add_iff_left o).2 hdc) hoi
  obtain ⟨b, hb⟩ := exists_ordOf (hbi.trans (ordOf_lt_type _))
  have hbi' : b < l[i].2 := ordOf_lt.1 (hb ▸ hbi)
  have hlow : ∀ (j : ℕ) (hj : j < l.length), L.lt s' t' j l.length → ordOf l[j].2 < o := by
    intro j hj h
    exact ho j hj ((hcoh j i hj hi).2 (htr _ (by omega) _ (by omega) _ (by omega) h hki))
  have hblow : ∀ (j : ℕ) (hj : j < l.length), L.lt s' t' j l.length → l[j].2 < b := by
    intro j hj h
    rw [← ordOf_lt, hb]
    exact (hlow j hj h).trans_le le_self_add
  have hbup : ∀ (j : ℕ) (hj : j < l.length), L.lt s' t' l.length j → l[i].2 ≤ l[j].2 := by
    intro j hj h
    rw [← not_lt, hcoh j i hj hi]
    exact hmin j hj h
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨p, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    simpa using hl.1
  · intro j m hj hm
    have e1 : (List.range (l ++ [(0, b)]).length).map x = s' := by simp [hs']
    have e2 : (l ++ [(0, b)]).map Prod.fst = t' := by simp [ht']
    rw [e1, e2]
    simp only [List.length_append, List.length_singleton] at hj hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj1 | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm1 | rfl
    · simp only [List.getElem_append_left hj1, List.getElem_append_left hm1]
      exact hcoh _ _ _ _
    · simp only [List.getElem_append_left hj1, List.getElem_concat_length]
      constructor
      · intro h
        rcases htot j (by omega) l.length (by omega) (by omega) with h1 | h1
        · exact h1
        · exact absurd (hbi'.trans_le (hbup j hj1 h1)) (not_lt.2 h.le)
      · exact hblow j hj1
    · simp only [List.getElem_append_left hm1, List.getElem_concat_length]
      constructor
      · intro h
        rcases htot m (by omega) l.length (by omega) (by omega) with h1 | h1
        · exact absurd (hblow m hm1 h1) (not_lt.2 h.le)
        · exact h1
      · intro h
        exact hbi'.trans_le (hbup m hm1 h)
    · simp only [List.getElem_concat_length, lt_irrefl, false_iff]
      exact hirr _ (by omega)
  · intro j hj
    simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj1 | rfl
    · -- an old index
      by_cases hji : j = i
      · subst hji
        refine ⟨o + ω ^ d + 1, ?_, ?_⟩
        · intro m hm
          simp only [List.length_append, List.length_singleton] at hm
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm1 | rfl
          · simp only [List.getElem_append_left hj1, List.getElem_append_left hm1]
            intro h
            exact ((ho m hm1 h).trans_le le_self_add).trans_le le_self_add
          · simp only [List.getElem_append_left hj1, List.getElem_concat_length]
            intro _
            rw [hb]; exact Order.lt_add_one_iff.2 le_rfl
        · simp only [List.getElem_append_left hj1]
          refine le_trans ?_ hoi
          rw [add_assoc, add_assoc]
          exact add_le_add_right (add_lt_opow hdc (add_lt_opow hone hdc)).le _
      · obtain ⟨o', ho', hoj'⟩ := hs j hj1
        refine ⟨o', ?_, ?_⟩
        · intro m hm
          simp only [List.length_append, List.length_singleton] at hm
          rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm1 | rfl
          · simp only [List.getElem_append_left hj1, List.getElem_append_left hm1]
            exact ho' m hm1
          · simp only [List.getElem_append_left hj1, List.getElem_concat_length]
            intro h
            rcases htot j (by omega) l.length (by omega) (by omega) with h1 | h1
            · exact absurd (hblow j hj1 h1) (not_lt.2 h.le)
            · have h2 : l[i].2 < l[j].2 := by
                rcases htot j (by omega) i (by omega) hji with h3 | h3
                · exact absurd h3 (hmin j hj1 h1)
                · exact (hcoh i j hi hj1).2 h3
              exact (ordOf_lt.2 hbi').trans (ho' i hi h2)
        · simp only [List.getElem_append_left hj1]
          exact (add_le_add_right hdc.le _).trans hoj'
    · refine ⟨o, ?_, ?_⟩
      · intro m hm
        simp only [List.length_append, List.length_singleton] at hm
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm1 | rfl
        · simp only [List.getElem_append_left hm1, List.getElem_concat_length]
          intro h
          rcases htot m (by omega) l.length (by omega) (by omega) with h1 | h1
          · exact hlow m hm1 h1
          · exact absurd (hbi'.trans_le (hbup m hm1 h1)) (not_lt.2 h.le)
        · simp
      · simp only [List.getElem_concat_length]
        exact hb.ge

lemma lower {W : Type} [LinearOrder W] [WellFoundedLT W] (h : WellFounded (Child L x W))
    (c : Ordinal.{0}) : ∀ l : List (ℕ × W), InTree L x l → l ≠ [] → Spaced l c →
      c ≤ (h.apply l).rank := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro l hl hne hs
    refine le_of_forall_lt fun d hd => ?_
    obtain ⟨b, hb, hb'⟩ := extend l hl hne c d hs hd
    exact (ih d hd _ hb (by simp) hb').trans_lt (Acc.rank_lt_of_rel (h.apply l) ⟨hl, hb, _, rfl⟩)

lemma lower_one {W : Type} [LinearOrder W] [WellFoundedLT W] (h : WellFounded (Child L x W))
    (a : W) (c : Ordinal.{0}) (hc : ω ^ c ≤ ordOf a) : c ≤ (h.apply [(0, a)]).rank := by
  refine lower h c _ (inTree_one a) (by simp) ?_
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  refine ⟨0, ?_, by simpa using hc⟩
  intro j hj
  obtain rfl : j = 0 := by simpa using hj
  simp

/-! ### Stretching -/

lemma stretch {W W' : Type} [LinearOrder W] [WellFoundedLT W] [LinearOrder W'] [WellFoundedLT W']
    (hW : ω_ 1 ≤ type (fun u v : W' => u < v)) (h : WellFounded (Child L x W')) :
    WellFounded (Child L x W) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨e, he⟩ => ?_⟩
  -- the countable set of all entries
  let E : Set W := ⋃ n, {b | b ∈ (e n).map Prod.snd}
  have hE : E.Countable := Set.countable_iUnion fun n => (List.finite_toSet _).countable
  have hlt : type (fun u v : E => u < v) < type (fun u v : W' => u < v) := by
    refine lt_of_lt_of_le ?_ hW
    rw [← Cardinal.ord_aleph, Cardinal.lt_ord, card_type]
    exact (Cardinal.le_aleph0_iff_set_countable.2 hE).trans_lt Cardinal.aleph0_lt_aleph_one
  obtain ⟨g⟩ := type_lt_iff.1 hlt
  have hW' : Nonempty W' := ⟨g.top⟩
  classical
  let G : W → W' := fun b => if hb : b ∈ E then g ⟨b, hb⟩ else Classical.choice hW'
  have hG : ∀ b ∈ E, ∀ c ∈ E, (G b < G c ↔ b < c) := by
    intro b hb c hc
    simp only [G, dif_pos hb, dif_pos hc]
    exact g.map_rel_iff (a := ⟨b, hb⟩) (b := ⟨c, hc⟩)
  have hmem : ∀ n (i : ℕ) (hi : i < (e n).length), (e n)[i].2 ∈ E := by
    intro n i hi
    exact Set.mem_iUnion.2 ⟨n, List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩⟩
  let Φ : List (ℕ × W) → List (ℕ × W') := List.map fun p => (p.1, G p.2)
  have htree : ∀ n, InTree L x (e n) → InTree L x (Φ (e n)) := by
    intro n hn
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [Φ, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hn.1 q hq
    · intro i j hi hj
      have hi' : i < (e n).length := by simpa [Φ] using hi
      have hj' : j < (e n).length := by simpa [Φ] using hj
      have e1 : (Φ (e n)).map Prod.fst = (e n).map Prod.fst := by simp [Φ, Function.comp_def]
      have e2 : (Φ (e n)).length = (e n).length := by simp [Φ]
      rw [e1, e2, ← hn.2 i j hi' hj', ← hG _ (hmem n i hi') _ (hmem n j hj')]
      simp [Φ]
  have hstep : ∀ n, Child L x W' (Φ (e (n + 1))) (Φ (e n)) := by
    intro n
    obtain ⟨h1, h2, p, hp⟩ := he n
    exact ⟨htree n h1, htree _ h2, _, by simp only [Φ] at hp ⊢; rw [hp, List.map_append]; rfl⟩
  exact (wellFounded_iff_isEmpty_descending_chain.1 h).false ⟨fun n => Φ (e n), hstep⟩

lemma card_lt_omega1 {o : Ordinal.{0}} (h : o.card ≤ Cardinal.aleph0) : o < ω_ 1 := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord]
  exact h.trans_lt Cardinal.aleph0_lt_aleph_one

lemma lt_omega1 {o : Ordinal.{0}} (h : o < ω_ 1) : o.card ≤ Cardinal.aleph0 := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord] at h
  rwa [← Order.lt_succ_iff, ← Cardinal.aleph_zero, Cardinal.succ_aleph, zero_add]

lemma opow_lt_omega1 {c : Ordinal.{0}} (h : c < ω_ 1) : ω ^ c < ω_ 1 := by
  apply card_lt_omega1
  refine (card_opow_le _ _).trans ?_
  simp only [card_omega0]
  exact max_le le_rfl (max_le le_rfl (lt_omega1 h))

end OMA.P252894

open OMA.P252894

theorem OMA.solution : type_of% @OMA.S_mo_252894.main := by
  intro L x
  have h3 : ∀ (W : Type) [LinearOrder W] [WellFoundedLT W] (a : W)
      (h : WellFounded (Child L x W)),
      (h.apply [(0, a)]).rank.card ≤ max Cardinal.aleph0 (ordOf a).card ∧
      ∀ c : Ordinal.{0}, ω ^ c ≤ ordOf a → c ≤ (h.apply [(0, a)]).rank :=
    fun W _ _ a h => ⟨upper a h, lower_one h a⟩
  refine ⟨fun W W' _ _ _ _ hW h => stretch hW h, ?_, h3, ?_⟩
  · intro W _ _ hW h
    apply le_antisymm
    · rw [Acc.rank_eq]
      refine Ordinal.iSup_le fun c => Order.succ_le_of_lt ?_
      obtain ⟨c, h1, h2, p, hp⟩ := c
      obtain rfl : c = [p] := by simpa using hp
      obtain ⟨p1, p2⟩ := p
      obtain rfl : p1 = 0 := h2.1 (p1, p2) (by simp)
      apply card_lt_omega1
      refine (upper p2 h).trans (max_le le_rfl (lt_omega1 ?_))
      rw [← hW]; exact ordOf_lt_type _
    · refine le_of_forall_lt fun c hc => ?_
      obtain ⟨a, ha⟩ := exists_ordOf (W := W) (o := ω ^ c) (by rw [hW]; exact opow_lt_omega1 hc)
      exact (lower_one h a c ha.ge).trans_lt
        (Acc.rank_lt_of_rel (h.apply []) ⟨inTree_nil, inTree_one a, _, rfl⟩)
  · intro W _ _ a h ha
    constructor
    · refine (h3 W a h).2 _ ?_
      rw [ha, opow_le_of_isSuccLimit omega0_ne_zero (Cardinal.isSuccLimit_omega 1)]
      exact fun c hc => (opow_lt_omega1 hc).le
    · have h1 := (h3 W a h).1
      rw [ha, card_omega, max_eq_right (Cardinal.aleph0_le_aleph 1)] at h1
      rw [← Cardinal.ord_aleph, Cardinal.lt_ord]
      exact h1.trans_lt (Cardinal.aleph_lt_aleph.2 one_lt_two)
