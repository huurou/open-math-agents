import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3

-- Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2.R3.H1
-- Credit: @bigdegenenergy

/-!
Every bridgeless simple subcubic graph with at most 8 vertices of degree 3 has a 4-flow.

We work with the equivalent 3-edge-coloring predicate `ValidColoring G c` (equal colors at every
degree-2 vertex, pairwise distinct colors at every degree-3 vertex). By strong induction on the
number of edges, we eliminate degree-2 vertices (suppressing non-triangle degree-2 vertices, and
removing triangle components, `K_4 - e` components, or contracting triangles with a degree-2
vertex), then eliminate triangles among degree-3 vertices (contracting simple triangles, deleting
`K_4` components, or replacing `K_4 - e` gadgets by a degree-2 vertex). What remains is a
triangle-free 3-regular simple graph on `0`, `6`, or `8` vertices (`K_{3,3}`, `Q_3`, or the Wagner
graph `V_8`), each of which is explicitly 3-edge-colored.
-/

open Finset SimpleGraph

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H1

section CutTools

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Number of darts leaving `S`. -/
def cut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (Finset.univ.filter (fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S)).card

lemma cut_ne_one (G : SimpleGraph V) [DecidableRel G.Adj] (hb : G.IsBridgeless) (S : Finset V) :
    cut G S ≠ 1 := by
  intro h
  obtain ⟨d, hd⟩ := card_eq_one.mp h
  have hdm : d ∈ Finset.univ.filter (fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S) := by rw [hd]; simp
  obtain ⟨hdS, hdS'⟩ := (mem_filter.mp hdm).2
  have hnb := hb s(d.fst, d.snd) d.adj
  rw [isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  obtain ⟨d', _, h1, h2⟩ := p.exists_boundary_dart (S : Set V) hdS hdS'
  have hadj := d'.adj
  rw [deleteEdges_adj] at hadj
  let d'' : G.Dart := ⟨d'.toProd, hadj.1⟩
  have hmem : d'' ∈ Finset.univ.filter (fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S) :=
    mem_filter.mpr ⟨mem_univ _, h1, h2⟩
  rw [hd, mem_singleton] at hmem
  apply hadj.2
  have e1 : d'.fst = d.fst := congrArg (fun d : SimpleGraph.Dart _ => d.fst) hmem
  have e2 : d'.snd = d.snd := congrArg (fun d : SimpleGraph.Dart _ => d.snd) hmem
  show s(d'.toProd.1, d'.toProd.2) ∈ _
  change s(d'.fst, d'.snd) ∈ _
  rw [e1, e2]; rfl

lemma bridgeless_of_cut (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ S, cut G S ≠ 1) :
    G.IsBridgeless := by
  intro e he hbr
  induction e using Sym2.ind with
  | _ a b =>
  rw [isBridge_iff] at hbr
  rw [mem_edgeSet] at he
  apply h (Finset.univ.filter (fun z => (G.deleteEdges {s(a, b)}).Reachable a z))
  apply card_eq_one.mpr
  refine ⟨⟨(a, b), he⟩, ?_⟩
  ext d
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hde : s(d.fst, d.snd) = s(a, b)
    · rcases Sym2.eq_iff.mp hde with ⟨x, y⟩ | ⟨x, y⟩
      · apply Dart.ext; exact Prod.ext x y
      · exfalso; rw [x] at h1; exact hbr h1
    · exfalso; apply h2
      exact h1.trans (Adj.reachable (by rw [deleteEdges_adj]; exact ⟨d.adj, by simpa using hde⟩))
  · rintro rfl
    exact ⟨Reachable.refl _, hbr⟩

lemma degree_ne_one (G : SimpleGraph V) [DecidableRel G.Adj] (hb : G.IsBridgeless) (v : V) :
    G.degree v ≠ 1 :=
  OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3.degree_ne_one_of_isBridgeless
    G hb v

lemma cut_eq_sum_edges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cut G S = (G.edgeFinset.filter (fun e => ∃ a ∈ S, ∃ b ∉ S, e = s(a, b))).card := by
  unfold cut
  apply card_bij (fun d _ => s(d.fst, d.snd))
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    exact ⟨mem_edgeFinset.mpr d.adj, d.fst, hd.1, d.snd, hd.2, rfl⟩
  · intro d1 hd1 d2 hd2 hEq
    simp only [mem_filter, mem_univ, true_and] at hd1 hd2
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply Dart.ext; exact Prod.ext h1 h2
    · exfalso; exact hd2.2 (h1 ▸ hd1.1)
  · intro e he
    simp only [mem_filter, mem_edgeFinset] at he
    obtain ⟨hadj, a, ha, b, hb, rfl⟩ := he
    exact ⟨⟨(a, b), hadj⟩, mem_filter.mpr ⟨mem_univ _, ha, hb⟩, rfl⟩

/-- A valid 3-coloring of edges: equal at degree-2 vertices, pairwise distinct at degree-3 vertices. -/
def ValidColoring (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 3) : Prop :=
  (∀ v, G.degree v = 2 → ∀ u w, G.Adj v u → G.Adj v w → c s(v, u) = c s(v, w)) ∧
  (∀ v, G.degree v = 3 → ∀ u w, G.Adj v u → G.Adj v w → u ≠ w → c s(v, u) ≠ c s(v, w))

/-- A valid 3-coloring of a bridgeless subcubic graph yields a 4-flow `(S, T)`. -/
lemma four_flow_of_validColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3)
    (c : Sym2 V → Fin 3) (hc : ValidColoring G c) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧ S ∪ T = G.edgeFinset ∧
      (∀ v, Even (S.filter (v ∈ ·)).card) ∧ (∀ v, Even (T.filter (v ∈ ·)).card) := by
  let S : Finset (Sym2 V) := G.edgeFinset.filter (fun e => c e = 0 ∨ c e = 2)
  let T : Finset (Sym2 V) := G.edgeFinset.filter (fun e => c e = 1 ∨ c e = 2)
  have hS : S ⊆ G.edgeFinset := filter_subset _ _
  have hT : T ⊆ G.edgeFinset := filter_subset _ _
  have hU : S ∪ T = G.edgeFinset := by
    ext e
    simp only [S, T, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      generalize hce : c e = x
      fin_cases x
      · exact Or.inl ⟨h, Or.inl rfl⟩
      · exact Or.inr ⟨h, Or.inl rfl⟩
      · exact Or.inl ⟨h, Or.inr rfl⟩
  have hev_pred : ∀ (P : Fin 3 → Prop) [DecidablePred P],
      (Finset.univ.filter P).card = 2 →
      ∀ v, Even ((G.edgeFinset.filter (fun e => P (c e))).filter (v ∈ ·)).card := by
    intro P _ hPcard v
    have hdeg_le := hsub v
    have hdeg_ne1 := degree_ne_one G hb v
    have hbij : ((G.edgeFinset.filter (fun e => P (c e))).filter (v ∈ ·)).card =
        ((G.neighborFinset v).filter (fun u => P (c s(v, u)))).card := by
      apply card_bij (fun e he => Classical.choose (Sym2.mem_iff_exists.mp (mem_filter.mp he).2))
      · intro e he
        have he1 := mem_filter.mp he
        have he2 := mem_filter.mp he1.1
        set u := Classical.choose (Sym2.mem_iff_exists.mp he1.2)
        have hu : e = s(v, u) := Classical.choose_spec (Sym2.mem_iff_exists.mp he1.2)
        rw [mem_filter, mem_neighborFinset]
        exact ⟨by rw [← mem_edgeSet, ← mem_edgeFinset, ← hu]; exact he2.1, hu ▸ he2.2⟩
      · intro e1 he1 e2 he2 hEq
        have h1 := Classical.choose_spec (Sym2.mem_iff_exists.mp (mem_filter.mp he1).2)
        have h2 := Classical.choose_spec (Sym2.mem_iff_exists.mp (mem_filter.mp he2).2)
        rw [h1, h2, hEq]
      · intro u hu
        rw [mem_filter, mem_neighborFinset] at hu
        refine ⟨s(v, u), ?_, ?_⟩
        · simp only [mem_filter, mem_edgeFinset, Sym2.mem_iff, true_or, and_true]
          exact ⟨hu.1, hu.2⟩
        · have hspec := Classical.choose_spec
            (Sym2.mem_iff_exists.mp (show v ∈ s(v, u) by simp))
          rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨_, h2⟩
          · exact h.symm
          · exact absurd h2.symm hu.1.ne
    rw [hbij]
    by_cases h0 : G.degree v = 0
    · have hne : G.neighborFinset v = ∅ := by
        rw [← card_eq_zero, card_neighborFinset_eq_degree, h0]
      simp [hne]
    · by_cases h2 : G.degree v = 2
      · have h2' : G.degree v = 2 := h2
        rw [← card_neighborFinset_eq_degree] at h2
        obtain ⟨u, w, huw, hpair⟩ := card_eq_two.mp h2
        have huv : G.Adj v u := (mem_neighborFinset G v u).mp (by rw [hpair]; simp)
        have hwv : G.Adj v w := (mem_neighborFinset G v w).mp (by rw [hpair]; simp)
        have hceq : c s(v, u) = c s(v, w) := hc.1 v h2' u w huv hwv
        rw [hpair]
        by_cases hPu : P (c s(v, u))
        · have hPw : P (c s(v, w)) := hceq ▸ hPu
          have hf : ({u, w} : Finset V).filter (fun x => P (c s(v, x))) = {u, w} := by
            ext x; simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · exact fun h => h.1
            · rintro (rfl | rfl) <;> simp [hPu, hPw]
          rw [hf, card_pair huw]
          exact ⟨1, rfl⟩
        · have hPw : ¬ P (c s(v, w)) := hceq ▸ hPu
          have hf : ({u, w} : Finset V).filter (fun x => P (c s(v, x))) = ∅ := by
            ext x; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hx⟩
            · exact hPu hx
            · exact hPw hx
          rw [hf]; simp
      · have h3 : G.degree v = 3 := by omega
        have hinj : Set.InjOn (fun u => c s(v, u)) (G.neighborFinset v : Set V) := by
          intro u hu w hw hEq
          by_contra hne
          exact hc.2 v h3 u w ((mem_neighborFinset G v u).mp hu)
            ((mem_neighborFinset G v w).mp hw) hne hEq
        have himg_card : ((G.neighborFinset v).image (fun u => c s(v, u))).card = 3 := by
          rw [card_image_of_injOn hinj, card_neighborFinset_eq_degree, h3]
        have himg_univ : (G.neighborFinset v).image (fun u => c s(v, u)) = Finset.univ :=
          eq_univ_of_card _ (by simpa using himg_card)
        have hcard_eq : ((G.neighborFinset v).filter (fun u => P (c s(v, u)))).card =
            (Finset.univ.filter P).card := by
          rw [← himg_univ, filter_image]
          symm
          apply card_image_of_injOn
          intro u hu w hw
          exact hinj (mem_filter.mp hu).1 (mem_filter.mp hw).1
        rw [hcard_eq, hPcard]
        exact ⟨1, rfl⟩
  refine ⟨S, T, hS, hT, hU, ?_, ?_⟩
  · exact hev_pred (fun x => x = 0 ∨ x = 2) (by decide +kernel)
  · exact hev_pred (fun x => x = 1 ∨ x = 2) (by decide +kernel)

/-- Helper: count of degree-3 vertices. -/
def deg3Card (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun v => G.degree v = 3)).card

/-- Helper: extract 2 neighbors of a degree-2 vertex. -/
lemma exists_two_nbrs (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = 2) :
    ∃ u w, u ≠ w ∧ G.neighborFinset v = {u, w} := by
  rw [← card_neighborFinset_eq_degree] at hv
  exact card_eq_two.mp hv

/-- Helper: extract 3 neighbors of a degree-3 vertex. -/
lemma exists_three_nbrs (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborFinset v = {a, b, c} := by
  rw [← card_neighborFinset_eq_degree] at hv
  exact card_eq_three.mp hv

/-- Helper: for a vertex of degree 3 with two known distinct neighbors, extract the third. -/
lemma exists_third_nbr (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V}
    (hv : G.degree v = 3) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact (mem_neighborFinset G v _).mpr (by assumption)
  have hcard : ((G.neighborFinset v) \ {a, b}).card = 1 := by
    rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hv, card_pair hab]
  obtain ⟨c, hc⟩ := card_eq_one.mp hcard
  have hc_mem : c ∈ (G.neighborFinset v) \ {a, b} := by rw [hc]; simp
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hc_mem
  refine ⟨c, hc_mem.2.1, hc_mem.2.2, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxab : x ∈ ({a, b} : Finset V)
    · simp only [mem_insert, mem_singleton] at hxab ⊢; tauto
    · have : x ∈ (G.neighborFinset v) \ {a, b} := mem_sdiff.mpr ⟨hx, hxab⟩
      rw [hc, mem_singleton] at this
      simp [this]
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_neighborFinset G v _).mpr ha
    · exact (mem_neighborFinset G v _).mpr hb
    · exact hc_mem.1

private lemma fin3_ne (k : Fin 3) : k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 := by
  fin_cases k <;> decide +kernel

private lemma equal2_colors (c : Sym2 V → Fin 3) {x a b : V} {k : Fin 3}
    (ha : c s(x, a) = k) (hb : c s(x, b) = k)
    {y z : V} (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    c s(x, y) = c s(x, z) := by
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [ha, hb]

private lemma distinct3_colors (c : Sym2 V → Fin 3) {x a b d : V}
    {k1 k2 k3 : Fin 3} (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h23 : k2 ≠ k3)
    (ha : c s(x, a) = k1) (hb : c s(x, b) = k2) (hd : c s(x, d) = k3)
    {y z : V} (hy : y = a ∨ y = b ∨ y = d) (hz : z = a ∨ z = b ∨ z = d) (hyz : y ≠ z) :
    c s(x, y) ≠ c s(x, z) := by
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  · exact absurd rfl hyz
  · rw [ha, hb]; exact h12
  · rw [ha, hd]; exact h13
  · rw [hb, ha]; exact h12.symm
  · exact absurd rfl hyz
  · rw [hb, hd]; exact h23
  · rw [hd, ha]; exact h13.symm
  · rw [hd, hb]; exact h23.symm
  · exact absurd rfl hyz

end CutTools

section BaseCases

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every 3-regular graph on 4 vertices is `K_4` and has a valid 3-coloring. -/
lemma color_cubic_4 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 4) (hreg : ∀ v, G.degree v = 3) :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let col4Fun : Fin 4 → Fin 4 → Fin 3 := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1
    else 2
  let col4 : Sym2 (Fin 4) → Fin 3 := Sym2.lift ⟨col4Fun, by decide +kernel⟩
  refine ⟨fun s => col4 (s.map e), ?_, ?_⟩
  · intro v hv; have := hreg v; omega
  · intro v _ u w huv hvw huw
    have hvu : e v ≠ e u := fun h => huv.ne (e.injective h)
    have hvw' : e v ≠ e w := fun h => hvw.ne (e.injective h)
    have huw' : e u ≠ e w := fun h => huw (e.injective h)
    simp only [Sym2.map_pair_eq]
    have hfin : ∀ a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d → col4 s(a, b) ≠ col4 s(a, d) := by
      decide +kernel
    exact hfin (e v) (e u) (e w) hvu hvw' huw'

/-- Every triangle-free 3-regular graph on 6 vertices is `K_{3,3}` and has a valid 3-coloring. -/
lemma color_tf_cubic_6 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 6) (hreg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hne
  obtain ⟨b0, b1, b2, h01, h02, h12, hN0⟩ := exists_three_nbrs G (hreg v0)
  let B : Finset V := {b0, b1, b2}
  have hBcard : B.card = 3 := by
    rw [card_insert_of_notMem, card_pair h12]
    simp [h01, h02]
  let A : Finset V := Finset.univ \ B
  have hAcard : A.card = 3 := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, hcard, hBcard]
  have hB_indep : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hvx : G.Adj v0 x := (mem_neighborFinset G v0 x).mp (hN0 ▸ hx)
    have hvy : G.Adj v0 y := (mem_neighborFinset G v0 y).mp (hN0 ▸ hy)
    exact htf v0 x y hvx hxy hvy
  have hB_nbrs : ∀ x ∈ B, G.neighborFinset x = A := by
    intro x hx
    apply eq_of_subset_of_card_le
    · intro y hy
      rw [mem_sdiff]
      exact ⟨mem_univ _, fun hyB => hB_indep x hx y hyB ((mem_neighborFinset G x y).mp hy)⟩
    · rw [hAcard, card_neighborFinset_eq_degree, hreg x]
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hBsub : B ⊆ G.neighborFinset x := by
      intro z hz
      rw [mem_neighborFinset, adj_comm]
      have : x ∈ G.neighborFinset z := by rw [hB_nbrs z hz]; exact hx
      exact (mem_neighborFinset G z x).mp this
    have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    have hyB : y ∉ B := (mem_sdiff.mp hy).2
    have hcard_ge : 4 ≤ (G.neighborFinset x).card := by
      have : insert y B ⊆ G.neighborFinset x := insert_subset_iff.mpr ⟨hyN, hBsub⟩
      calc 4 = (insert y B).card := by rw [card_insert_of_notMem hyB, hBcard]
        _ ≤ (G.neighborFinset x).card := card_le_card this
    rw [card_neighborFinset_eq_degree, hreg x] at hcard_ge
    omega
  obtain ⟨a0, a1, a2, ha01, ha02, ha12, hAeq⟩ := card_eq_three.mp hAcard
  let idx : V → Fin 3 := fun x =>
    if x = a0 ∨ x = b0 then 0 else if x = a1 ∨ x = b1 then 1 else 2
  have hdisj : Disjoint A B := disjoint_sdiff_self_left
  have hneAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hEq =>
    (Finset.disjoint_left.mp hdisj hx) (hEq ▸ hy)
  have ha0b0 : a0 ≠ b0 := hneAB a0 (by rw [hAeq]; simp) b0 (by simp [B])
  have ha0b1 : a0 ≠ b1 := hneAB a0 (by rw [hAeq]; simp) b1 (by simp [B])
  have ha0b2 : a0 ≠ b2 := hneAB a0 (by rw [hAeq]; simp) b2 (by simp [B])
  have ha1b0 : a1 ≠ b0 := hneAB a1 (by rw [hAeq]; simp) b0 (by simp [B])
  have ha1b1 : a1 ≠ b1 := hneAB a1 (by rw [hAeq]; simp) b1 (by simp [B])
  have ha1b2 : a1 ≠ b2 := hneAB a1 (by rw [hAeq]; simp) b2 (by simp [B])
  have ha2b0 : a2 ≠ b0 := hneAB a2 (by rw [hAeq]; simp) b0 (by simp [B])
  have ha2b1 : a2 ≠ b1 := hneAB a2 (by rw [hAeq]; simp) b1 (by simp [B])
  have hidxA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → idx x ≠ idx y := by
    intro x hx y hy hxy
    rw [hAeq] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | simp [idx, ha01, ha02, ha12, ha01.symm, ha02.symm, ha12.symm, ha0b0, ha0b1, ha1b0, ha1b1, ha2b0, ha2b1]
  have hidxB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → idx x ≠ idx y := by
    intro x hx y hy hxy
    simp only [B, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | simp [idx, h01, h02, h12, h01.symm, h02.symm, h12.symm, ha0b0.symm, ha0b1.symm, ha0b2.symm, ha1b0.symm, ha1b1.symm, ha1b2.symm]
  let col : Sym2 V → Fin 3 := Sym2.lift ⟨fun x y => idx x + idx y, fun x y => add_comm _ _⟩
  refine ⟨col, ?_, ?_⟩
  · intro v hv; have := hreg v; omega
  · intro v _ u w huv hvw huw
    show idx v + idx u ≠ idx v + idx w
    intro hEq
    have hidx_eq : idx u = idx w := add_left_cancel hEq
    by_cases hvB : v ∈ B
    · have huA : u ∈ A := by rw [← hB_nbrs v hvB, mem_neighborFinset]; exact huv
      have hwA : w ∈ A := by rw [← hB_nbrs v hvB, mem_neighborFinset]; exact hvw
      exact hidxA u huA w hwA huw hidx_eq
    · have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hvB⟩
      have huB : u ∈ B := by
        by_contra h; exact hA_indep v hvA u (mem_sdiff.mpr ⟨mem_univ _, h⟩) huv
      have hwB : w ∈ B := by
        by_contra h; exact hA_indep v hvA w (mem_sdiff.mpr ⟨mem_univ _, h⟩) hvw
      exact hidxB u huB w hwB huw hidx_eq

/-- Every 3-regular bipartite graph on `4 + 4` vertices has a valid 3-coloring (`K_{4,4}` minus
a perfect matching, colored by the `K_4` 3-edge-coloring on the matched pairs). -/
lemma color_bipartite_cubic_8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 3) (A B : Finset V) (hAcard : A.card = 4) (hBcard : B.card = 4)
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  -- Every vertex in A has exactly one non-neighbor in B, defining a bijection m : A -> B
  have hnonA : ∀ x ∈ A, (B \ G.neighborFinset x).card = 1 := by
    intro x hx
    have hsub : G.neighborFinset x ⊆ B := by
      intro y hy
      have hyU : y ∈ A ∪ B := by rw [hunion]; exact mem_univ y
      rcases mem_union.mp hyU with hyA | hyB
      · exact absurd ((mem_neighborFinset G x y).mp hy) (hAind x hx y hyA)
      · exact hyB
    rw [card_sdiff_of_subset hsub, hBcard, card_neighborFinset_eq_degree, hreg x]
  have hnonB : ∀ y ∈ B, (A \ G.neighborFinset y).card = 1 := by
    intro y hy
    have hsub : G.neighborFinset y ⊆ A := by
      intro x hx
      have hxU : x ∈ A ∪ B := by rw [hunion]; exact mem_univ x
      rcases mem_union.mp hxU with hxA | hxB
      · exact hxA
      · exact absurd ((mem_neighborFinset G y x).mp hx) (hBind y hy x hxB)
    rw [card_sdiff_of_subset hsub, hAcard, card_neighborFinset_eq_degree, hreg y]
  have hnonB_ex : ∀ y : V, y ∈ B → ∃ x ∈ A, ¬ G.Adj y x := by
    intro y hy
    obtain ⟨x, hx⟩ := card_eq_one.mp (hnonB y hy)
    have hxm : x ∈ A \ G.neighborFinset y := by rw [hx]; simp
    rw [mem_sdiff, mem_neighborFinset] at hxm
    exact ⟨x, hxm.1, hxm.2⟩
  have hAequiv : Nonempty ({x : V // x ∈ A} ≃ Fin 4) :=
    ⟨Fintype.equivFinOfCardEq (by simp [hAcard])⟩
  obtain ⟨eA⟩ := hAequiv
  let nonNbr : (v : V) → v ∈ B → V := fun v hvB => Classical.choose (hnonB_ex v hvB)
  have hnonNbr_mem : ∀ v (hvB : v ∈ B), nonNbr v hvB ∈ A :=
    fun v hvB => (Classical.choose_spec (hnonB_ex v hvB)).1
  have hnonNbr_nadj : ∀ v (hvB : v ∈ B), ¬ G.Adj v (nonNbr v hvB) :=
    fun v hvB => (Classical.choose_spec (hnonB_ex v hvB)).2
  have hmemB : ∀ v, v ∉ A → v ∈ B := fun v hvA =>
    (mem_union.mp (by rw [hunion]; exact mem_univ v)).resolve_left hvA
  let idx : V → Fin 4 := fun v =>
    if hvA : v ∈ A then eA ⟨v, hvA⟩
    else eA ⟨nonNbr v (hmemB v hvA), hnonNbr_mem v (hmemB v hvA)⟩
  have hidx_ne : ∀ u w, G.Adj u w → idx u ≠ idx w := by
    intro u w huw
    have huU : u ∈ A ∪ B := by rw [hunion]; exact mem_univ u
    have hwU : w ∈ A ∪ B := by rw [hunion]; exact mem_univ w
    rcases mem_union.mp huU with huA | huB <;> rcases mem_union.mp hwU with hwA | hwB
    · exact absurd huw (hAind u huA w hwA)
    · have hwNA : w ∉ A := fun h => Finset.disjoint_left.mp hdisj h hwB
      simp only [idx, huA, hwNA, ↓reduceDIte]
      intro hEq
      have hx : u = nonNbr w (hmemB w hwNA) := congrArg Subtype.val (eA.injective hEq)
      exact hnonNbr_nadj w (hmemB w hwNA) (hx ▸ huw.symm)
    · have huNA : u ∉ A := fun h => Finset.disjoint_left.mp hdisj h huB
      simp only [idx, huNA, hwA, ↓reduceDIte]
      intro hEq
      have hx : nonNbr u (hmemB u huNA) = w := congrArg Subtype.val (eA.injective hEq)
      exact hnonNbr_nadj u (hmemB u huNA) (hx.symm ▸ huw)
    · exact absurd huw (hBind u huB w hwB)
  have hidx_injA : ∀ x ∈ A, ∀ y ∈ A, idx x = idx y → x = y := by
    intro x hx y hy hEq
    simp only [idx, hx, hy, ↓reduceDIte] at hEq
    exact congrArg Subtype.val (eA.injective hEq)
  have hidx_injB : ∀ x ∈ B, ∀ y ∈ B, idx x = idx y → x = y := by
    intro x hx y hy hEq
    have hxNA : x ∉ A := fun h => Finset.disjoint_left.mp hdisj h hx
    have hyNA : y ∉ A := fun h => Finset.disjoint_left.mp hdisj h hy
    simp only [idx, hxNA, hyNA, ↓reduceDIte] at hEq
    have haeq : nonNbr x (hmemB x hxNA) = nonNbr y (hmemB y hyNA) :=
      congrArg Subtype.val (eA.injective hEq)
    set a := nonNbr x (hmemB x hxNA)
    have haA : a ∈ A := hnonNbr_mem x (hmemB x hxNA)
    have hax : ¬ G.Adj x a := hnonNbr_nadj x (hmemB x hxNA)
    have hay : ¬ G.Adj y a := haeq ▸ hnonNbr_nadj y (hmemB y hyNA)
    obtain ⟨b, hb⟩ := card_eq_one.mp (hnonA a haA)
    have hxmem : x ∈ B \ G.neighborFinset a := mem_sdiff.mpr ⟨hx, fun h => hax ((mem_neighborFinset G a x).mp h).symm⟩
    have hymem : y ∈ B \ G.neighborFinset a := mem_sdiff.mpr ⟨hy, fun h => hay ((mem_neighborFinset G a y).mp h).symm⟩
    rw [hb, mem_singleton] at hxmem hymem
    exact hxmem.trans hymem.symm
  let col4Fun : Fin 4 → Fin 4 → Fin 3 := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 0
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then 1
    else 2
  let col4 : Sym2 (Fin 4) → Fin 3 := Sym2.lift ⟨col4Fun, by decide +kernel⟩
  refine ⟨fun s => col4 (s.map idx), ?_, ?_⟩
  · intro v hv; have := hreg v; omega
  · intro v _ u w huv hvw huw
    simp only [Sym2.map_pair_eq]
    have hvu' : idx v ≠ idx u := hidx_ne v u huv
    have hvw' : idx v ≠ idx w := hidx_ne v w hvw
    have huw' : idx u ≠ idx w := by
      intro hEq
      have hvU : v ∈ A ∪ B := by rw [hunion]; exact mem_univ v
      rcases mem_union.mp hvU with hvA | hvB
      · have huB : u ∈ B := by
          have : u ∈ A ∪ B := by rw [hunion]; exact mem_univ u
          exact (mem_union.mp this).resolve_left (fun h => hAind v hvA u h huv)
        have hwB : w ∈ B := by
          have : w ∈ A ∪ B := by rw [hunion]; exact mem_univ w
          exact (mem_union.mp this).resolve_left (fun h => hAind v hvA w h hvw)
        exact huw (hidx_injB u huB w hwB hEq)
      · have huA : u ∈ A := by
          have : u ∈ A ∪ B := by rw [hunion]; exact mem_univ u
          exact (mem_union.mp this).resolve_right (fun h => hBind v hvB u h huv)
        have hwA : w ∈ A := by
          have : w ∈ A ∪ B := by rw [hunion]; exact mem_univ w
          exact (mem_union.mp this).resolve_right (fun h => hBind v hvB w h hvw)
        exact huw (hidx_injA u huA w hwA hEq)
    have hfin : ∀ a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d → col4 s(a, b) ≠ col4 s(a, d) := by
      decide +kernel
    exact hfin (idx v) (idx u) (idx w) hvu' hvw' huw'

/-- Every triangle-free 3-regular graph on 8 vertices has a valid 3-coloring (`Q_3` or `V_8`). -/
lemma color_tf_cubic_8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 8) (hreg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0⟩ := hne
  obtain ⟨a0, a1, a2, ha01, ha02, ha12, hN0⟩ := exists_three_nbrs G (hreg v0)
  let N0 : Finset V := {a0, a1, a2}
  have hN0card : N0.card = 3 := by
    rw [card_insert_of_notMem, card_pair ha12]; simp [ha01, ha02]
  have hv0N0 : v0 ∉ N0 := by
    intro h
    have : G.Adj v0 v0 := (mem_neighborFinset G v0 v0).mp (hN0 ▸ h)
    exact G.irrefl this
  let R : Finset V := Finset.univ \ insert v0 N0
  have hRcard : R.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard,
      card_insert_of_notMem hv0N0, hN0card]
  have hN0_indep : ∀ x ∈ N0, ∀ y ∈ N0, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact htf v0 x y ((mem_neighborFinset G v0 x).mp (hN0 ▸ hx)) hxy
      ((mem_neighborFinset G v0 y).mp (hN0 ▸ hy))
  have hR_not_v0 : ∀ r ∈ R, ¬ G.Adj v0 r := by
    intro r hr h
    have hrN : r ∈ N0 := by show r ∈ {a0, a1, a2}; rw [← hN0, mem_neighborFinset]; exact h
    have := (mem_sdiff.mp hr).2
    exact this (mem_insert_of_mem hrN)
  -- Internal degree of r in R
  let rdeg : V → ℕ := fun r => (G.neighborFinset r ∩ R).card
  let ndeg : V → ℕ := fun r => (G.neighborFinset r ∩ N0).card
  have hsum_deg_r : ∀ r ∈ R, rdeg r + ndeg r = 3 := by
    intro r hr
    have hdisj : Disjoint (G.neighborFinset r ∩ R) (G.neighborFinset r ∩ N0) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (mem_sdiff.mp (mem_inter.mp hx1).2).2 (mem_insert_of_mem (mem_inter.mp hx2).2)
    have hunion : (G.neighborFinset r ∩ R) ∪ (G.neighborFinset r ∩ N0) = G.neighborFinset r := by
      ext x
      simp only [R, mem_union, mem_inter, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx
        have hxv0 : x ≠ v0 := fun hEq => hR_not_v0 r hr (hEq ▸ ((mem_neighborFinset G r x).mp hx).symm)
        by_cases hxN : x ∈ N0
        · exact Or.inr ⟨hx, hxN⟩
        · exact Or.inl ⟨hx, hxv0, hxN⟩
    show (G.neighborFinset r ∩ R).card + (G.neighborFinset r ∩ N0).card = 3
    rw [← card_union_of_disjoint hdisj, hunion, card_neighborFinset_eq_degree, hreg r]
  -- Count edges between N0 and R: each vertex in N0 has 2 neighbors in R, total 6
  have hN0_to_R : ∀ a ∈ N0, (G.neighborFinset a ∩ R).card = 2 := by
    intro a ha
    have hv0a : G.Adj a v0 := ((mem_neighborFinset G v0 a).mp (hN0 ▸ ha)).symm
    have hsub : G.neighborFinset a ∩ R = G.neighborFinset a \ {v0} := by
      ext x
      simp only [R, mem_inter, mem_sdiff, mem_univ, true_and, mem_insert, not_or, mem_singleton]
      constructor
      · rintro ⟨hx, hx1, _⟩; exact ⟨hx, hx1⟩
      · rintro ⟨hx, hx1⟩
        refine ⟨hx, hx1, fun hxN => hN0_indep a ha x hxN ((mem_neighborFinset G a x).mp hx)⟩
    rw [hsub, card_sdiff_of_subset (singleton_subset_iff.mpr ((mem_neighborFinset G a v0).mpr hv0a)),
      card_neighborFinset_eq_degree, hreg a, card_singleton]
  have hsum_ndeg : ∑ r ∈ R, ndeg r = 6 := by
    have hdbl : ∑ r ∈ R, (G.neighborFinset r ∩ N0).card =
        ∑ a ∈ N0, (G.neighborFinset a ∩ R).card := by
      simp only [card_eq_sum_ones, ← sum_filter]
      have h1 : ∀ r ∈ R, ∑ x ∈ G.neighborFinset r ∩ N0, 1 =
          ∑ a ∈ N0, if G.Adj r a then 1 else 0 := by
        intro r _
        rw [← sum_filter]
        congr 1; ext a; simp [mem_inter, mem_neighborFinset, and_comm]
      have h2 : ∀ a ∈ N0, ∑ x ∈ G.neighborFinset a ∩ R, 1 =
          ∑ r ∈ R, if G.Adj r a then 1 else 0 := by
        intro a _
        rw [← sum_filter]
        congr 1; ext r; simp [mem_inter, mem_neighborFinset, and_comm, adj_comm]
      rw [sum_congr rfl h1, sum_comm]
      exact (sum_congr rfl h2).symm
    rw [show ∑ r ∈ R, ndeg r = ∑ r ∈ R, (G.neighborFinset r ∩ N0).card from rfl, hdbl]
    rw [sum_congr rfl hN0_to_R, sum_const, hN0card, smul_eq_mul]
  have hsum_rdeg : ∑ r ∈ R, rdeg r = 6 := by
    have h1 : ∑ r ∈ R, (rdeg r + ndeg r) = 12 := by
      rw [sum_congr rfl hsum_deg_r, sum_const, hRcard, smul_eq_mul]
    rw [sum_add_distrib, hsum_ndeg] at h1
    omega
  -- Case split on whether some vertex in R has rdeg = 3
  by_cases hstar : ∃ r ∈ R, rdeg r = 3
  · obtain ⟨r, hrR, hr3⟩ := hstar
    -- G is bipartite with parts A = insert v0 (R \ {r}) and B = insert r N0
    let A : Finset V := insert v0 (R \ {r})
    let B : Finset V := insert r N0
    have hrN0 : r ∉ N0 := fun h => (mem_sdiff.mp hrR).2 (mem_insert_of_mem h)
    have hBcard : B.card = 4 := by rw [card_insert_of_notMem hrN0, hN0card]
    have hv0R : v0 ∉ R \ {r} := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_insert_self _ _)
    have hAcard : A.card = 4 := by
      rw [card_insert_of_notMem hv0R, card_sdiff_of_subset (singleton_subset_iff.mpr hrR),
        hRcard, card_singleton]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, mem_insert, mem_sdiff, mem_singleton] at hxA hxB
      rcases hxA with rfl | ⟨hxR, hxr⟩
      · rcases hxB with rfl | hxN
        · exact (mem_sdiff.mp hrR).2 (mem_insert_self _ _)
        · exact hv0N0 hxN
      · rcases hxB with rfl | hxN
        · exact hxr rfl
        · exact (mem_sdiff.mp hxR).2 (mem_insert_of_mem hxN)
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, R, mem_union, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton, iff_true]
      by_cases hx0 : x = v0
      · exact Or.inl (Or.inl hx0)
      by_cases hxN : x ∈ N0
      · exact Or.inr (Or.inr hxN)
      by_cases hxr : x = r
      · exact Or.inr (Or.inl hxr)
      exact Or.inl (Or.inr ⟨by simp [hx0, hxN], hxr⟩)
    have hr_nbrs : G.neighborFinset r = R \ {r} := by
      apply eq_of_subset_of_card_le
      · intro x hx
        have hxR : x ∈ R := by
          have : G.neighborFinset r ∩ R = G.neighborFinset r :=
            eq_of_subset_of_card_le inter_subset_left
              (by rw [card_neighborFinset_eq_degree, hreg r]; exact hr3.ge)
          rw [← this] at hx; exact (mem_inter.mp hx).2
        refine mem_sdiff.mpr ⟨hxR, fun h => ?_⟩
        rw [mem_singleton] at h; rw [h] at hx
        exact G.irrefl ((mem_neighborFinset G r r).mp hx)
      · rw [card_sdiff_of_subset (singleton_subset_iff.mpr hrR), hRcard, card_singleton,
          card_neighborFinset_eq_degree, hreg r]
    have hAind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
      intro x hx y hy hxy
      simp only [A, mem_insert, mem_sdiff, mem_singleton] at hx hy
      rcases hx with rfl | ⟨hxR, hxr⟩ <;> rcases hy with rfl | ⟨hyR, hyr⟩
      · exact G.irrefl hxy
      · exact hR_not_v0 y hyR hxy
      · exact hR_not_v0 x hxR hxy.symm
      · have hrx : G.Adj r x := (mem_neighborFinset G r x).mp (by rw [hr_nbrs]; exact mem_sdiff.mpr ⟨hxR, by simp [hxr]⟩)
        have hry : G.Adj r y := (mem_neighborFinset G r y).mp (by rw [hr_nbrs]; exact mem_sdiff.mpr ⟨hyR, by simp [hyr]⟩)
        exact htf r x y hrx hxy hry
    have hBind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
      intro x hx y hy hxy
      simp only [B, mem_insert] at hx hy
      rcases hx with hxr | hxN <;> rcases hy with hyr | hyN
      · subst hxr; subst hyr; exact G.irrefl hxy
      · rw [hxr] at hxy
        have hyR : y ∈ R \ {r} := by rw [← hr_nbrs, mem_neighborFinset]; exact hxy
        exact (mem_sdiff.mp (mem_sdiff.mp hyR).1).2 (mem_insert_of_mem hyN)
      · rw [hyr] at hxy
        have hxR : x ∈ R \ {r} := by rw [← hr_nbrs, mem_neighborFinset]; exact hxy.symm
        exact (mem_sdiff.mp (mem_sdiff.mp hxR).1).2 (mem_insert_of_mem hxN)
      · exact hN0_indep x hxN y hyN hxy
    exact color_bipartite_cubic_8 G hreg A B hAcard hBcard hdisj hunion hAind hBind
  · -- Every r in R has rdeg r <= 2; sum is 6, so no triangle in R forces R to be a path P_4
    push Not at hstar
    have hrle2 : ∀ r ∈ R, rdeg r ≤ 2 := by
      intro r hr
      have h1 := hsum_deg_r r hr
      have h2 := hstar r hr
      omega
    -- Cannot have 3 vertices of rdeg 2 and 1 of rdeg 0 (would form a triangle in R)
    have hno0 : ∀ r ∈ R, rdeg r ≠ 0 := by
      intro r hr h0
      have hall2 : ∀ x ∈ R \ {r}, rdeg x = 2 := by
        have hsum' : ∑ x ∈ R \ {r}, rdeg x = 6 := by
          have := add_sum_erase R rdeg hr
          rw [h0, zero_add] at this
          rw [sdiff_singleton_eq_erase]; omega
        by_contra hnot
        push Not at hnot
        obtain ⟨y, hy, hyne⟩ := hnot
        have hylt : rdeg y < 2 := by have := hrle2 y (mem_sdiff.mp hy).1; omega
        have hle : ∑ x ∈ (R \ {r}).erase y, rdeg x ≤ 4 := by
          calc ∑ x ∈ (R \ {r}).erase y, rdeg x
              ≤ ∑ _x ∈ (R \ {r}).erase y, 2 := sum_le_sum (fun x hx => hrle2 x (mem_sdiff.mp (mem_of_mem_erase hx)).1)
            _ = ((R \ {r}).erase y).card * 2 := by rw [sum_const, smul_eq_mul]
            _ = 4 := by
                rw [card_erase_of_mem hy, card_sdiff_of_subset (singleton_subset_iff.mpr hr),
                  hRcard, card_singleton]
        have := add_sum_erase (R \ {r}) rdeg hy
        omega
      have h3card : (R \ {r}).card = 3 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hr), hRcard, card_singleton]
      obtain ⟨u, v, w, huv, huw, hvw, hReq⟩ := card_eq_three.mp h3card
      have hsubR : ∀ x ∈ R \ {r}, G.neighborFinset x ∩ R ⊆ (R \ {r}) \ {x} := by
        intro x hx y hy
        rw [mem_inter, mem_neighborFinset] at hy
        refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy.2, ?_⟩, ?_⟩
        · intro hyr
          rw [mem_singleton] at hyr
          have : x ∈ G.neighborFinset r ∩ R :=
            mem_inter.mpr ⟨(mem_neighborFinset G r x).mpr (hyr ▸ hy.1).symm, (mem_sdiff.mp hx).1⟩
          have hpos : 0 < rdeg r := card_pos.mpr ⟨x, this⟩
          omega
        · intro hyx; rw [mem_singleton] at hyx; exact G.irrefl (hyx ▸ hy.1)
      have heqN : ∀ x ∈ R \ {r}, G.neighborFinset x ∩ R = (R \ {r}) \ {x} := by
        intro x hx
        apply eq_of_subset_of_card_le (hsubR x hx)
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx), h3card, card_singleton]
        exact (hall2 x hx).ge
      have huin : u ∈ R \ {r} := by rw [hReq]; simp
      have hvin : v ∈ R \ {r} := by rw [hReq]; simp
      have hwin : w ∈ R \ {r} := by rw [hReq]; simp
      have h1 : G.Adj u v := (mem_neighborFinset G u v).mp (mem_inter.mp (by
        rw [heqN u huin]; exact mem_sdiff.mpr ⟨hvin, by simp [huv.symm]⟩)).1
      have h2 : G.Adj v w := (mem_neighborFinset G v w).mp (mem_inter.mp (by
        rw [heqN v hvin]; exact mem_sdiff.mpr ⟨hwin, by simp [hvw.symm]⟩)).1
      have h3 : G.Adj u w := (mem_neighborFinset G u w).mp (mem_inter.mp (by
        rw [heqN u huin]; exact mem_sdiff.mpr ⟨hwin, by simp [huw.symm]⟩)).1
      exact htf u v w h1 h2 h3
    -- So every r in R has rdeg r in {1, 2}, and since sum is 6, two have rdeg 2 and two have rdeg 1
    have h2card : (R.filter (fun r => rdeg r = 2)).card = 2 := by
      have h1 : ∑ r ∈ R, rdeg r = R.card + (R.filter (fun r => rdeg r = 2)).card := by
        have hpt : ∀ r ∈ R, rdeg r = 1 + if rdeg r = 2 then 1 else 0 := by
          intro r hr
          have := hrle2 r hr; have := hno0 r hr
          split_ifs <;> omega
        rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
      omega
    obtain ⟨x1, x2, hx12, hR2eq⟩ := card_eq_two.mp h2card
    have hx1m : x1 ∈ R.filter (fun r => rdeg r = 2) := by rw [hR2eq]; simp
    have hx2m : x2 ∈ R.filter (fun r => rdeg r = 2) := by rw [hR2eq]; simp
    have hx1R : x1 ∈ R := (mem_filter.mp hx1m).1
    have hx2R : x2 ∈ R := (mem_filter.mp hx2m).1
    have hx1d : rdeg x1 = 2 := (mem_filter.mp hx1m).2
    have hx2d : rdeg x2 = 2 := (mem_filter.mp hx2m).2
    have hR1card : (R \ {x1, x2}).card = 2 := by
      rw [card_sdiff_of_subset, hRcard, card_pair hx12]
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    obtain ⟨y0, y3, hy03, hR1eq⟩ := card_eq_two.mp hR1card
    have hy0R : y0 ∈ R := (mem_sdiff.mp (by rw [hR1eq]; simp)).1
    have hy3R : y3 ∈ R := (mem_sdiff.mp (by rw [hR1eq]; simp)).1
    have hy0d : rdeg y0 = 1 := by
      have hne2 : rdeg y0 ≠ 2 := by
        intro h2
        have : y0 ∈ R.filter (fun r => rdeg r = 2) := mem_filter.mpr ⟨hy0R, h2⟩
        rw [hR2eq] at this
        exact (mem_sdiff.mp (show y0 ∈ R \ {x1, x2} by rw [hR1eq]; simp)).2 this
      have := hrle2 y0 hy0R; have := hno0 y0 hy0R; omega
    have hy3d : rdeg y3 = 1 := by
      have hne2 : rdeg y3 ≠ 2 := by
        intro h2
        have : y3 ∈ R.filter (fun r => rdeg r = 2) := mem_filter.mpr ⟨hy3R, h2⟩
        rw [hR2eq] at this
        exact (mem_sdiff.mp (show y3 ∈ R \ {x1, x2} by rw [hR1eq]; simp)).2 this
      have := hrle2 y3 hy3R; have := hno0 y3 hy3R; omega
    have hy0_ne_x1 : y0 ≠ x1 := fun h => (mem_sdiff.mp (show y0 ∈ R \ {x1, x2} by rw [hR1eq]; simp)).2 (by simp [h])
    have hy0_ne_x2 : y0 ≠ x2 := fun h => (mem_sdiff.mp (show y0 ∈ R \ {x1, x2} by rw [hR1eq]; simp)).2 (by simp [h])
    have hy3_ne_x1 : y3 ≠ x1 := fun h => (mem_sdiff.mp (show y3 ∈ R \ {x1, x2} by rw [hR1eq]; simp)).2 (by simp [h])
    have hy3_ne_x2 : y3 ≠ x2 := fun h => (mem_sdiff.mp (show y3 ∈ R \ {x1, x2} by rw [hR1eq]; simp)).2 (by simp [h])
    have hR_elems : R = {x1, x2, y0, y3} := by
      ext z
      constructor
      · intro hz
        by_cases h12 : z ∈ ({x1, x2} : Finset V)
        · simp only [mem_insert, mem_singleton] at h12 ⊢; tauto
        · have : z ∈ R \ {x1, x2} := mem_sdiff.mpr ⟨hz, h12⟩
          rw [hR1eq] at this
          simp only [mem_insert, mem_singleton] at this ⊢; tauto
      · intro hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
    -- x1 and x2 must be adjacent (otherwise both connect to {y0, y3}, forcing rdeg y0 >= 2)
    have hx1x2 : G.Adj x1 x2 := by
      by_contra hna
      have hx1sub : G.neighborFinset x1 ∩ R ⊆ {y0, y3} := by
        intro z hz
        rw [mem_inter, mem_neighborFinset] at hz
        have hzR := hz.2; rw [hR_elems] at hzR
        simp only [mem_insert, mem_singleton] at hzR ⊢
        rcases hzR with rfl | rfl | rfl | rfl
        · exact absurd hz.1 G.irrefl
        · exact absurd hz.1 hna
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hx2sub : G.neighborFinset x2 ∩ R ⊆ {y0, y3} := by
        intro z hz
        rw [mem_inter, mem_neighborFinset] at hz
        have hzR := hz.2; rw [hR_elems] at hzR
        simp only [mem_insert, mem_singleton] at hzR ⊢
        rcases hzR with rfl | rfl | rfl | rfl
        · exact absurd hz.1.symm hna
        · exact absurd hz.1 G.irrefl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hx1eq : G.neighborFinset x1 ∩ R = {y0, y3} :=
        eq_of_subset_of_card_le hx1sub (by rw [card_pair hy03]; exact hx1d.ge)
      have hx2eq : G.neighborFinset x2 ∩ R = {y0, y3} :=
        eq_of_subset_of_card_le hx2sub (by rw [card_pair hy03]; exact hx2d.ge)
      have h1 : x1 ∈ G.neighborFinset y0 ∩ R :=
        mem_inter.mpr ⟨(mem_neighborFinset G y0 x1).mpr ((mem_neighborFinset G x1 y0).mp (mem_inter.mp (by rw [hx1eq]; simp)).1).symm, hx1R⟩
      have h2 : x2 ∈ G.neighborFinset y0 ∩ R :=
        mem_inter.mpr ⟨(mem_neighborFinset G y0 x2).mpr ((mem_neighborFinset G x2 y0).mp (mem_inter.mp (by rw [hx2eq]; simp)).1).symm, hx2R⟩
      have hge2 : 2 ≤ rdeg y0 := by
        calc 2 = ({x1, x2} : Finset V).card := (card_pair hx12).symm
          _ ≤ (G.neighborFinset y0 ∩ R).card := card_le_card (insert_subset_iff.mpr ⟨h1, singleton_subset_iff.mpr h2⟩)
      omega
    -- x1 has 1 neighbor in {y0, y3} and x2 has the other!
    have hex_y : ∃ x0 x3, ({x0, x3} : Finset V) = {y0, y3} ∧ x0 ≠ x3 ∧
        G.Adj x1 x0 ∧ G.Adj x2 x3 := by
      have hx1_other : ((G.neighborFinset x1 ∩ R) \ {x2}).card = 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_neighborFinset G x1 x2).mpr hx1x2, hx2R⟩)),
          show (G.neighborFinset x1 ∩ R).card = 2 from hx1d, card_singleton]
      obtain ⟨x0, hx0⟩ := card_eq_one.mp hx1_other
      have hx0m : x0 ∈ (G.neighborFinset x1 ∩ R) \ {x2} := by rw [hx0]; simp
      have hx0adj : G.Adj x1 x0 := (mem_neighborFinset G x1 x0).mp (mem_inter.mp (mem_sdiff.mp hx0m).1).1
      have hx0R : x0 ∈ R := (mem_inter.mp (mem_sdiff.mp hx0m).1).2
      have hx0_ne2 : x0 ≠ x2 := fun h => (mem_sdiff.mp hx0m).2 (mem_singleton.mpr h)
      have hx0_ne1 : x0 ≠ x1 := hx0adj.ne.symm
      have hx0_in : x0 ∈ ({y0, y3} : Finset V) := by
        rw [hR_elems] at hx0R; simp only [mem_insert, mem_singleton] at hx0R ⊢
        rcases hx0R with rfl | rfl | rfl | rfl
        · exact absurd rfl hx0_ne1
        · exact absurd rfl hx0_ne2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hx2_other : ((G.neighborFinset x2 ∩ R) \ {x1}).card = 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_neighborFinset G x2 x1).mpr hx1x2.symm, hx1R⟩)),
          show (G.neighborFinset x2 ∩ R).card = 2 from hx2d, card_singleton]
      obtain ⟨x3, hx3⟩ := card_eq_one.mp hx2_other
      have hx3m : x3 ∈ (G.neighborFinset x2 ∩ R) \ {x1} := by rw [hx3]; simp
      have hx3adj : G.Adj x2 x3 := (mem_neighborFinset G x2 x3).mp (mem_inter.mp (mem_sdiff.mp hx3m).1).1
      have hx3R : x3 ∈ R := (mem_inter.mp (mem_sdiff.mp hx3m).1).2
      have hx3_ne1 : x3 ≠ x1 := fun h => (mem_sdiff.mp hx3m).2 (mem_singleton.mpr h)
      have hx3_ne2 : x3 ≠ x2 := hx3adj.ne.symm
      have hx3_in : x3 ∈ ({y0, y3} : Finset V) := by
        rw [hR_elems] at hx3R; simp only [mem_insert, mem_singleton] at hx3R ⊢
        rcases hx3R with rfl | rfl | rfl | rfl
        · exact absurd rfl hx3_ne1
        · exact absurd rfl hx3_ne2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hx03 : x0 ≠ x3 := fun hEq => htf x1 x2 x0 hx1x2 (hEq ▸ hx3adj) hx0adj
      have hset : ({x0, x3} : Finset V) = {y0, y3} :=
        eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx0_in, singleton_subset_iff.mpr hx3_in⟩)
          (by rw [card_pair hy03, card_pair hx03])
      exact ⟨x0, x3, hset, hx03, hx0adj, hx3adj⟩
    obtain ⟨x0, x3, hx03set, hx03ne, hx10, hx23⟩ := hex_y
    -- Unique neighbors of x1 and x2 in N0
    have hnd1 : ndeg x1 = 1 := by have := hsum_deg_r x1 hx1R; omega
    have hnd2 : ndeg x2 = 1 := by have := hsum_deg_r x2 hx2R; omega
    obtain ⟨c0, hc0⟩ := card_eq_one.mp hnd1
    obtain ⟨c1, hc1⟩ := card_eq_one.mp hnd2
    have hc0m : c0 ∈ G.neighborFinset x1 ∩ N0 := by rw [hc0]; simp
    have hc1m : c1 ∈ G.neighborFinset x2 ∩ N0 := by rw [hc1]; simp
    have hx1c0 : G.Adj x1 c0 := (mem_neighborFinset G x1 c0).mp (mem_inter.mp hc0m).1
    have hx2c1 : G.Adj x2 c1 := (mem_neighborFinset G x2 c1).mp (mem_inter.mp hc1m).1
    have hc0N : c0 ∈ N0 := (mem_inter.mp hc0m).2
    have hc1N : c1 ∈ N0 := (mem_inter.mp hc1m).2
    have hc01 : c0 ≠ c1 := fun hEq => htf x1 x2 c0 hx1x2 (hEq ▸ hx2c1) hx1c0
    have hc2card : (N0 \ {c0, c1}).card = 1 := by
      rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hc0N, singleton_subset_iff.mpr hc1N⟩),
        hN0card, card_pair hc01]
    obtain ⟨c2, hc2⟩ := card_eq_one.mp hc2card
    have hc2m : c2 ∈ N0 \ {c0, c1} := by rw [hc2]; simp
    have hc2N : c2 ∈ N0 := (mem_sdiff.mp hc2m).1
    have hc20 : c2 ≠ c0 := fun h => (mem_sdiff.mp hc2m).2 (by simp [h])
    have hc21 : c2 ≠ c1 := fun h => (mem_sdiff.mp hc2m).2 (by simp [h])
    have hN0c : N0 = {c0, c1, c2} := by
      apply eq_of_subset_of_card_le _ (by rw [card_insert_of_notMem, card_pair hc21.symm, hN0card]; simp [hc01, hc20.symm])
      intro z hz
      by_cases h : z ∈ ({c0, c1} : Finset V)
      · simp only [mem_insert, mem_singleton] at h ⊢; tauto
      · have : z ∈ N0 \ {c0, c1} := mem_sdiff.mpr ⟨hz, h⟩
        rw [hc2, mem_singleton] at this; simp [this]
    -- x0 cannot touch c0 (triangle with x1), so its 2 neighbors in N0 are {c1, c2}
    have hx0R : x0 ∈ R := by
      have : x0 ∈ ({y0, y3} : Finset V) := by rw [← hx03set]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hx3R : x3 ∈ R := by
      have : x3 ∈ ({y0, y3} : Finset V) := by rw [← hx03set]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hx0d1 : rdeg x0 = 1 := by
      have : x0 ∈ ({y0, y3} : Finset V) := by rw [← hx03set]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hx3d1 : rdeg x3 = 1 := by
      have : x3 ∈ ({y0, y3} : Finset V) := by rw [← hx03set]; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    have hnd0 : ndeg x0 = 2 := by have := hsum_deg_r x0 hx0R; omega
    have hnd3 : ndeg x3 = 2 := by have := hsum_deg_r x3 hx3R; omega
    have hx0_N : G.neighborFinset x0 ∩ N0 = {c1, c2} := by
      apply eq_of_subset_of_card_le
      · intro z hz
        rw [mem_inter, mem_neighborFinset] at hz
        have hzN := hz.2; rw [hN0c] at hzN
        simp only [mem_insert, mem_singleton] at hzN ⊢
        rcases hzN with hzEq | hzEq | hzEq
        · rw [hzEq] at hz; exact absurd hx1c0 (htf x1 x0 c0 hx10 hz.1)
        · exact Or.inl hzEq
        · exact Or.inr hzEq
      · rw [card_pair hc21.symm]; exact hnd0.ge
    have hx3_N : G.neighborFinset x3 ∩ N0 = {c0, c2} := by
      apply eq_of_subset_of_card_le
      · intro z hz
        rw [mem_inter, mem_neighborFinset] at hz
        have hzN := hz.2; rw [hN0c] at hzN
        simp only [mem_insert, mem_singleton] at hzN ⊢
        rcases hzN with hzEq | hzEq | hzEq
        · exact Or.inl hzEq
        · rw [hzEq] at hz; exact absurd hx2c1 (htf x2 x3 c1 hx23 hz.1)
        · exact Or.inr hzEq
      · rw [card_pair hc20.symm]; exact hnd3.ge
    -- Now we know ALL 8 vertices are distinct and ALL 12 edges!
    have hU8 : ({v0, c0, c1, c2, x0, x1, x2, x3} : Finset V) = Finset.univ := by
      ext z; simp only [mem_insert, mem_singleton, mem_univ, iff_true]
      by_cases h0 : z = v0
      · exact Or.inl h0
      by_cases hN : z ∈ N0
      · rw [hN0c] at hN; simp only [mem_insert, mem_singleton] at hN
        rcases hN with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      have hzR : z ∈ R := mem_sdiff.mpr ⟨mem_univ _, by simp [h0, hN]⟩
      rw [hR_elems] at hzR
      simp only [mem_insert, mem_singleton] at hzR
      rcases hzR with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · have hy : z ∈ ({x0, x3} : Finset V) := by rw [hx03set]; simp [h]
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))
      · have hy : z ∈ ({x0, x3} : Finset V) := by rw [hx03set]; simp [h]
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with h' | h'
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))))
    -- Define the 3-coloring on the 12 edges of V_8 explicitly:
    -- Color 0: {v0-c0, x0-c1, x1-x2, x3-c2}
    -- Color 1: {v0-c1, x0-c2, x1-c0, x2-x3}
    -- Color 2: {v0-c2, x0-x1, x2-c1, x3-c0}
    let M0 : Finset (Sym2 V) := {s(v0, c0), s(x0, c1), s(x1, x2), s(x3, c2)}
    let M1 : Finset (Sym2 V) := {s(v0, c1), s(x0, c2), s(x1, c0), s(x2, x3)}
    let col : Sym2 V → Fin 3 := fun e => if e ∈ M0 then 0 else if e ∈ M1 then 1 else 2
    -- Prove pairwise distinctness of the 8 vertices from card = 8
    have h8eq : ({v0, c0, c1, c2, x0, x1, x2, x3} : Finset V).card = 8 := by
      rw [hU8, card_univ, hcard]
    have hne_all : List.Nodup [v0, c0, c1, c2, x0, x1, x2, x3] := by
      have hnodup_of_card : ∀ l : List V, l.toFinset.card = l.length → l.Nodup := by
        intro l; induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t ih =>
          intro h; rw [List.toFinset_cons, List.length_cons] at h
          by_cases ha : a ∈ t.toFinset
          · rw [insert_eq_of_mem ha] at h; have := List.toFinset_card_le t; omega
          · rw [card_insert_of_notMem ha] at h
            exact List.nodup_cons.mpr ⟨fun hm => ha (List.mem_toFinset.mpr hm), ih (by omega)⟩
      have htf_card : ([v0, c0, c1, c2, x0, x1, x2, x3] : List V).toFinset.card = 8 := by
        simpa [List.toFinset_cons, List.toFinset_nil] using h8eq
      exact hnodup_of_card _ htf_card
    -- Determine the exact neighborFinset of every one of the 8 vertices
    have hv0c0 : G.Adj v0 c0 := (mem_neighborFinset G v0 c0).mp (by rw [hN0]; exact hc0N)
    have hv0c1 : G.Adj v0 c1 := (mem_neighborFinset G v0 c1).mp (by rw [hN0]; exact hc1N)
    have hv0c2 : G.Adj v0 c2 := (mem_neighborFinset G v0 c2).mp (by rw [hN0]; exact hc2N)
    have hx0c1 : G.Adj x0 c1 := (mem_neighborFinset G x0 c1).mp (mem_inter.mp (by rw [hx0_N]; simp)).1
    have hx0c2 : G.Adj x0 c2 := (mem_neighborFinset G x0 c2).mp (mem_inter.mp (by rw [hx0_N]; simp)).1
    have hx3c0 : G.Adj x3 c0 := (mem_neighborFinset G x3 c0).mp (mem_inter.mp (by rw [hx3_N]; simp)).1
    have hx3c2 : G.Adj x3 c2 := (mem_neighborFinset G x3 c2).mp (mem_inter.mp (by rw [hx3_N]; simp)).1
    have hnodup_ne : ∀ (a b : V), a ∈ [v0, c0, c1, c2, x0, x1, x2, x3] →
        b ∈ [v0, c0, c1, c2, x0, x1, x2, x3] → True := fun _ _ _ _ => trivial
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hne_all
    obtain ⟨⟨hv0_c0, hv0_c1, hv0_c2, hv0_x0, hv0_x1, hv0_x2, hv0_x3⟩,
            ⟨hc0_c1, hc0_c2, hc0_x0, hc0_x1, hc0_x2, hc0_x3⟩,
            ⟨hc1_c2, hc1_x0, hc1_x1, hc1_x2, hc1_x3⟩,
            ⟨hc2_x0, hc2_x1, hc2_x2, hc2_x3⟩,
            ⟨hx0_x1, hx0_x2, hx0_x3⟩,
            ⟨hx1_x2, hx1_x3⟩,
            hx2_x3, _⟩ := hne_all
    have hnbr_eq : ∀ v p q r : V, p ≠ q → p ≠ r → q ≠ r →
        G.Adj v p → G.Adj v q → G.Adj v r → G.neighborFinset v = {p, q, r} := by
      intro v p q r hpq hpr hqr h1 h2 h3
      symm
      apply eq_of_subset_of_card_le _ (by rw [card_insert_of_notMem, card_pair hqr, card_neighborFinset_eq_degree, hreg v]; simp [hpq, hpr])
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (mem_neighborFinset G v _).mpr h1
      · exact (mem_neighborFinset G v _).mpr h2
      · exact (mem_neighborFinset G v _).mpr h3
    have hN_v0 : G.neighborFinset v0 = {c0, c1, c2} :=
      hnbr_eq v0 c0 c1 c2 hc0_c1 hc0_c2 hc1_c2 hv0c0 hv0c1 hv0c2
    have hN_c0 : G.neighborFinset c0 = {v0, x1, x3} :=
      hnbr_eq c0 v0 x1 x3 hv0_x1 hv0_x3 hx1_x3 hv0c0.symm hx1c0.symm hx3c0.symm
    have hN_c1 : G.neighborFinset c1 = {v0, x0, x2} :=
      hnbr_eq c1 v0 x0 x2 hv0_x0 hv0_x2 hx0_x2 hv0c1.symm hx0c1.symm hx2c1.symm
    have hN_c2 : G.neighborFinset c2 = {v0, x0, x3} :=
      hnbr_eq c2 v0 x0 x3 hv0_x0 hv0_x3 hx0_x3 hv0c2.symm hx0c2.symm hx3c2.symm
    have hN_x0 : G.neighborFinset x0 = {c1, c2, x1} :=
      hnbr_eq x0 c1 c2 x1 hc1_c2 hc1_x1 hc2_x1 hx0c1 hx0c2 hx10.symm
    have hN_x1 : G.neighborFinset x1 = {c0, x0, x2} :=
      hnbr_eq x1 c0 x0 x2 hc0_x0 hc0_x2 hx0_x2 hx1c0 hx10 hx1x2
    have hN_x2 : G.neighborFinset x2 = {c1, x1, x3} :=
      hnbr_eq x2 c1 x1 x3 hc1_x1 hc1_x3 hx1_x3 hx2c1 hx1x2.symm hx23
    have hN_x3 : G.neighborFinset x3 = {c0, c2, x2} :=
      hnbr_eq x3 c0 c2 x2 hc0_c2 hc0_x2 hc2_x2 hx3c0 hx3c2 hx23.symm
    -- Evaluate col on all 12 edges
    have hcol_v0c0 : col s(v0, c0) = 0 := by simp [col, M0]
    have hcol_x0c1 : col s(x0, c1) = 0 := by simp [col, M0]
    have hcol_x1x2 : col s(x1, x2) = 0 := by simp [col, M0]
    have hcol_x3c2 : col s(x3, c2) = 0 := by simp [col, M0]
    have hcol_v0c1 : col s(v0, c1) = 1 := by
      have h0 : s(v0, c1) ∉ M0 := by
        simp only [M0, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hc0_c1 h.2.symm, fun h => hv0_c0 h.1⟩,
                ⟨fun h => hv0_x0 h.1, fun h => hv0_c1 h.1⟩,
                ⟨fun h => hv0_x1 h.1, fun h => hv0_x2 h.1⟩,
                fun h => hv0_x3 h.1, fun h => hv0_c2 h.1⟩
      simp [col, h0, M1]
    have hcol_x0c2 : col s(x0, c2) = 1 := by
      have h0 : s(x0, c2) ∉ M0 := by
        simp only [M0, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x0 h.1.symm, fun h => hc0_x0 h.1.symm⟩,
                ⟨fun h => hc1_c2 h.2.symm, fun h => hc1_x0 h.1.symm⟩,
                ⟨fun h => hx0_x1 h.1, fun h => hx0_x2 h.1⟩,
                fun h => hx0_x3 h.1, fun h => hc2_x0 h.1.symm⟩
      simp [col, h0, M1]
    have hcol_x1c0 : col s(x1, c0) = 1 := by
      have h0 : s(x1, c0) ∉ M0 := by
        simp only [M0, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x1 h.1.symm, fun h => hc0_x1 h.1.symm⟩,
                ⟨fun h => hx0_x1 h.1.symm, fun h => hc1_x1 h.1.symm⟩,
                ⟨fun h => hc0_x2 h.2, fun h => hx1_x2 h.1⟩,
                fun h => hx1_x3 h.1, fun h => hc2_x1 h.1.symm⟩
      simp [col, h0, M1]
    have hcol_x2x3 : col s(x2, x3) = 1 := by
      have h0 : s(x2, x3) ∉ M0 := by
        simp only [M0, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x2 h.1.symm, fun h => hc0_x2 h.1.symm⟩,
                ⟨fun h => hx0_x2 h.1.symm, fun h => hc1_x2 h.1.symm⟩,
                ⟨fun h => hx1_x2 h.1.symm, fun h => hx1_x3 h.2.symm⟩,
                fun h => hx2_x3 h.1, fun h => hc2_x2 h.1.symm⟩
      simp [col, h0, M1]
    have hcol_v0c2 : col s(v0, c2) = 2 := by
      have h0 : s(v0, c2) ∉ M0 := by
        simp only [M0, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hc0_c2 h.2.symm, fun h => hv0_c0 h.1⟩,
                ⟨fun h => hv0_x0 h.1, fun h => hv0_c1 h.1⟩,
                ⟨fun h => hv0_x1 h.1, fun h => hv0_x2 h.1⟩,
                fun h => hv0_x3 h.1, fun h => hv0_c2 h.1⟩
      have h1 : s(v0, c2) ∉ M1 := by
        simp only [M1, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hc1_c2 h.2.symm, fun h => hv0_c1 h.1⟩,
                ⟨fun h => hv0_x0 h.1, fun h => hv0_c2 h.1⟩,
                ⟨fun h => hv0_x1 h.1, fun h => hv0_c0 h.1⟩,
                fun h => hv0_x2 h.1, fun h => hv0_x3 h.1⟩
      simp [col, h0, h1]
    have hcol_x0x1 : col s(x0, x1) = 2 := by
      have h0 : s(x0, x1) ∉ M0 := by
        simp only [M0, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x0 h.1.symm, fun h => hc0_x0 h.1.symm⟩,
                ⟨fun h => hc1_x1 h.2.symm, fun h => hc1_x0 h.1.symm⟩,
                ⟨fun h => hx0_x1 h.1, fun h => hx0_x2 h.1⟩,
                fun h => hx0_x3 h.1, fun h => hc2_x0 h.1.symm⟩
      have h1 : s(x0, x1) ∉ M1 := by
        simp only [M1, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x0 h.1.symm, fun h => hc1_x0 h.1.symm⟩,
                ⟨fun h => hc2_x1 h.2.symm, fun h => hc2_x0 h.1.symm⟩,
                ⟨fun h => hx0_x1 h.1, fun h => hc0_x0 h.1.symm⟩,
                fun h => hx0_x2 h.1, fun h => hx0_x3 h.1⟩
      simp [col, h0, h1]
    have hcol_x2c1 : col s(x2, c1) = 2 := by
      have h0 : s(x2, c1) ∉ M0 := by
        simp only [M0, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x2 h.1.symm, fun h => hc0_x2 h.1.symm⟩,
                ⟨fun h => hx0_x2 h.1.symm, fun h => hc1_x2 h.1.symm⟩,
                ⟨fun h => hx1_x2 h.1.symm, fun h => hc1_x1 h.2⟩,
                fun h => hx2_x3 h.1, fun h => hc2_x2 h.1.symm⟩
      have h1 : s(x2, c1) ∉ M1 := by
        simp only [M1, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x2 h.1.symm, fun h => hc1_x2 h.1.symm⟩,
                ⟨fun h => hx0_x2 h.1.symm, fun h => hc2_x2 h.1.symm⟩,
                ⟨fun h => hx1_x2 h.1.symm, fun h => hc0_x2 h.1.symm⟩,
                fun h => hc1_x3 h.2, fun h => hx2_x3 h.1⟩
      simp [col, h0, h1]
    have hcol_x3c0 : col s(x3, c0) = 2 := by
      have h0 : s(x3, c0) ∉ M0 := by
        simp only [M0, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x3 h.1.symm, fun h => hc0_x3 h.1.symm⟩,
                ⟨fun h => hx0_x3 h.1.symm, fun h => hc1_x3 h.1.symm⟩,
                ⟨fun h => hx1_x3 h.1.symm, fun h => hx2_x3 h.1.symm⟩,
                fun h => hc0_c2 h.2, fun h => hc2_x3 h.1.symm⟩
      have h1 : s(x3, c0) ∉ M1 := by
        simp only [M1, mem_insert, mem_singleton, Sym2.eq_iff, not_or]
        refine ⟨⟨fun h => hv0_x3 h.1.symm, fun h => hc1_x3 h.1.symm⟩,
                ⟨fun h => hx0_x3 h.1.symm, fun h => hc2_x3 h.1.symm⟩,
                ⟨fun h => hx1_x3 h.1.symm, fun h => hc0_x3 h.1.symm⟩,
                fun h => hx2_x3 h.1.symm, fun h => hc0_x2 h.2⟩
      simp [col, h0, h1]
    refine ⟨col, ?_, ?_⟩
    · intro v hv; have := hreg v; omega
    · intro v _ u w huv hvw huw
      have hv_mem : v ∈ ({v0, c0, c1, c2, x0, x1, x2, x3} : Finset V) := by
        rw [hU8]; exact mem_univ v
      have huN : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv
      have hwN : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
      simp only [mem_insert, mem_singleton] at hv_mem
      rcases hv_mem with hv | hv | hv | hv | hv | hv | hv | hv
      · rw [hv, hN_v0] at huN hwN; simp only [mem_insert, mem_singleton] at huN hwN; rw [hv]
        exact distinct3_colors col (k1 := 0) (k2 := 1) (k3 := 2)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hcol_v0c0 hcol_v0c1 hcol_v0c2 huN hwN huw
      · rw [hv, hN_c0] at huN hwN; simp only [mem_insert, mem_singleton] at huN hwN; rw [hv]
        exact distinct3_colors col (k1 := 0) (k2 := 1) (k3 := 2)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_v0c0)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_x1c0)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_x3c0) huN hwN huw
      · rw [hv, hN_c1] at huN hwN; simp only [mem_insert, mem_singleton] at huN hwN; rw [hv]
        exact distinct3_colors col (k1 := 1) (k2 := 0) (k3 := 2)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_v0c1)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_x0c1)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_x2c1) huN hwN huw
      · rw [hv, hN_c2] at huN hwN; simp only [mem_insert, mem_singleton] at huN hwN; rw [hv]
        exact distinct3_colors col (k1 := 2) (k2 := 1) (k3 := 0)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_v0c2)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_x0c2)
          (Eq.trans (congrArg col Sym2.eq_swap) hcol_x3c2) huN hwN huw
      · rw [hv, hN_x0] at huN hwN; simp only [mem_insert, mem_singleton] at huN hwN; rw [hv]
        exact distinct3_colors col (k1 := 0) (k2 := 1) (k3 := 2)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hcol_x0c1 hcol_x0c2 hcol_x0x1 huN hwN huw
      · rw [hv, hN_x1] at huN hwN; simp only [mem_insert, mem_singleton] at huN hwN; rw [hv]
        exact distinct3_colors col (k1 := 1) (k2 := 2) (k3 := 0)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hcol_x1c0 (Eq.trans (congrArg col Sym2.eq_swap) hcol_x0x1) hcol_x1x2 huN hwN huw
      · rw [hv, hN_x2] at huN hwN; simp only [mem_insert, mem_singleton] at huN hwN; rw [hv]
        exact distinct3_colors col (k1 := 2) (k2 := 0) (k3 := 1)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hcol_x2c1 (Eq.trans (congrArg col Sym2.eq_swap) hcol_x1x2) hcol_x2x3 huN hwN huw
      · rw [hv, hN_x3] at huN hwN; simp only [mem_insert, mem_singleton] at huN hwN; rw [hv]
        exact distinct3_colors col (k1 := 2) (k2 := 0) (k3 := 1)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hcol_x3c0 hcol_x3c2 (Eq.trans (congrArg col Sym2.eq_swap) hcol_x2x3) huN hwN huw

end BaseCases


section Induction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Deleting an isolated closed component preserves bridgelessness, subcubicity, and reduces edges. -/
lemma delete_closed_component (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3)
    (C : Finset V) (hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) :
    let E_C : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ x ∈ C, x ∈ e)
    let G' := G.deleteEdges (E_C : Set (Sym2 V))
    G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
    (∀ v ∈ C, G'.degree v = 0) ∧ (∀ v ∉ C, G'.degree v = G.degree v) ∧
    G'.edgeFinset.card + E_C.card = G.edgeFinset.card := by
  classical
  intro E_C G'
  have hsubE : E_C ⊆ G.edgeFinset := filter_subset _ _
  have hE' : G'.edgeFinset = G.edgeFinset \ E_C := by
    convert edgeFinset_deleteEdges (G := G) E_C
  have hEC_mem : ∀ u v, G.Adj u v → (s(u, v) ∈ E_C ↔ u ∈ C) := by
    intro u v huv
    simp only [E_C, mem_filter, mem_edgeFinset, Sym2.mem_iff]
    constructor
    · rintro ⟨_, x, hxC, rfl | rfl⟩
      · exact hxC
      · exact hclosed x hxC u huv.symm
    · intro huC
      exact ⟨huv, u, huC, Or.inl rfl⟩
  have hdeg_in : ∀ v ∈ C, G'.degree v = 0 := by
    intro v hv
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_neighborFinset] at hw
    simp only [G', deleteEdges_adj] at hw
    exact hw.2 ((hEC_mem v w hw.1).mpr hv)
  have hdeg_out : ∀ v ∉ C, G'.degree v = G.degree v := by
    intro v hv
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [G', mem_neighborFinset, deleteEdges_adj]
    constructor
    · exact fun h => h.1
    · intro hvw
      exact ⟨hvw, fun h => hv ((hEC_mem v w hvw).mp h)⟩
  have hb' : G'.IsBridgeless := by
    apply bridgeless_of_cut
    intro S
    have hcut_eq : cut G' S = cut G (S \ C) := by
      rw [cut_eq_sum_edges, cut_eq_sum_edges]
      congr 1; ext e
      induction e using Sym2.ind with
      | _ a b =>
      simp only [mem_filter, hE', mem_sdiff, mem_edgeFinset]
      constructor
      · rintro ⟨⟨hab, hna⟩, u, huS, v, hvS, hEq⟩
        have haC : a ∉ C := fun h => hna ((hEC_mem a b hab).mpr h)
        have hbC : b ∉ C := fun h => haC (hclosed b h a hab.symm)
        have huC : u ∉ C := by
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        exact ⟨hab, u, ⟨huS, huC⟩, v, fun h => hvS h.1, hEq⟩
      · rintro ⟨hab, u, ⟨huS, huC⟩, v, hvSC, hEq⟩
        have huv : G.Adj u v := by
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        have hvC : v ∉ C := fun h => huC (hclosed v h u huv.symm)
        have hvS : v ∉ S := fun h => hvSC ⟨h, hvC⟩
        have hna : s(a, b) ∉ E_C := by
          intro h
          have haC := (hEC_mem a b hab).mp h
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huC haC
          · exact hvC haC
        exact ⟨⟨hab, hna⟩, u, huS, v, hvS, hEq⟩
    rw [hcut_eq]
    exact cut_ne_one G hb (S \ C)
  refine ⟨hb', ?_, hdeg_in, hdeg_out, ?_⟩
  · intro v
    by_cases hv : v ∈ C
    · rw [hdeg_in v hv]; omega
    · rw [hdeg_out v hv]; exact hsub v
  · rw [hE', card_sdiff_of_subset hsubE]
    have := card_le_card hsubE
    omega

/-- Contracting a gadget `K` to a representative vertex `z ∈ K` with external endpoints `Q`. -/
def contractGraph (G : SimpleGraph V) (K Q : Finset V) (z : V)
    (hdisj : Disjoint K Q) (hz : z ∈ K) : SimpleGraph V where
  Adj a b := (G.Adj a b ∧ a ∉ K ∧ b ∉ K) ∨ (a = z ∧ b ∈ Q) ∨ (b = z ∧ a ∈ Q)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨h1.symm, h3, h2⟩
    · exact Or.inr (Or.inr ⟨rfl, h2⟩)
    · exact Or.inr (Or.inl ⟨rfl, h2⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, _, _⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact G.irrefl h1
    · exact Finset.disjoint_left.mp hdisj hz h2
    · exact Finset.disjoint_left.mp hdisj hz h2⟩

/-- Properties of `contractGraph`: bridgeless, degrees, strict edge drop, `deg3Card` bound, and
color lifting. -/
lemma contractGraph_props (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3)
    (K Q : Finset V) (z : V) (partner : V → V)
    (hdisj : Disjoint K Q) (hz : z ∈ K)
    (hpartK : ∀ q ∈ Q, partner q ∈ K)
    (hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b)
    (hQle3 : Q.card ≤ 3)
    (hQ3 : Q.card = 3 → ∃ x ∈ K, G.degree x = 3)
    (hdrop : Q.card < ∑ x ∈ K, G.degree x) :
    let G' := contractGraph G K Q z hdisj hz
    letI : DecidableRel G'.Adj := Classical.decRel _
    G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
    G'.degree z = Q.card ∧ (∀ x ∈ K, x ≠ z → G'.degree x = 0) ∧
    (∀ x ∉ K, G'.degree x = G.degree x) ∧
    G'.edgeFinset.card < G.edgeFinset.card ∧ deg3Card G' ≤ deg3Card G := by
  classical
  intro G'
  have hzQ : z ∉ Q := Finset.disjoint_left.mp hdisj hz
  have hQnotK : ∀ q ∈ Q, q ∉ K := fun q hq hK => Finset.disjoint_left.mp hdisj hK hq
  -- Exact cut equality: cut G' S = cut G S'
  have hb' : G'.IsBridgeless := by
    apply bridgeless_of_cut
    intro S
    let S' : Finset V := Finset.univ.filter (fun x => if x ∈ K then z ∈ S else x ∈ S)
    have hmemS' : ∀ x, x ∈ S' ↔ (if x ∈ K then z ∈ S else x ∈ S) := by
      intro x; simp only [S', mem_filter, mem_univ, true_and]
    have hcut_eq : cut G' S = cut G S' := by
      rw [cut_eq_sum_edges, cut_eq_sum_edges]
      let f : Sym2 V → Sym2 V :=
        Sym2.lift ⟨fun a b =>
          if a = z ∧ b ∈ Q then s(partner b, b)
          else if b = z ∧ a ∈ Q then s(partner a, a)
          else s(a, b),
          by intro a b; dsimp only
             by_cases h1 : a = z ∧ b ∈ Q <;> by_cases h2 : b = z ∧ a ∈ Q
             · exfalso; exact hzQ (h1.1 ▸ h2.2)
             · rw [if_pos h1, if_neg h2, if_pos h1]
             · rw [if_neg h1, if_pos h2, if_pos h2]
             · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, Sym2.eq_swap]⟩
      have hf_out : ∀ a b, a ∉ K → b ∉ K → f s(a, b) = s(a, b) := by
        intro a b ha hb
        have h1 : ¬ (a = z ∧ b ∈ Q) := fun h => ha (h.1 ▸ hz)
        have h2 : ¬ (b = z ∧ a ∈ Q) := fun h => hb (h.1 ▸ hz)
        simp [f, h1, h2]
      have hf_zq : ∀ q ∈ Q, f s(z, q) = s(partner q, q) := by
        intro q hq; simp [f, hq]
      apply card_bij (fun e _ => f e)
      · intro e he
        rw [mem_filter, mem_edgeFinset] at he ⊢
        obtain ⟨hadj, a, haS, b, hbS, rfl⟩ := he
        rcases hadj with ⟨hab, haK, hbK⟩ | ⟨rfl, hbQ⟩ | ⟨rfl, haQ⟩
        · rw [hf_out a b haK hbK]
          exact ⟨hab, a, (hmemS' a).mpr (by simp [haK, haS]), b,
            fun h => hbS (by simpa [hbK] using (hmemS' b).mp h), rfl⟩
        · rw [hf_zq b hbQ]
          have hpbK : partner b ∈ K := hpartK b hbQ
          have hbnotK : b ∉ K := hQnotK b hbQ
          have hadjG : G.Adj (partner b) b := (hbdry (partner b) hpbK b hbnotK).mpr ⟨hbQ, rfl⟩
          exact ⟨hadjG, partner b, (hmemS' _).mpr (by simp [hpbK, haS]), b,
            fun h => hbS (by simpa [hbnotK] using (hmemS' b).mp h), rfl⟩
        · rw [Sym2.eq_swap, hf_zq a haQ]
          have hpaK : partner a ∈ K := hpartK a haQ
          have hanotK : a ∉ K := hQnotK a haQ
          have hadjG : G.Adj (partner a) a := (hbdry (partner a) hpaK a hanotK).mpr ⟨haQ, rfl⟩
          exact ⟨hadjG, a, (hmemS' a).mpr (by simp [hanotK, haS]), partner a,
            fun h => hbS (by simpa [hpaK] using (hmemS' _).mp h), Sym2.eq_swap⟩
      · intro e1 he1 e2 he2 hEq
        rw [mem_filter, mem_edgeFinset] at he1 he2
        induction e1 using Sym2.ind with | _ a1 b1 =>
        induction e2 using Sym2.ind with | _ a2 b2 =>
        rcases he1.1 with ⟨_, ha1, hb1⟩ | ⟨rfl, hb1⟩ | ⟨rfl, ha1⟩ <;>
        rcases he2.1 with ⟨_, ha2, hb2⟩ | ⟨rfl, hb2⟩ | ⟨rfl, ha2⟩
        · rw [hf_out a1 b1 ha1 hb1, hf_out a2 b2 ha2 hb2] at hEq; exact hEq
        · rw [hf_out a1 b1 ha1 hb1, hf_zq b2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd (hpartK b2 hb2) ha1
          · exact absurd (hpartK b2 hb2) hb1
        · rw [hf_out a1 b1 ha1 hb1, Sym2.eq_swap (a := a2), hf_zq a2 ha2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd (hpartK a2 ha2) ha1
          · exact absurd (hpartK a2 ha2) hb1
        · rw [hf_zq b1 hb1, hf_out a2 b2 ha2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd (h ▸ hpartK b1 hb1) ha2
          · exact absurd (h ▸ hpartK b1 hb1) hb2
        · rw [hf_zq b1 hb1, hf_zq b2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h, _⟩
          · rfl
          · exact absurd (h ▸ hpartK b1 hb1) (hQnotK b2 hb2)
        · rw [hf_zq b1 hb1, Sym2.eq_swap (a := a2), hf_zq a2 ha2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact Sym2.eq_swap
          · exact absurd (h ▸ hpartK b1 hb1) (hQnotK a2 ha2)
        · rw [Sym2.eq_swap (a := a1), hf_zq a1 ha1, hf_out a2 b2 ha2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd (h ▸ hpartK a1 ha1) ha2
          · exact absurd (h ▸ hpartK a1 ha1) hb2
        · rw [Sym2.eq_swap (a := a1), hf_zq a1 ha1, hf_zq b2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact Sym2.eq_swap
          · exact absurd (h ▸ hpartK a1 ha1) (hQnotK b2 hb2)
        · rw [Sym2.eq_swap (a := a1), hf_zq a1 ha1, Sym2.eq_swap (a := a2), hf_zq a2 ha2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h, _⟩
          · rfl
          · exact absurd (h ▸ hpartK a1 ha1) (hQnotK a2 ha2)
      · intro e he
        rw [mem_filter, mem_edgeFinset] at he
        obtain ⟨hadj, a, haS', b, hbS', rfl⟩ := he
        by_cases haK : a ∈ K
        · by_cases hbK : b ∈ K
          · exfalso
            have h1 : z ∈ S := by simpa [haK] using (hmemS' a).mp haS'
            exact hbS' ((hmemS' b).mpr (by simp [hbK, h1]))
          · obtain ⟨hbQ, rfl⟩ := (hbdry a haK b hbK).mp hadj
            have hzS : z ∈ S := by simpa [haK] using (hmemS' _).mp haS'
            have hbS : b ∉ S := fun h => hbS' ((hmemS' b).mpr (by simp [hbK, h]))
            refine ⟨s(z, b), mem_filter.mpr ⟨mem_edgeFinset.mpr (Or.inr (Or.inl ⟨rfl, hbQ⟩)),
              z, hzS, b, hbS, rfl⟩, hf_zq b hbQ⟩
        · by_cases hbK : b ∈ K
          · obtain ⟨haQ, rfl⟩ := (hbdry b hbK a haK).mp hadj.symm
            have haS : a ∈ S := by simpa [haK] using (hmemS' a).mp haS'
            have hzS : z ∉ S := fun h => hbS' ((hmemS' _).mpr (by simp [hbK, h]))
            refine ⟨s(a, z), mem_filter.mpr ⟨mem_edgeFinset.mpr (Or.inr (Or.inr ⟨rfl, haQ⟩)),
              a, haS, z, hzS, rfl⟩, by rw [Sym2.eq_swap, hf_zq a haQ, Sym2.eq_swap]⟩
          · have haS : a ∈ S := by simpa [haK] using (hmemS' a).mp haS'
            have hbS : b ∉ S := fun h => hbS' ((hmemS' b).mpr (by simp [hbK, h]))
            refine ⟨s(a, b), mem_filter.mpr ⟨mem_edgeFinset.mpr (Or.inl ⟨hadj, haK, hbK⟩),
              a, haS, b, hbS, rfl⟩, hf_out a b haK hbK⟩
    rw [hcut_eq]; exact cut_ne_one G hb S'
  -- Degrees
  have hdeg_z : G'.degree z = Q.card := by
    rw [← card_neighborFinset_eq_degree]
    have hNz : G'.neighborFinset z = Q := by
      ext b; rw [mem_neighborFinset]
      constructor
      · rintro (⟨_, hzK, _⟩ | ⟨_, hbQ⟩ | ⟨rfl, hzQ'⟩)
        · exact absurd hz hzK
        · exact hbQ
        · exact absurd hzQ' hzQ
      · intro hbQ; exact Or.inr (Or.inl ⟨rfl, hbQ⟩)
    rw [hNz]
  have hdeg_K0 : ∀ x ∈ K, x ≠ z → G'.degree x = 0 := by
    intro x hxK hxz
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro b hb'; rw [mem_neighborFinset] at hb'
    rcases hb' with ⟨_, hx, _⟩ | ⟨h, _⟩ | ⟨_, hxQ⟩
    · exact hx hxK
    · exact hxz h
    · exact hQnotK x hxQ hxK
  have hdeg_out : ∀ x ∉ K, G'.degree x = G.degree x := by
    intro x hxK
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    apply card_bij (fun b _ => if b = z then partner x else b)
    · intro b hb'; rw [mem_neighborFinset] at hb' ⊢
      rcases hb' with ⟨hxb, _, hbK⟩ | ⟨hxz, _⟩ | ⟨rfl, hxQ⟩
      · have hbz : b ≠ z := fun h => hbK (h ▸ hz)
        simp [hbz, hxb]
      · exact absurd (hxz ▸ hz) hxK
      · simp [(hbdry (partner x) (hpartK x hxQ) x hxK).mpr ⟨hxQ, rfl⟩ |>.symm]
    · intro b1 hb1 b2 hb2 hEq
      rw [mem_neighborFinset] at hb1 hb2
      have hnotK : ∀ b, G'.Adj x b → b ≠ z → b ∉ K := by
        intro b hxb hbz
        rcases hxb with ⟨_, _, hbK⟩ | ⟨hxz, _⟩ | ⟨rfl, _⟩
        · exact hbK
        · exact absurd (hxz ▸ hz) hxK
        · exact absurd rfl hbz
      by_cases h1 : b1 = z <;> by_cases h2 : b2 = z
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hxQ : x ∈ Q := by
          rcases h1 ▸ hb1 with ⟨_, _, hzK⟩ | ⟨hxz, _⟩ | ⟨_, hxQ⟩
          · exact absurd hz hzK
          · exact absurd (hxz ▸ hz) hxK
          · exact hxQ
        exact absurd (hEq ▸ hpartK x hxQ) (hnotK b2 hb2 h2)
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hxQ : x ∈ Q := by
          rcases h2 ▸ hb2 with ⟨_, _, hzK⟩ | ⟨hxz, _⟩ | ⟨_, hxQ⟩
          · exact absurd hz hzK
          · exact absurd (hxz ▸ hz) hxK
          · exact hxQ
        exact absurd (hEq.symm ▸ hpartK x hxQ) (hnotK b1 hb1 h1)
      · simp only [h1, h2, ↓reduceIte] at hEq; exact hEq
    · intro b hb'; rw [mem_neighborFinset] at hb'
      by_cases hbK : b ∈ K
      · obtain ⟨hxQ, rfl⟩ := (hbdry b hbK x hxK).mp hb'.symm
        exact ⟨z, (mem_neighborFinset G' x z).mpr (Or.inr (Or.inr ⟨rfl, hxQ⟩)), by simp⟩
      · have hbz : b ≠ z := fun h => hbK (h ▸ hz)
        exact ⟨b, (mem_neighborFinset G' x b).mpr (Or.inl ⟨hb', hxK, hbK⟩), by simp [hbz]⟩
  -- Subcubic
  have hsub' : ∀ v, G'.degree v ≤ 3 := by
    intro v
    by_cases hvK : v ∈ K
    · by_cases hvz : v = z
      · subst hvz; rw [hdeg_z]; exact hQle3
      · rw [hdeg_K0 v hvK hvz]; omega
    · rw [hdeg_out v hvK]; exact hsub v
  -- Strict edge drop via sum of degrees
  have hElt : G'.edgeFinset.card < G.edgeFinset.card := by
    have hs1 := G.sum_degrees_eq_twice_card_edges
    have hs2 := G'.sum_degrees_eq_twice_card_edges
    have hsumK' : ∑ x ∈ K, G'.degree x = Q.card := by
      rw [← add_sum_erase K (fun x => G'.degree x) hz, hdeg_z]
      have hzero : ∑ x ∈ K.erase z, G'.degree x = 0 :=
        sum_eq_zero (fun x hx => hdeg_K0 x (mem_of_mem_erase hx) (ne_of_mem_erase hx))
      omega
    have hsum_out : ∑ x ∈ Finset.univ \ K, G'.degree x = ∑ x ∈ Finset.univ \ K, G.degree x :=
      sum_congr rfl (fun x hx => hdeg_out x (mem_sdiff.mp hx).2)
    have hpart1 : ∑ x : V, G'.degree x = ∑ x ∈ K, G'.degree x + ∑ x ∈ Finset.univ \ K, G'.degree x := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ K)]
    have hpart2 : ∑ x : V, G.degree x = ∑ x ∈ K, G.degree x + ∑ x ∈ Finset.univ \ K, G.degree x := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ K)]
    omega
  -- deg3Card G' <= deg3Card G
  have h3le : deg3Card G' ≤ deg3Card G := by
    unfold deg3Card
    have hsplit' : (Finset.univ.filter (fun v => G'.degree v = 3)).card =
        (K.filter (fun v => G'.degree v = 3)).card +
        ((Finset.univ \ K).filter (fun v => G'.degree v = 3)).card := by
      rw [← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset (subset_univ K)]
      exact Finset.disjoint_filter_filter disjoint_sdiff
    have hsplit : (Finset.univ.filter (fun v => G.degree v = 3)).card =
        (K.filter (fun v => G.degree v = 3)).card +
        ((Finset.univ \ K).filter (fun v => G.degree v = 3)).card := by
      rw [← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset (subset_univ K)]
      exact Finset.disjoint_filter_filter disjoint_sdiff
    have hout_eq : ((Finset.univ \ K).filter (fun v => G'.degree v = 3)) =
        ((Finset.univ \ K).filter (fun v => G.degree v = 3)) := by
      apply filter_congr; intro x hx; rw [hdeg_out x (mem_sdiff.mp hx).2]
    have hKin : (K.filter (fun v => G'.degree v = 3)).card ≤ (K.filter (fun v => G.degree v = 3)).card := by
      by_cases h3 : Q.card = 3
      · obtain ⟨x, hxK, hxd⟩ := hQ3 h3
        have h1 : (K.filter (fun v => G'.degree v = 3)) ⊆ {z} := by
          intro v hv; rw [mem_filter] at hv; rw [mem_singleton]
          by_contra hne; have := hdeg_K0 v hv.1 hne; omega
        have h2 : 1 ≤ (K.filter (fun v => G.degree v = 3)).card :=
          card_pos.mpr ⟨x, mem_filter.mpr ⟨hxK, hxd⟩⟩
        have h3' : (K.filter (fun v => G'.degree v = 3)).card ≤ 1 := by
          calc _ ≤ ({z} : Finset V).card := card_le_card h1
            _ = 1 := card_singleton z
        omega
      · have hemp : K.filter (fun v => G'.degree v = 3) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hv
          by_cases hvz : v = z
          · subst hvz; rw [hdeg_z]; exact h3
          · rw [hdeg_K0 v hv hvz]; omega
        rw [hemp]; simp
    rw [hout_eq] at hsplit'
    omega
  exact ⟨hb', hsub', hdeg_z, hdeg_K0, hdeg_out, hElt, h3le⟩

/-- Lifting a valid 3-coloring from `contractGraph G K Q z` back to `G`. -/
lemma lift_contract_coloring (G : SimpleGraph V) [DecidableRel G.Adj]
    (K Q : Finset V) (z : V) (partner : V → V)
    (hdisj : Disjoint K Q) (hz : z ∈ K)
    [DecidableRel (contractGraph G K Q z hdisj hz).Adj]
    (hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b)
    (hdeg_out : ∀ x ∉ K, (contractGraph G K Q z hdisj hz).degree x = G.degree x)
    (c' c : Sym2 V → Fin 3)
    (hc' : ValidColoring (contractGraph G K Q z hdisj hz) c')
    (hc_out : ∀ a b, G.Adj a b → a ∉ K → b ∉ K → c s(a, b) = c' s(a, b))
    (hc_bdry : ∀ q ∈ Q, c s(partner q, q) = c' s(z, q))
    (hc_K2 : ∀ x ∈ K, G.degree x = 2 → ∀ y w, G.Adj x y → G.Adj x w → c s(x, y) = c s(x, w))
    (hc_K3 : ∀ x ∈ K, G.degree x = 3 → ∀ y w, G.Adj x y → G.Adj x w → y ≠ w → c s(x, y) ≠ c s(x, w)) :
    ValidColoring G c := by
  classical
  let G' := contractGraph G K Q z hdisj hz
  have hmap : ∀ x, x ∉ K → ∀ y, G.Adj x y →
      G'.Adj x (if y ∈ K then z else y) ∧ c s(x, y) = c' s(x, if y ∈ K then z else y) := by
    intro x hxK y hxy
    by_cases hyK : y ∈ K
    · obtain ⟨hxQ, rfl⟩ := (hbdry y hyK x hxK).mp hxy.symm
      simp only [hyK, ↓reduceIte]
      exact ⟨Or.inr (Or.inr ⟨rfl, hxQ⟩), by rw [Sym2.eq_swap, hc_bdry x hxQ, Sym2.eq_swap]⟩
    · simp only [hyK, ↓reduceIte]
      exact ⟨Or.inl ⟨hxy, hxK, hyK⟩, hc_out x y hxy hxK hyK⟩
  have hmap_inj : ∀ x, x ∉ K → ∀ y w, G.Adj x y → G.Adj x w → y ≠ w →
      (if y ∈ K then z else y) ≠ (if w ∈ K then z else w) := by
    intro x hxK y w hxy hxw hyw hEq
    by_cases hyK : y ∈ K <;> by_cases hwK : w ∈ K
    · obtain ⟨_, hy⟩ := (hbdry y hyK x hxK).mp hxy.symm
      obtain ⟨_, hw⟩ := (hbdry w hwK x hxK).mp hxw.symm
      exact hyw (hy.trans hw.symm)
    · simp only [hyK, hwK, ↓reduceIte] at hEq
      exact hwK (hEq ▸ hz)
    · simp only [hyK, hwK, ↓reduceIte] at hEq
      exact hyK (hEq.symm ▸ hz)
    · simp only [hyK, hwK, ↓reduceIte] at hEq
      exact hyw hEq
  refine ⟨?_, ?_⟩
  · intro x hx2 y w hxy hxw
    by_cases hxK : x ∈ K
    · exact hc_K2 x hxK hx2 y w hxy hxw
    · have hy := hmap x hxK y hxy
      have hw := hmap x hxK w hxw
      rw [hy.2, hw.2]
      exact hc'.1 x (by rw [hdeg_out x hxK]; exact hx2) _ _ hy.1 hw.1
  · intro x hx3 y w hxy hxw hyw
    by_cases hxK : x ∈ K
    · exact hc_K3 x hxK hx3 y w hxy hxw hyw
    · have hy := hmap x hxK y hxy
      have hw := hmap x hxK w hxw
      rw [hy.2, hw.2]
      exact hc'.2 x (by rw [hdeg_out x hxK]; exact hx3) _ _ hy.1 hw.1 (hmap_inj x hxK y w hxy hxw hyw)


private lemma step_deg2_tri_k4e (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 8)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 8 → ∃ c : Sym2 V → Fin 3, ValidColoring G' c)
    (v u w u' : V) (hv2 : G.degree v = 2) (huw : u ≠ w) (hNv : G.neighborFinset v = {u, w})
    (hvu : G.Adj v u) (hvw : G.Adj v w) (hvnbr : ∀ z, G.Adj v z ↔ z = u ∨ z = w)
    (hboth3 : G.degree u = 3 ∧ G.degree w = 3)
    (hu'v : u' ≠ v) (hu'w : u' ≠ w) (hNu : G.neighborFinset u = {v, w, u'})
    (hNw : G.neighborFinset w = {v, u, u'}) (huu' : G.Adj u u') (hww' : G.Adj w u') :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  classical
  have hdu'2 : G.degree u' = 2 := by
    have hle := hsub u'
    have hge : 2 ≤ G.degree u' := by
      rw [← card_neighborFinset_eq_degree]
      calc 2 = ({u, w} : Finset V).card := (card_pair huw).symm
        _ ≤ (G.neighborFinset u').card := card_le_card (insert_subset_iff.mpr
            ⟨(mem_neighborFinset G u' u).mpr huu'.symm,
             singleton_subset_iff.mpr ((mem_neighborFinset G u' w).mpr hww'.symm)⟩)
    by_contra hne2
    have hdu'3 : G.degree u' = 3 := by omega
    obtain ⟨z, hzu, hzw, hNu'⟩ := exists_third_nbr G hdu'3 huu'.symm hww'.symm huw
    have hu'z : G.Adj u' z := (mem_neighborFinset G u' z).mp (by rw [hNu']; simp)
    have hzv : z ≠ v := fun hEq => by
      rcases (hvnbr u').mp (hEq ▸ hu'z.symm) with h | h
      · exact huu'.ne.symm h
      · exact hww'.ne.symm h
    apply cut_ne_one G hb {u, v, w, u'}
    rw [cut_eq_sum_edges, card_eq_one]
    refine ⟨s(u', z), ?_⟩
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_filter, mem_edgeFinset, mem_singleton]
    constructor
    · rintro ⟨hab, x, hxS, y, hyS, hEq⟩
      have hxy : G.Adj x y := by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
      have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
      simp only [mem_insert, mem_singleton, not_or] at hxS hyS
      rcases hxS with hx | hx | hx | hx
      · rw [hx, hNu] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
      · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
      · rw [hx, hNw] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
      · rw [hx, hNu'] at hyN; simp only [mem_insert, mem_singleton] at hyN
        rcases hyN with rfl | rfl | rfl
        · exact absurd rfl hyS.1
        · exact absurd rfl hyS.2.2.1
        · rw [← hx]; exact hEq
    · rintro hEq
      exact ⟨hEq ▸ hu'z, u', by simp, z, by simp [hzu, hzv, hzw, hu'z.ne.symm], hEq⟩
  have hNu' : G.neighborFinset u' = {u, w} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_pair huw, card_neighborFinset_eq_degree, hdu'2])
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_neighborFinset G u' _).mpr huu'.symm
    · exact (mem_neighborFinset G u' _).mpr hww'.symm
  let C : Finset V := {u, v, w, u'}
  have hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := by
    intro x hx y hxy
    have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    simp only [C, mem_insert, mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx | hx
    · rw [hx, hNu] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNw] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNu'] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
  set E_C : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ x ∈ C, x ∈ e)
  set G' := G.deleteEdges (E_C : Set (Sym2 V))
  have hdel := delete_closed_component G hb hsub C hclosed
  change G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
    (∀ v ∈ C, G'.degree v = 0) ∧ (∀ v ∉ C, G'.degree v = G.degree v) ∧
    G'.edgeFinset.card + E_C.card = G.edgeFinset.card at hdel
  obtain ⟨hb', hsub', hdin, hdout, hEcard⟩ := hdel
  have hECpos : 0 < E_C.card := card_pos.mpr
    ⟨s(v, u), mem_filter.mpr ⟨mem_edgeFinset.mpr hvu, v, by simp [C], by simp⟩⟩
  have hE'lt : G'.edgeFinset.card < G.edgeFinset.card := by omega
  have h3le' : deg3Card G' ≤ 8 := by
    refine le_trans (card_le_card ?_) h3le
    intro x hx; rw [mem_filter] at hx ⊢
    by_cases hxC : x ∈ C
    · have := hdin x hxC; omega
    · rw [hdout x hxC] at hx; exact hx
  obtain ⟨c', hc'⟩ := ih G' hE'lt hb' hsub' h3le'
  let c : Sym2 V → Fin 3 := fun e =>
    if e = s(u, v) ∨ e = s(v, w) then 0
    else if e = s(u, w) then 1
    else if e = s(u, u') ∨ e = s(w, u') then 2
    else c' e
  have hc_uv : c s(u, v) = 0 := by simp [c]
  have hc_vw : c s(v, w) = 0 := by simp [c]
  have hc_uw : c s(u, w) = 1 := by
    have h1 : s(u, w) ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw.ne.symm h; exact hvu.ne.symm h]
    have h2 : s(u, w) ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne.symm h; exact huw h]
    simp [c, h1, h2]
  have hc_uu' : c s(u, u') = 2 := by
    have h1 : s(u, u') ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'v h; exact hvu.ne.symm h]
    have h2 : s(u, u') ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne.symm h; exact huw h]
    have h3 : s(u, u') ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'w h; exact huw h]
    simp [c, h1, h2, h3]
  have hc_wu' : c s(w, u') = 2 := by
    have h1 : s(w, u') ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huw.symm h; exact hvw.ne.symm h]
    have h2 : s(w, u') ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hvw.ne.symm h; exact hu'v h]
    have h3 : s(w, u') ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact huw.symm h; exact huu'.ne.symm h]
    simp [c, h1, h2, h3]
  have hc_out_eq : ∀ x y, x ∉ C → c s(x, y) = c' s(x, y) := by
    intro x y hxC
    have hne : s(x, y) ≠ s(u, v) ∧ s(x, y) ≠ s(v, w) ∧ s(x, y) ≠ s(u, w) ∧
        s(x, y) ≠ s(u, u') ∧ s(x, y) ≠ s(w, u') := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hxC (by simp [C]))
    simp [c, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
  have hadj_out : ∀ x y, x ∉ C → G.Adj x y → G'.Adj x y := by
    intro x y hxC hxy
    have hyC : y ∉ C := fun hy => hxC (hclosed y hy x hxy.symm)
    show (G.deleteEdges (E_C : Set (Sym2 V))).Adj x y
    rw [deleteEdges_adj]; refine ⟨hxy, ?_⟩
    intro hmem; rw [Finset.mem_coe, mem_filter] at hmem
    obtain ⟨_, a, ha, hae⟩ := hmem
    rcases Sym2.mem_iff.mp hae with rfl | rfl <;> [exact hxC ha; exact hyC ha]
  refine ⟨c, ?_, ?_⟩
  · intro x hx2 y z hxy hxz
    by_cases hxC : x ∈ C
    · have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
      have hzN : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hxz
      simp only [C, mem_insert, mem_singleton] at hxC
      rcases hxC with hx | hx | hx | hx
      · rw [hx] at hx2; omega
      · rw [hx, hNv] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
        rw [hx]
        exact equal2_colors c (Eq.trans (congrArg c Sym2.eq_swap) hc_uv) hc_vw hyN hzN
      · rw [hx] at hx2; omega
      · rw [hx, hNu'] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
        rw [hx]
        exact equal2_colors c (Eq.trans (congrArg c Sym2.eq_swap) hc_uu')
          (Eq.trans (congrArg c Sym2.eq_swap) hc_wu') hyN hzN
    · rw [hc_out_eq x y hxC, hc_out_eq x z hxC]
      exact hc'.1 x (by rw [hdout x hxC]; exact hx2) y z (hadj_out x y hxC hxy) (hadj_out x z hxC hxz)
  · intro x hx3 y z hxy hxz hyz
    by_cases hxC : x ∈ C
    · have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
      have hzN : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hxz
      simp only [C, mem_insert, mem_singleton] at hxC
      rcases hxC with hx | hx | hx | hx
      · rw [hx, hNu] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
        rw [hx]
        exact distinct3_colors c (k1 := 0) (k2 := 1) (k3 := 2)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hc_uv hc_uw hc_uu' hyN hzN hyz
      · rw [hx] at hx3; omega
      · rw [hx, hNw] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
        rw [hx]
        exact distinct3_colors c (k1 := 0) (k2 := 1) (k3 := 2)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (Eq.trans (congrArg c Sym2.eq_swap) hc_vw)
          (Eq.trans (congrArg c Sym2.eq_swap) hc_uw) hc_wu' hyN hzN hyz
      · rw [hx] at hx3; omega
    · rw [hc_out_eq x y hxC, hc_out_eq x z hxC]
      exact hc'.2 x (by rw [hdout x hxC]; exact hx3) y z (hadj_out x y hxC hxy) (hadj_out x z hxC hxz) hyz

private lemma step_deg2_tri_contract (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 8)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 8 → ∃ c : Sym2 V → Fin 3, ValidColoring G' c)
    (v u w u' w' : V) (hv2 : G.degree v = 2) (huw : u ≠ w) (hNv : G.neighborFinset v = {u, w})
    (hvu : G.Adj v u) (hvw : G.Adj v w) (hvnbr : ∀ z, G.Adj v z ↔ z = u ∨ z = w)
    (hboth3 : G.degree u = 3 ∧ G.degree w = 3)
    (hu'v : u' ≠ v) (hu'w : u' ≠ w) (hNu : G.neighborFinset u = {v, w, u'})
    (hw'v : w' ≠ v) (hw'u : w' ≠ u) (hNw : G.neighborFinset w = {v, u, w'})
    (huu' : G.Adj u u') (hww' : G.Adj w w') (hu'w' : u' ≠ w') :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  classical
  let K : Finset V := {u, v, w}
  let Q : Finset V := {u', w'}
  let partner : V → V := fun q => if q = u' then u else w
  have hdisj : Disjoint K Q := by
    rw [Finset.disjoint_left]; intro x hxK hxQ
    simp only [K, Q, mem_insert, mem_singleton] at hxK hxQ
    rcases hxK with rfl | rfl | rfl <;> rcases hxQ with rfl | rfl
    · exact huu'.ne rfl
    · exact hw'u rfl
    · exact hu'v.symm rfl
    · exact hw'v.symm rfl
    · exact hu'w.symm rfl
    · exact hww'.ne rfl
  have hz : v ∈ K := by simp [K]
  have hpartK : ∀ q ∈ Q, partner q ∈ K := by
    intro q hq; simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [partner, K, Ne.symm hu'w']
  have hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b := by
    intro a haK b hbK
    constructor
    · intro hab
      have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      simp only [K, mem_insert, mem_singleton] at haK
      rcases haK with rfl | rfl | rfl
      · rw [hNu] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner]⟩
      · rw [hNv] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl <;> exact absurd (by simp [K]) hbK
      · rw [hNw] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner, Ne.symm hu'w']⟩
    · rintro ⟨hbQ, rfl⟩
      simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl
      · simp [partner, huu']
      · simp [partner, Ne.symm hu'w', hww']
  have hQcard : Q.card = 2 := card_pair hu'w'
  have hdrop : Q.card < ∑ x ∈ K, G.degree x := by
    have hKsum : ∑ x ∈ K, G.degree x = G.degree u + G.degree v + G.degree w := by
      rw [show K = insert u (insert v {w}) from rfl, sum_insert, sum_insert, sum_singleton]
      · omega
      · simp [hvw.ne]
      · simp [hvu.ne.symm, huw]
    omega
  have hprops := contractGraph_props G hb hsub K Q v partner hdisj hz hpartK hbdry
    (by omega) (by omega) hdrop
  dsimp only at hprops
  obtain ⟨hb', hsub', hdeg_v', _, hdeg_out, hElt, h3le'⟩ := hprops
  set G' := contractGraph G K Q v hdisj hz
  obtain ⟨c', hc'⟩ := ih G' hElt hb' hsub' (le_trans h3le' h3le)
  set k : Fin 3 := c' s(v, u')
  have hk2 : c' s(v, w') = k :=
    (hc'.1 v (by rw [hdeg_v', hQcard]) u' w' (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩))
      (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩))).symm
  have hfin_ne := fin3_ne k
  let c : Sym2 V → Fin 3 := fun e =>
    if e = s(u, u') ∨ e = s(w, w') then k
    else if e = s(u, w) then k + 1
    else if e = s(u, v) ∨ e = s(v, w) then k + 2
    else c' e
  have hcuu' : c s(u, u') = k := by simp [c]
  have hcww' : c s(w, w') = k := by simp [c]
  have hcuw : c s(u, w) = k + 1 := by
    have h1 : s(u, w) ≠ s(u, u') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'w h.symm; exact huu'.ne h]
    have h2 : s(u, w) ≠ s(w, w') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huw h; exact hw'u h.symm]
    simp [c, h1, h2]
  have hcuv : c s(u, v) = k + 2 := by
    have h1 : s(u, v) ≠ s(u, u') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'v h.symm; exact huu'.ne h]
    have h2 : s(u, v) ≠ s(w, w') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huw h; exact hw'u.symm h]
    have h3 : s(u, v) ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw.ne h; exact huw h]
    simp [c, h1, h2, h3]
  have hcvw : c s(v, w) = k + 2 := by
    have h1 : s(v, w) ≠ s(u, u') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne h; exact hu'v.symm h]
    have h2 : s(v, w) ≠ s(w, w') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvw.ne h; exact hw'v h.symm]
    have h3 : s(v, w) ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne h; exact hvw.ne h]
    simp [c, h1, h2, h3]
  refine ⟨c, lift_contract_coloring G K Q v partner hdisj hz hbdry hdeg_out c' c hc' ?_ ?_ ?_ ?_⟩
  · intro a b _ haK hbK
    have hne : s(a, b) ≠ s(u, u') ∧ s(a, b) ≠ s(w, w') ∧ s(a, b) ≠ s(u, w) ∧
        s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(v, w) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])])
    simp [c, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
  · intro q hq; simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp [partner, hcuu', k]
    · simp [partner, Ne.symm hu'w', hcww', hk2]
  · intro x hxK hx2 y z hxy hxz
    simp only [K, mem_insert, mem_singleton] at hxK
    rcases hxK with hx | hx | hx
    · rw [hx] at hx2; omega
    · rw [hx] at hxy hxz ⊢
      exact equal2_colors c (by rw [Sym2.eq_swap]; exact hcuv) hcvw
        ((hvnbr y).mp hxy) ((hvnbr z).mp hxz)
    · rw [hx] at hx2; omega
  · intro x hxK hx3 y z hxy hxz hyz
    have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    have hzN : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hxz
    simp only [K, mem_insert, mem_singleton] at hxK
    rcases hxK with hx | hx | hx
    · rw [hx, hNu] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
      rw [hx]
      exact distinct3_colors c hfin_ne.2.2.symm hfin_ne.2.1.symm hfin_ne.1.symm
        hcuv hcuw hcuu' hyN hzN hyz
    · rw [hx] at hx3; omega
    · rw [hx, hNw] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
      rw [hx]
      exact distinct3_colors c hfin_ne.2.2.symm hfin_ne.2.1.symm hfin_ne.1.symm
        (by rw [Sym2.eq_swap]; exact hcvw) (by rw [Sym2.eq_swap]; exact hcuw) hcww' hyN hzN hyz

private lemma step_deg2_tri_k3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 8)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 8 → ∃ c : Sym2 V → Fin 3, ValidColoring G' c)
    (v u w : V) (hv2 : G.degree v = 2) (huw : u ≠ w) (hNv : G.neighborFinset v = {u, w})
    (hvu : G.Adj v u) (hvw : G.Adj v w)
    (hdu2 : 2 ≤ G.degree u) (hdw2 : 2 ≤ G.degree w)
    (hadj_uw : G.Adj u w) (hboth3 : ¬ (G.degree u = 3 ∧ G.degree w = 3)) :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  classical
  have hboth2 : G.degree u = 2 ∧ G.degree w = 2 := by
    have h1 : G.degree u = 2 → G.degree w = 2 := by
      intro hdu; by_contra hdw
      have hdw3 : G.degree w = 3 := by have := hsub w; omega
      have hNu2 : G.neighborFinset u = {v, w} := by
        symm
        apply eq_of_subset_of_card_le _ (by rw [card_pair hvw.ne, card_neighborFinset_eq_degree, hdu])
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_neighborFinset G u _).mpr hvu.symm
        · exact (mem_neighborFinset G u _).mpr hadj_uw
      obtain ⟨w', hw'v, hw'u, hNw⟩ := exists_third_nbr G hdw3 hvw.symm hadj_uw.symm hvu.ne
      have hww' : G.Adj w w' := (mem_neighborFinset G w w').mp (by rw [hNw]; simp)
      apply cut_ne_one G hb {u, v, w}
      rw [cut_eq_sum_edges, card_eq_one]
      refine ⟨s(w, w'), ?_⟩
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_filter, mem_edgeFinset, mem_singleton]
      constructor
      · rintro ⟨hab, x, hxS, y, hyS, hEq⟩
        have hxy : G.Adj x y := by rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
        have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
        simp only [mem_insert, mem_singleton, not_or] at hxS hyS
        rcases hxS with hx | hx | hx
        · rw [hx, hNu2] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
        · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
        · rw [hx, hNw] at hyN; simp only [mem_insert, mem_singleton] at hyN
          rcases hyN with rfl | rfl | rfl
          · exact absurd rfl hyS.2.1
          · exact absurd rfl hyS.1
          · rw [← hx]; exact hEq
      · rintro hEq
        exact ⟨hEq ▸ hww', w, by simp, w', by simp [hw'u, hw'v, hww'.ne.symm], hEq⟩
    have h2 : G.degree w = 2 → G.degree u = 2 := by
      intro hdw; by_contra hdu
      have hdu3 : G.degree u = 3 := by have := hsub u; omega
      have hNw2 : G.neighborFinset w = {v, u} := by
        symm
        apply eq_of_subset_of_card_le _ (by rw [card_pair hvu.ne, card_neighborFinset_eq_degree, hdw])
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_neighborFinset G w _).mpr hvw.symm
        · exact (mem_neighborFinset G w _).mpr hadj_uw.symm
      obtain ⟨u', hu'v, hu'w, hNu⟩ := exists_third_nbr G hdu3 hvu.symm hadj_uw hvw.ne
      have huu' : G.Adj u u' := (mem_neighborFinset G u u').mp (by rw [hNu]; simp)
      apply cut_ne_one G hb {u, v, w}
      rw [cut_eq_sum_edges, card_eq_one]
      refine ⟨s(u, u'), ?_⟩
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_filter, mem_edgeFinset, mem_singleton]
      constructor
      · rintro ⟨hab, x, hxS, y, hyS, hEq⟩
        have hxy : G.Adj x y := by rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
        have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
        simp only [mem_insert, mem_singleton, not_or] at hxS hyS
        rcases hxS with hx | hx | hx
        · rw [hx, hNu] at hyN; simp only [mem_insert, mem_singleton] at hyN
          rcases hyN with rfl | rfl | rfl
          · exact absurd rfl hyS.2.1
          · exact absurd rfl hyS.2.2
          · rw [← hx]; exact hEq
        · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
        · rw [hx, hNw2] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
      · rintro hEq
        exact ⟨hEq ▸ huu', u, by simp, u', by simp [hu'v, hu'w, huu'.ne.symm], hEq⟩
    have hu_le := hsub u; have hw_le := hsub w
    by_cases hdu : G.degree u = 2
    · exact ⟨hdu, h1 hdu⟩
    · have hdw : G.degree w = 2 := by omega
      exact ⟨h2 hdw, hdw⟩
  have hNu2 : G.neighborFinset u = {v, w} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_pair hvw.ne, card_neighborFinset_eq_degree, hboth2.1])
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_neighborFinset G u _).mpr hvu.symm
    · exact (mem_neighborFinset G u _).mpr hadj_uw
  have hNw2 : G.neighborFinset w = {v, u} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_pair hvu.ne, card_neighborFinset_eq_degree, hboth2.2])
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_neighborFinset G w _).mpr hvw.symm
    · exact (mem_neighborFinset G w _).mpr hadj_uw.symm
  let C : Finset V := {u, v, w}
  have hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := by
    intro x hx y hxy
    have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    simp only [C, mem_insert, mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx
    · rw [hx, hNu2] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNw2] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
  set E_C : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ x ∈ C, x ∈ e)
  set G' := G.deleteEdges (E_C : Set (Sym2 V))
  have hdel := delete_closed_component G hb hsub C hclosed
  change G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
    (∀ v ∈ C, G'.degree v = 0) ∧ (∀ v ∉ C, G'.degree v = G.degree v) ∧
    G'.edgeFinset.card + E_C.card = G.edgeFinset.card at hdel
  obtain ⟨hb', hsub', hdin, hdout, hEcard⟩ := hdel
  have hECpos : 0 < E_C.card := card_pos.mpr
    ⟨s(v, u), mem_filter.mpr ⟨mem_edgeFinset.mpr hvu, v, by simp [C], by simp⟩⟩
  have h3le' : deg3Card G' ≤ 8 := by
    refine le_trans (card_le_card ?_) h3le
    intro x hx; rw [mem_filter] at hx ⊢
    by_cases hxC : x ∈ C
    · have := hdin x hxC; omega
    · rw [hdout x hxC] at hx; exact hx
  obtain ⟨c', hc'⟩ := ih G' (by omega) hb' hsub' h3le'
  let c : Sym2 V → Fin 3 := fun e => if e ∈ E_C then 0 else c' e
  have hnotEC : ∀ x y, x ∉ C → G.Adj x y → s(x, y) ∉ E_C := by
    intro x y hxC hxy hmem
    have hyC : y ∉ C := fun hy => hxC (hclosed y hy x hxy.symm)
    rw [mem_filter] at hmem
    obtain ⟨_, a, ha, hae⟩ := hmem
    rcases Sym2.mem_iff.mp hae with rfl | rfl <;> [exact hxC ha; exact hyC ha]
  refine ⟨c, ?_, ?_⟩
  · intro x hx2 y z hxy hxz
    by_cases hxC : x ∈ C
    · have h1 : s(x, y) ∈ E_C := mem_filter.mpr ⟨mem_edgeFinset.mpr hxy, x, hxC, by simp⟩
      have h2 : s(x, z) ∈ E_C := mem_filter.mpr ⟨mem_edgeFinset.mpr hxz, x, hxC, by simp⟩
      simp [c, h1, h2]
    · have h1 := hnotEC x y hxC hxy; have h2 := hnotEC x z hxC hxz
      simp only [c, h1, h2, ↓reduceIte]
      exact hc'.1 x (by rw [hdout x hxC]; exact hx2) y z
        (deleteEdges_adj.mpr ⟨hxy, h1⟩) (deleteEdges_adj.mpr ⟨hxz, h2⟩)
  · intro x hx3 y z hxy hxz hyz
    have hxC : x ∉ C := by
      intro hxC; simp only [C, mem_insert, mem_singleton] at hxC
      rcases hxC with rfl | rfl | rfl <;> omega
    have h1 := hnotEC x y hxC hxy; have h2 := hnotEC x z hxC hxz
    simp only [c, h1, h2, ↓reduceIte]
    exact hc'.2 x (by rw [hdout x hxC]; exact hx3) y z
      (deleteEdges_adj.mpr ⟨hxy, h1⟩) (deleteEdges_adj.mpr ⟨hxz, h2⟩) hyz

private lemma step_deg2_nonadj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 8)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 8 → ∃ c : Sym2 V → Fin 3, ValidColoring G' c)
    (v u w : V) (hv2 : G.degree v = 2) (huw : u ≠ w)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (hvnbr : ∀ z, G.Adj v z ↔ z = u ∨ z = w)
    (hdu2 : 2 ≤ G.degree u) (hadj_uw : ¬ G.Adj u w) :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  classical
  let K : Finset V := {u, v}
  let Q : Finset V := insert w (G.neighborFinset u \ {v})
  let partner : V → V := fun q => if q = w then v else u
  have hw_not_Nu : w ∉ G.neighborFinset u \ {v} := fun h =>
    hadj_uw ((mem_neighborFinset G u w).mp (mem_sdiff.mp h).1)
  have hdisj : Disjoint K Q := by
    rw [Finset.disjoint_left]; intro x hxK hxQ
    simp only [K, Q, mem_insert, mem_singleton, mem_sdiff, mem_neighborFinset] at hxK hxQ
    rcases hxK with rfl | rfl
    · rcases hxQ with rfl | ⟨h, _⟩
      · exact huw rfl
      · exact G.irrefl h
    · rcases hxQ with rfl | ⟨_, h⟩
      · exact hvw.ne rfl
      · exact h rfl
  have hz : u ∈ K := by simp [K]
  have hpartK : ∀ q ∈ Q, partner q ∈ K := by
    intro q _; by_cases h : q = w <;> simp [partner, K, h]
  have hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b := by
    intro a haK b hbK
    have hbu : b ≠ u := fun h => hbK (by simp [K, h])
    have hbv : b ≠ v := fun h => hbK (by simp [K, h])
    constructor
    · intro hab
      simp only [K, mem_insert, mem_singleton] at haK
      rcases haK with ha | ha
      · rw [ha] at hab ⊢
        have hbw : b ≠ w := fun h => hadj_uw (h ▸ hab)
        exact ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_neighborFinset G u b).mpr hab, by simp [hbv]⟩),
          by simp [partner, hbw]⟩
      · rw [ha] at hab ⊢
        rcases (hvnbr b).mp hab with rfl | rfl
        · exact absurd rfl hbu
        · exact ⟨mem_insert_self _ _, by simp [partner]⟩
    · rintro ⟨hbQ, rfl⟩
      simp only [Q, mem_insert, mem_sdiff, mem_neighborFinset, mem_singleton] at hbQ
      rcases hbQ with rfl | ⟨hub, _⟩
      · simp [partner, hvw]
      · have hbw : b ≠ w := fun h => hadj_uw (h ▸ hub)
        simp [partner, hbw, hub]
  have hQcard : Q.card = G.degree u := by
    rw [card_insert_of_notMem hw_not_Nu,
      card_sdiff_of_subset (singleton_subset_iff.mpr ((mem_neighborFinset G u v).mpr hvu.symm)),
      card_neighborFinset_eq_degree, card_singleton]
    omega
  have hQle3 : Q.card ≤ 3 := by rw [hQcard]; exact hsub u
  have hQ3 : Q.card = 3 → ∃ x ∈ K, G.degree x = 3 := fun h => ⟨u, by simp [K], by omega⟩
  have hdrop : Q.card < ∑ x ∈ K, G.degree x := by
    rw [show K = {u, v} from rfl, sum_pair hvu.ne.symm]; omega
  have hprops := contractGraph_props G hb hsub K Q u partner hdisj hz hpartK hbdry
    hQle3 hQ3 hdrop
  dsimp only at hprops
  obtain ⟨hb', hsub', hdeg_u', _, hdeg_out, hElt, h3le'⟩ := hprops
  set G' := contractGraph G K Q u hdisj hz
  obtain ⟨c', hc'⟩ := ih G' hElt hb' hsub' (le_trans h3le' h3le)
  let c : Sym2 V → Fin 3 := fun e =>
    if e = s(u, v) ∨ e = s(v, w) then c' s(u, w) else c' e
  have hne_vu_vw : ∀ q ∈ Q, q ≠ w → s(u, q) ≠ s(u, v) ∧ s(u, q) ≠ s(v, w) := by
    intro q hq hqw
    have hqK : q ∉ K := Finset.disjoint_right.mp hdisj hq
    have hqv : q ≠ v := fun h => hqK (by simp [K, h])
    refine ⟨?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqv h; exact hvu.ne.symm h]
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne.symm h; exact huw h]
  refine ⟨c, lift_contract_coloring G K Q u partner hdisj hz hbdry hdeg_out c' c hc' ?_ ?_ ?_ ?_⟩
  · intro a b _ haK hbK
    have h1 : s(a, b) ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])]
    have h2 : s(a, b) ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])]
    simp [c, h1, h2]
  · intro q hq
    by_cases hqw : q = w
    · subst hqw; simp [partner, c]
    · have hne := hne_vu_vw q hq hqw
      simp [partner, hqw, c, hne.1, hne.2]
  · intro x hxK hx2 y z hxy hxz
    simp only [K, mem_insert, mem_singleton] at hxK
    rcases hxK with hx | hx
    · rw [hx] at hx2 hxy hxz ⊢
      have hmap_u : ∀ t, G.Adj u t →
          G'.Adj u (if t = v then w else t) ∧ c s(u, t) = c' s(u, if t = v then w else t) := by
        intro t hut
        by_cases htv : t = v
        · subst htv; simp only [↓reduceIte]; exact ⟨Or.inr (Or.inl ⟨rfl, mem_insert_self _ _⟩), by simp [c]⟩
        · have htQ : t ∈ Q := mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_neighborFinset G u t).mpr hut, by simp [htv]⟩)
          have htw : t ≠ w := fun h => hadj_uw (h ▸ hut)
          have hne := hne_vu_vw t htQ htw
          simp only [htv, ↓reduceIte]; exact ⟨Or.inr (Or.inl ⟨rfl, htQ⟩), by simp [c, hne.1, hne.2]⟩
      have hy := hmap_u y hxy; have hz := hmap_u z hxz
      rw [hy.2, hz.2]
      exact hc'.1 u (by rw [hdeg_u', hQcard]; exact hx2) _ _ hy.1 hz.1
    · rw [hx] at hxy hxz ⊢
      exact equal2_colors c (k := c' s(u, w)) (Eq.trans (congrArg c Sym2.eq_swap) (by simp [c])) (by simp [c])
        ((hvnbr y).mp hxy) ((hvnbr z).mp hxz)
  · intro x hxK hx3 y z hxy hxz hyz
    simp only [K, mem_insert, mem_singleton] at hxK
    rcases hxK with hx | hx
    · rw [hx] at hx3 hxy hxz ⊢
      have hmap_u : ∀ t, G.Adj u t →
          G'.Adj u (if t = v then w else t) ∧ c s(u, t) = c' s(u, if t = v then w else t) := by
        intro t hut
        by_cases htv : t = v
        · subst htv; simp only [↓reduceIte]; exact ⟨Or.inr (Or.inl ⟨rfl, mem_insert_self _ _⟩), by simp [c]⟩
        · have htQ : t ∈ Q := mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_neighborFinset G u t).mpr hut, by simp [htv]⟩)
          have htw : t ≠ w := fun h => hadj_uw (h ▸ hut)
          have hne := hne_vu_vw t htQ htw
          simp only [htv, ↓reduceIte]; exact ⟨Or.inr (Or.inl ⟨rfl, htQ⟩), by simp [c, hne.1, hne.2]⟩
      have hy := hmap_u y hxy; have hz := hmap_u z hxz
      rw [hy.2, hz.2]
      have hne_yz : (if y = v then w else y) ≠ (if z = v then w else z) := by
        split_ifs with a1 a2
        · exact absurd (a1.trans a2.symm) hyz
        · exact fun h => hadj_uw (h ▸ hxz)
        · exact fun h => hadj_uw (h.symm ▸ hxy)
        · exact hyz
      exact hc'.2 u (by rw [hdeg_u', hQcard]; exact hx3) _ _ hy.1 hz.1 hne_yz
    · rw [hx] at hx3; omega

private lemma step_tri_coinc (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 8)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 8 → ∃ c : Sym2 V → Fin 3, ValidColoring G' c)
    (hdeg2 : ∀ v : V, G.degree v ≠ 2) (hdeg3_of_adj : ∀ a b, G.Adj a b → G.degree a = 3)
    (p q r p' r' : V) (hpq : G.Adj p q) (hqr : G.Adj q r) (hpr : G.Adj p r)
    (hdp3 : G.degree p = 3) (hdq3 : G.degree q = 3) (hdr3 : G.degree r = 3)
    (hNp : G.neighborFinset p = {q, r, p'}) (hNq : G.neighborFinset q = {p, r, p'})
    (hNr : G.neighborFinset r = {p, q, r'}) :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  classical
  have hpp' : G.Adj p p' := (mem_neighborFinset G p p').mp (by rw [hNp]; simp)
  have hqp' : G.Adj q p' := (mem_neighborFinset G q p').mp (by rw [hNq]; simp)
  have hrr' : G.Adj r r' := (mem_neighborFinset G r r').mp (by rw [hNr]; simp)
  have hdp'3 := hdeg3_of_adj p' p hpp'.symm
  obtain ⟨x, hxp, hxq, hNp'⟩ := exists_third_nbr G hdp'3 hpp'.symm hqp'.symm hpq.ne
  have hp'x : G.Adj p' x := (mem_neighborFinset G p' x).mp (by rw [hNp']; simp)
  by_cases hxr : x = r
  · -- {p, q, r, p'} is a K_4 component
    subst x
    have hr'p' : r' = p' := by
      have : p' ∈ G.neighborFinset r := (mem_neighborFinset G r p').mpr hp'x.symm
      rw [hNr] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact absurd h hpp'.ne.symm
      · exact absurd h hqp'.ne.symm
      · exact h.symm
    subst r'
    let C : Finset V := {p, q, r, p'}
    have hclosed : ∀ a ∈ C, ∀ b, G.Adj a b → b ∈ C := by
      intro a ha b hab
      have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      simp only [C, mem_insert, mem_singleton] at ha ⊢
      rcases ha with ha | ha | ha | ha
      · rw [ha, hNp] at hbN; simp only [mem_insert, mem_singleton] at hbN; tauto
      · rw [ha, hNq] at hbN; simp only [mem_insert, mem_singleton] at hbN; tauto
      · rw [ha, hNr] at hbN; simp only [mem_insert, mem_singleton] at hbN; tauto
      · rw [ha, hNp'] at hbN; simp only [mem_insert, mem_singleton] at hbN; tauto
    set E_C : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ a ∈ C, a ∈ e)
    set G' := G.deleteEdges (E_C : Set (Sym2 V))
    have hdel := delete_closed_component G hb hsub C hclosed
    change G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
      (∀ v ∈ C, G'.degree v = 0) ∧ (∀ v ∉ C, G'.degree v = G.degree v) ∧
      G'.edgeFinset.card + E_C.card = G.edgeFinset.card at hdel
    obtain ⟨hb', hsub', hdin, hdout, hEcard⟩ := hdel
    have hECpos : 0 < E_C.card := card_pos.mpr
      ⟨s(p, q), mem_filter.mpr ⟨mem_edgeFinset.mpr hpq, p, by simp [C], by simp⟩⟩
    have h3le' : deg3Card G' ≤ 8 := by
      refine le_trans (card_le_card ?_) h3le
      intro a ha; rw [mem_filter] at ha ⊢
      by_cases haC : a ∈ C
      · have := hdin a haC; omega
      · rw [hdout a haC] at ha; exact ha
    obtain ⟨c', hc'⟩ := ih G' (by omega) hb' hsub' h3le'
    let c : Sym2 V → Fin 3 := fun e =>
      if e = s(p, q) ∨ e = s(r, p') then 0
      else if e = s(p, r) ∨ e = s(q, p') then 1
      else if e = s(p, p') ∨ e = s(q, r) then 2
      else c' e
    have hc01 : c s(p, q) = 0 := by simp [c]
    have hc23 : c s(r, p') = 0 := by simp [c]
    have hc02 : c s(p, r) = 1 := by
      have h1 : s(p, r) ≠ s(p, q) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqr.ne.symm h; exact hpq.ne h]
      have h2 : s(p, r) ≠ s(r, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpr.ne h; exact hpp'.ne h]
      simp [c, h1, h2]
    have hc13 : c s(q, p') = 1 := by
      have h1 : s(q, p') ≠ s(p, q) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hpq.ne.symm h; exact hpp'.ne.symm h]
      have h2 : s(q, p') ≠ s(r, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqr.ne h; exact hqp'.ne h]
      simp [c, h1, h2]
    have hc03 : c s(p, p') = 2 := by
      have h1 : s(p, p') ≠ s(p, q) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqp'.ne.symm h; exact hpq.ne h]
      have h2 : s(p, p') ≠ s(r, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpr.ne h; exact hpp'.ne h]
      have h3 : s(p, p') ≠ s(p, r) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hp'x.ne h; exact hpr.ne h]
      have h4 : s(p, p') ≠ s(q, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpq.ne h; exact hpp'.ne h]
      simp [c, h1, h2, h3, h4]
    have hc12 : c s(q, r) = 2 := by
      have h1 : s(q, r) ≠ s(p, q) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hpq.ne.symm h; exact hpr.ne.symm h]
      have h2 : s(q, r) ≠ s(r, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqr.ne h; exact hqp'.ne h]
      have h3 : s(q, r) ≠ s(p, r) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpq.ne.symm h; exact hqr.ne h]
      have h4 : s(q, r) ≠ s(q, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hp'x.ne.symm h; exact hqp'.ne h]
      simp [c, h1, h2, h3, h4]
    refine ⟨c, ?_, ?_⟩
    · intro a ha2; exact absurd ha2 (hdeg2 a)
    · intro a ha3 b d hab had hbd
      by_cases haC : a ∈ C
      · have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
        have hdN : d ∈ G.neighborFinset a := (mem_neighborFinset G a d).mpr had
        simp only [C, mem_insert, mem_singleton] at haC
        rcases haC with ha | ha | ha | ha
        · rw [ha, hNp] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
          rw [ha]
          exact distinct3_colors c (k1 := 0) (k2 := 1) (k3 := 2)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            hc01 hc02 hc03 hbN hdN hbd
        · rw [ha, hNq] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
          rw [ha]
          exact distinct3_colors c (k1 := 0) (k2 := 2) (k3 := 1)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (Eq.trans (congrArg c Sym2.eq_swap) hc01) hc12 hc13 hbN hdN hbd
        · rw [ha, hNr] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
          rw [ha]
          exact distinct3_colors c (k1 := 1) (k2 := 2) (k3 := 0)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (Eq.trans (congrArg c Sym2.eq_swap) hc02) (Eq.trans (congrArg c Sym2.eq_swap) hc12) hc23 hbN hdN hbd
        · rw [ha, hNp'] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
          rw [ha]
          exact distinct3_colors c (k1 := 2) (k2 := 1) (k3 := 0)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (Eq.trans (congrArg c Sym2.eq_swap) hc03) (Eq.trans (congrArg c Sym2.eq_swap) hc13)
            (Eq.trans (congrArg c Sym2.eq_swap) hc23) hbN hdN hbd
      · have hnotC : ∀ y, s(a, y) ≠ s(p, q) ∧ s(a, y) ≠ s(r, p') ∧ s(a, y) ≠ s(p, r) ∧
            s(a, y) ≠ s(q, p') ∧ s(a, y) ≠ s(p, p') ∧ s(a, y) ≠ s(q, r) := fun y => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact haC (by simp [C]))
        have k1 := hnotC b; have k2 := hnotC d
        simp only [c, k1.1, k1.2.1, k1.2.2.1, k1.2.2.2.1, k1.2.2.2.2.1, k1.2.2.2.2.2,
          k2.1, k2.2.1, k2.2.2.1, k2.2.2.2.1, k2.2.2.2.2.1, k2.2.2.2.2.2, or_self, ↓reduceIte]
        have hnotEC : ∀ y, G.Adj a y → s(a, y) ∉ E_C := fun y hay hmem => by
          have hyC : y ∉ C := fun hy => haC (hclosed y hy a hay.symm)
          rw [mem_filter] at hmem
          obtain ⟨_, z, hz, hze⟩ := hmem
          rcases Sym2.mem_iff.mp hze with rfl | rfl <;> [exact haC hz; exact hyC hz]
        exact hc'.2 a (by rw [hdout a haC]; exact ha3) b d
          (deleteEdges_adj.mpr ⟨hab, hnotEC b hab⟩)
          (deleteEdges_adj.mpr ⟨had, hnotEC d had⟩) hbd
  · -- x ≠ r: K_4 - e gadget {p, q, r, p'} contracted to p with Q = {x, r'}
    have hr'p' : r' ≠ p' := fun hEq => by
      have : r ∈ G.neighborFinset p' := (mem_neighborFinset G p' r).mpr (hEq ▸ hrr'.symm)
      rw [hNp'] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact hpr.ne.symm h
      · exact hqr.ne.symm h
      · exact hxr h.symm
    have hr'_notK : r' ∉ ({p, q, r, p'} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, hrr'.ne.symm, hr'p'⟩
      · intro h; subst h
        have hcard := card_neighborFinset_eq_degree G r
        rw [hNr, hdr3] at hcard
        have : ({r', q, r'} : Finset V) = {r', q} := by ext z; simp [or_comm]
        rw [this, card_pair hpq.ne] at hcard; omega
      · intro h; subst h
        have hcard := card_neighborFinset_eq_degree G r
        rw [hNr, hdr3] at hcard
        have : ({p, r', r'} : Finset V) = {p, r'} := by ext z; simp
        rw [this, card_pair hpq.ne] at hcard; omega
    have hx_notK : x ∉ ({p, q, r, p'} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxp, hxq, hxr, hp'x.ne.symm⟩
    have hp'_ne_r : p' ≠ r := by
      intro hEq'; have hc := card_neighborFinset_eq_degree G p
      rw [hNp, hEq', hdp3] at hc
      have : ({q, r, r} : Finset V) = {q, r} := by ext z; simp
      rw [this, card_pair hqr.ne] at hc; omega
    have hxr' : x ≠ r' := by
      intro hEq; subst hEq
      have hdx3 := hdeg3_of_adj x p' hp'x.symm
      obtain ⟨z, hzp', hzr, hNx⟩ := exists_third_nbr G hdx3 hp'x.symm hrr'.symm hp'_ne_r
      have hxz : G.Adj x z := (mem_neighborFinset G x z).mp (by rw [hNx]; simp)
      have hz_not : z ∉ ({p, q, r, p', x} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_, hzr, hzp', hxz.ne.symm⟩
        · have : x ∈ G.neighborFinset p := (mem_neighborFinset G p x).mpr (h ▸ hxz.symm)
          rw [hNp] at this; exact hx_notK (by simp only [mem_insert, mem_singleton] at this ⊢; tauto)
        · have : x ∈ G.neighborFinset q := (mem_neighborFinset G q x).mpr (h ▸ hxz.symm)
          rw [hNq] at this; exact hx_notK (by simp only [mem_insert, mem_singleton] at this ⊢; tauto)
      apply cut_ne_one G hb {p, q, r, p', x}
      rw [cut_eq_sum_edges, card_eq_one]
      refine ⟨s(x, z), ?_⟩
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_filter, mem_edgeFinset, mem_singleton]
      constructor
      · rintro ⟨hab, s, hsS, t, htS, hEq⟩
        have hst : G.Adj s t := by rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
        have htN : t ∈ G.neighborFinset s := (mem_neighborFinset G s t).mpr hst
        simp only [mem_insert, mem_singleton, not_or] at hsS htS
        rcases hsS with hs | hs | hs | hs | hs
        · rw [hs, hNp] at htN; simp only [mem_insert, mem_singleton] at htN; tauto
        · rw [hs, hNq] at htN; simp only [mem_insert, mem_singleton] at htN; tauto
        · rw [hs, hNr] at htN; simp only [mem_insert, mem_singleton] at htN; tauto
        · rw [hs, hNp'] at htN; simp only [mem_insert, mem_singleton] at htN; tauto
        · rw [hs, hNx] at htN; simp only [mem_insert, mem_singleton] at htN
          rcases htN with rfl | rfl | rfl
          · exact absurd rfl htS.2.2.2.1
          · exact absurd rfl htS.2.2.1
          · rw [← hs]; exact hEq
      · rintro hEq
        exact ⟨hEq ▸ hxz, x, by simp, z, hz_not, hEq⟩
    let K : Finset V := {p, q, r, p'}
    let Q : Finset V := {x, r'}
    let partner : V → V := fun b => if b = x then p' else r
    have hdisj : Disjoint K Q := by
      rw [Finset.disjoint_right]; intro b hbQ hbK
      simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl <;> [exact hx_notK hbK; exact hr'_notK hbK]
    have hz : p ∈ K := by simp [K]
    have hpartK : ∀ b ∈ Q, partner b ∈ K := by
      intro b hbQ; simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl <;> simp [partner, K, Ne.symm hxr']
    have hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b := by
      intro a haK b hbK
      constructor
      · intro hab
        have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
        simp only [K, mem_insert, mem_singleton] at haK
        rcases haK with rfl | rfl | rfl | rfl
        · rw [hNp] at hbN; simp only [mem_insert, mem_singleton] at hbN
          rcases hbN with rfl | rfl | rfl <;> exact absurd (by simp [K]) hbK
        · rw [hNq] at hbN; simp only [mem_insert, mem_singleton] at hbN
          rcases hbN with rfl | rfl | rfl <;> exact absurd (by simp [K]) hbK
        · rw [hNr] at hbN; simp only [mem_insert, mem_singleton] at hbN
          rcases hbN with rfl | rfl | rfl
          · exact absurd (by simp [K]) hbK
          · exact absurd (by simp [K]) hbK
          · exact ⟨by simp [Q], by simp [partner, Ne.symm hxr']⟩
        · rw [hNp'] at hbN; simp only [mem_insert, mem_singleton] at hbN
          rcases hbN with rfl | rfl | rfl
          · exact absurd (by simp [K]) hbK
          · exact absurd (by simp [K]) hbK
          · exact ⟨by simp [Q], by simp [partner]⟩
      · rintro ⟨hbQ, rfl⟩
        simp only [Q, mem_insert, mem_singleton] at hbQ
        rcases hbQ with rfl | rfl <;> simp [partner, Ne.symm hxr', hp'x, hrr']
    have hQcard : Q.card = 2 := card_pair hxr'
    have hdrop : Q.card < ∑ a ∈ K, G.degree a := by
      have hle : G.degree p ≤ ∑ a ∈ K, G.degree a :=
        single_le_sum (f := fun a => G.degree a) (fun _ _ => Nat.zero_le _) hz
      omega
    have hprops := contractGraph_props G hb hsub K Q p partner hdisj hz hpartK hbdry
      (by omega) (by omega) hdrop
    dsimp only at hprops
    obtain ⟨hb', hsub', hdeg_p', _, hdeg_out, hElt, h3le'⟩ := hprops
    set G' := contractGraph G K Q p hdisj hz
    obtain ⟨c', hc'⟩ := ih G' hElt hb' hsub' (le_trans h3le' h3le)
    set k : Fin 3 := c' s(p, x)
    have hk2 : c' s(p, r') = k :=
      (hc'.1 p (by rw [hdeg_p', hQcard]) x r' (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩))
        (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩))).symm
    have hfin_ne := fin3_ne k
    let c : Sym2 V → Fin 3 := fun e =>
      if e = s(p', x) ∨ e = s(r, r') ∨ e = s(p, q) then k
      else if e = s(p, p') ∨ e = s(q, r) then k + 1
      else if e = s(q, p') ∨ e = s(p, r) then k + 2
      else c' e
    have hne_rp' : r ≠ p' := hp'_ne_r.symm
    have hp_ne_r' : p ≠ r' := fun h => hr'_notK (by simp [h])
    have hq_ne_r' : q ≠ r' := fun h => hr'_notK (by simp [h])
    have hcp'x : c s(p', x) = k := by simp [c]
    have hcrr' : c s(r, r') = k := by simp [c]
    have hcpq : c s(p, q) = k := by simp [c]
    have hcpp' : c s(p, p') = k + 1 := by
      have h1 : s(p, p') ≠ s(p', x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpp'.ne h; exact hxp h.symm]
      have h2 : s(p, p') ≠ s(r, r') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpr.ne h; exact hp_ne_r' h]
      have h3 : s(p, p') ≠ s(p, q) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqp'.ne.symm h; exact hpq.ne h]
      simp [c, h1, h2, h3]
    have hcqr : c s(q, r) = k + 1 := by
      have h1 : s(q, r) ≠ s(p', x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqp'.ne h; exact hxq h.symm]
      have h2 : s(q, r) ≠ s(r, r') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqr.ne h; exact hq_ne_r' h]
      have h3 : s(q, r) ≠ s(p, q) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hpq.ne.symm h; exact hpr.ne.symm h]
      simp [c, h1, h2, h3]
    have hcqp' : c s(q, p') = k + 2 := by
      have h1 : s(q, p') ≠ s(p', x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqp'.ne h; exact hxq h.symm]
      have h2 : s(q, p') ≠ s(r, r') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqr.ne h; exact hq_ne_r' h]
      have h3 : s(q, p') ≠ s(p, q) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hpq.ne.symm h; exact hpp'.ne.symm h]
      have h4 : s(q, p') ≠ s(p, p') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpq.ne.symm h; exact hqp'.ne h]
      have h5 : s(q, p') ≠ s(q, r) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hne_rp' h.symm; exact hqr.ne h]
      simp [c, h1, h2, h3, h4, h5]
    have hcpr : c s(p, r) = k + 2 := by
      have h1 : s(p, r) ≠ s(p', x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpp'.ne h; exact hxp h.symm]
      have h2 : s(p, r) ≠ s(r, r') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpr.ne h; exact hp_ne_r' h]
      have h3 : s(p, r) ≠ s(p, q) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqr.ne.symm h; exact hpq.ne h]
      have h4 : s(p, r) ≠ s(p, p') := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hne_rp' h; exact hpp'.ne h]
      have h5 : s(p, r) ≠ s(q, r) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpq.ne h; exact hpr.ne h]
      simp [c, h1, h2, h3, h4, h5]
    refine ⟨c, lift_contract_coloring G K Q p partner hdisj hz hbdry hdeg_out c' c hc' ?_ ?_ ?_ ?_⟩
    · intro a b _ haK hbK
      have hne : s(a, b) ≠ s(p', x) ∧ s(a, b) ≠ s(r, r') ∧ s(a, b) ≠ s(p, q) ∧
          s(a, b) ≠ s(p, p') ∧ s(a, b) ≠ s(q, r) ∧ s(a, b) ≠ s(q, p') ∧ s(a, b) ≠ s(p, r) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])])
      simp [c, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2]
    · intro b hbQ; simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl
      · simp [partner, hcp'x, k]
      · simp [partner, Ne.symm hxr', hcrr', hk2]
    · intro a _ ha2; exact absurd ha2 (hdeg2 a)
    · intro a haK _ b d hab had hbd
      have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      have hdN : d ∈ G.neighborFinset a := (mem_neighborFinset G a d).mpr had
      simp only [K, mem_insert, mem_singleton] at haK
      rcases haK with ha | ha | ha | ha
      · rw [ha, hNp] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
        rw [ha]
        exact distinct3_colors c hfin_ne.2.1 hfin_ne.1 hfin_ne.2.2.symm hcpq hcpr hcpp' hbN hdN hbd
      · rw [ha, hNq] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
        rw [ha]
        exact distinct3_colors c hfin_ne.1 hfin_ne.2.1 hfin_ne.2.2
          (by rw [Sym2.eq_swap]; exact hcpq) hcqr hcqp' hbN hdN hbd
      · rw [ha, hNr] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
        rw [ha]
        exact distinct3_colors c hfin_ne.2.2.symm hfin_ne.2.1.symm hfin_ne.1.symm
          (by rw [Sym2.eq_swap]; exact hcpr) (by rw [Sym2.eq_swap]; exact hcqr) hcrr' hbN hdN hbd
      · rw [ha, hNp'] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
        rw [ha]
        exact distinct3_colors c hfin_ne.2.2 hfin_ne.1.symm hfin_ne.2.1.symm
          (by rw [Sym2.eq_swap]; exact hcpp') (by rw [Sym2.eq_swap]; exact hcqp') hcp'x hbN hdN hbd

private lemma step_tri_distinct (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 8)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 8 → ∃ c : Sym2 V → Fin 3, ValidColoring G' c)
    (hdeg2 : ∀ v : V, G.degree v ≠ 2)
    (u v w u' v' w' : V) (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hdu3 : G.degree u = 3) (hdv3 : G.degree v = 3) (hdw3 : G.degree w = 3)
    (hu'v : u' ≠ v) (hu'w : u' ≠ w) (hNu : G.neighborFinset u = {v, w, u'})
    (hv'u : v' ≠ u) (hv'w : v' ≠ w) (hNv : G.neighborFinset v = {u, w, v'})
    (hw'u : w' ≠ u) (hw'v : w' ≠ v) (hNw : G.neighborFinset w = {u, v, w'})
    (h12 : u' ≠ v') (h13 : u' ≠ w') (h23 : v' ≠ w') :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  classical
  have huu' : G.Adj u u' := (mem_neighborFinset G u u').mp (by rw [hNu]; simp)
  have hvv' : G.Adj v v' := (mem_neighborFinset G v v').mp (by rw [hNv]; simp)
  have hww' : G.Adj w w' := (mem_neighborFinset G w w').mp (by rw [hNw]; simp)
  let K : Finset V := {u, v, w}
  let Q : Finset V := {u', v', w'}
  let partner : V → V := fun q => if q = u' then u else if q = v' then v else w
  have hdisj : Disjoint K Q := by
    rw [Finset.disjoint_left]; intro a haK haQ
    simp only [K, Q, mem_insert, mem_singleton] at haK haQ
    rcases haK with rfl | rfl | rfl <;> rcases haQ with rfl | rfl | rfl
    · exact huu'.ne rfl
    · exact hv'u rfl
    · exact hw'u rfl
    · exact hu'v.symm rfl
    · exact hvv'.ne rfl
    · exact hw'v rfl
    · exact hu'w.symm rfl
    · exact hv'w.symm rfl
    · exact hww'.ne rfl
  have hz : u ∈ K := by simp [K]
  have hpartK : ∀ q ∈ Q, partner q ∈ K := by
    intro q hq; simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [partner, K, Ne.symm h12, Ne.symm h13, Ne.symm h23]
  have hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b := by
    intro a haK b hbK
    constructor
    · intro hab
      have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      simp only [K, mem_insert, mem_singleton] at haK
      rcases haK with rfl | rfl | rfl
      · rw [hNu] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner]⟩
      · rw [hNv] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner, Ne.symm h12]⟩
      · rw [hNw] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner, Ne.symm h13, Ne.symm h23]⟩
    · rintro ⟨hbQ, rfl⟩
      simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl | rfl <;> simp [partner, Ne.symm h12, Ne.symm h13, Ne.symm h23, huu', hvv', hww']
  have hQcard : Q.card = 3 := by
    rw [card_insert_of_notMem, card_pair h23]; simp [h12, h13]
  have hdrop : Q.card < ∑ a ∈ K, G.degree a := by
    have hKsum : ∑ a ∈ K, G.degree a = G.degree u + G.degree v + G.degree w := by
      rw [show K = insert u (insert v {w}) from rfl, sum_insert, sum_insert, sum_singleton]
      · omega
      · simp [hvw.ne]
      · simp [huv.ne, huw.ne]
    omega
  have hprops := contractGraph_props G hb hsub K Q u partner hdisj hz hpartK hbdry
    (by omega) (fun _ => ⟨u, hz, hdu3⟩) hdrop
  dsimp only at hprops
  obtain ⟨hb', hsub', hdeg_u', _, hdeg_out, hElt, h3le'⟩ := hprops
  set G' := contractGraph G K Q u hdisj hz
  obtain ⟨c', hc'⟩ := ih G' hElt hb' hsub' (le_trans h3le' h3le)
  set k1 : Fin 3 := c' s(u, u')
  set k2 : Fin 3 := c' s(u, v')
  set k3 : Fin 3 := c' s(u, w')
  have hk12 : k1 ≠ k2 := hc'.2 u (by rw [hdeg_u', hQcard]) u' v'
    (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) h12
  have hk13 : k1 ≠ k3 := hc'.2 u (by rw [hdeg_u', hQcard]) u' w'
    (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) h13
  have hk23 : k2 ≠ k3 := hc'.2 u (by rw [hdeg_u', hQcard]) v' w'
    (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) h23
  let c : Sym2 V → Fin 3 := fun e =>
    if e = s(u, u') ∨ e = s(v, w) then k1
    else if e = s(v, v') ∨ e = s(u, w) then k2
    else if e = s(w, w') ∨ e = s(u, v) then k3
    else c' e
  have hcuu' : c s(u, u') = k1 := by simp [c]
  have hcvw : c s(v, w) = k1 := by simp [c]
  have hcvv' : c s(v, v') = k2 := by
    have h1 : s(v, v') ≠ s(u, u') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huv.ne.symm h; exact hu'v h.symm]
    have h2 : s(v, v') ≠ s(v, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hv'w h; exact hvw.ne h]
    simp [c, h1, h2]
  have hcuw : c s(u, w) = k2 := by
    have h1 : s(u, w) ≠ s(u, u') := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'w h.symm; exact huu'.ne h]
    have h2 : s(u, w) ≠ s(v, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huv.ne h; exact huw.ne h]
    simp [c, h1, h2]
  have hcww' : c s(w, w') = k3 := by
    have h1 : s(w, w') ≠ s(u, u') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huw.ne.symm h; exact hu'w h.symm]
    have h2 : s(w, w') ≠ s(v, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hvw.ne.symm h; exact hw'v h]
    have h3 : s(w, w') ≠ s(v, v') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hvw.ne.symm h; exact hw'v h]
    have h4 : s(w, w') ≠ s(u, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact huw.ne.symm h; exact hw'u h]
    simp [c, h1, h2, h3, h4]
  have hcuv : c s(u, v) = k3 := by
    have h1 : s(u, v) ≠ s(u, u') := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'v h.symm; exact huu'.ne h]
    have h2 : s(u, v) ≠ s(v, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huv.ne h; exact huw.ne h]
    have h3 : s(u, v) ≠ s(v, v') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huv.ne h; exact hv'u.symm h]
    have h4 : s(u, v) ≠ s(u, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw.ne h; exact huw.ne h]
    simp [c, h1, h2, h3, h4]
  refine ⟨c, lift_contract_coloring G K Q u partner hdisj hz hbdry hdeg_out c' c hc' ?_ ?_ ?_ ?_⟩
  · intro a b _ haK hbK
    have hne : s(a, b) ≠ s(u, u') ∧ s(a, b) ≠ s(v, w) ∧ s(a, b) ≠ s(v, v') ∧
        s(a, b) ≠ s(u, w) ∧ s(a, b) ≠ s(w, w') ∧ s(a, b) ≠ s(u, v) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])])
    simp [c, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  · intro q hq; simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [partner, hcuu', k1]
    · simp [partner, Ne.symm h12, hcvv', k2]
    · simp [partner, Ne.symm h13, Ne.symm h23, hcww', k3]
  · intro a _ ha2; exact absurd ha2 (hdeg2 a)
  · intro a haK _ b d hab had hbd
    have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
    have hdN : d ∈ G.neighborFinset a := (mem_neighborFinset G a d).mpr had
    simp only [K, mem_insert, mem_singleton] at haK
    rcases haK with ha | ha | ha
    · rw [ha, hNu] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
      rw [ha]
      exact distinct3_colors c hk23.symm hk13.symm hk12.symm hcuv hcuw hcuu' hbN hdN hbd
    · rw [ha, hNv] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
      rw [ha]
      exact distinct3_colors c hk13.symm hk23.symm hk12
        (by rw [Sym2.eq_swap]; exact hcuv) hcvw hcvv' hbN hdN hbd
    · rw [ha, hNw] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
      rw [ha]
      exact distinct3_colors c hk12.symm hk23 hk13
        (by rw [Sym2.eq_swap]; exact hcuw) (by rw [Sym2.eq_swap]; exact hcvw) hcww' hbN hdN hbd

private lemma step_tf_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3le : deg3Card G ≤ 8) (hdeg2 : ∀ v : V, G.degree v ≠ 2)
    (h03 : ∀ v, G.degree v = 0 ∨ G.degree v = 3)
    (htri : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) :
    ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  classical
  let U : Set V := {v | G.degree v = 3}
  let GU : SimpleGraph U := G.induce U
  have hUclosed : ∀ a b, G.Adj a b → (G.degree a = 3 ↔ G.degree b = 3) := by
    intro a b hab
    have ha : G.degree a = 3 := by
      rcases h03 a with h | h
      · exfalso; have : 0 < G.degree a := by
          rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨b, (mem_neighborFinset G a b).mpr hab⟩
        omega
      · exact h
    have hb' : G.degree b = 3 := by
      rcases h03 b with h | h
      · exfalso; have : 0 < G.degree b := by
          rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨a, (mem_neighborFinset G b a).mpr hab.symm⟩
        omega
      · exact h
    exact iff_of_true ha hb'
  have hGU_reg : ∀ x : U, GU.degree x = 3 := by
    intro x
    rw [OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3.degree_induce_of_closed
      G (fun v => G.degree v = 3) hUclosed x]
    exact x.2
  have hGU_tf : ∀ a b c : U, GU.Adj a b → GU.Adj b c → ¬ GU.Adj a c :=
    fun a b c h1 h2 => htri a.1 b.1 c.1 h1 h2
  have hUcard_eq : Fintype.card U = deg3Card G := by
    simp [U, deg3Card, Fintype.card_subtype]
  have hUeven : Even (Fintype.card U) := by
    have hs := GU.sum_degrees_eq_twice_card_edges
    simp only [hGU_reg, sum_const, card_univ, smul_eq_mul] at hs
    rw [Nat.even_iff]; omega
  have hGU_color : ∃ cU : Sym2 U → Fin 3, ValidColoring GU cU := by
    have hle8 : Fintype.card U ≤ 8 := hUcard_eq ▸ h3le
    obtain ⟨k, hk⟩ := hUeven
    have hk_cases : Fintype.card U = 0 ∨ Fintype.card U = 2 ∨ Fintype.card U = 4 ∨
        Fintype.card U = 6 ∨ Fintype.card U = 8 := by omega
    rcases hk_cases with h0 | h2 | h4 | h6 | h8
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro x; exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
      · intro x; exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
    · exfalso
      obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card U by omega)
      have hlt := GU.degree_lt_card_verts x
      rw [hGU_reg x, h2] at hlt; omega
    · exact color_cubic_4 GU h4 hGU_reg
    · exact color_tf_cubic_6 GU h6 hGU_reg hGU_tf
    · exact color_tf_cubic_8 GU h8 hGU_reg hGU_tf
  obtain ⟨cU, hcU⟩ := hGU_color
  let c : Sym2 V → Fin 3 :=
    Sym2.lift ⟨fun a b =>
      if ha : G.degree a = 3 then
        if hb' : G.degree b = 3 then cU s(⟨a, ha⟩, ⟨b, hb'⟩) else 0
      else 0,
      by intro a b; by_cases ha : G.degree a = 3 <;> by_cases hb' : G.degree b = 3
         · simp only [ha, hb', ↓reduceDIte]; rw [Sym2.eq_swap]
         · simp only [ha, hb', ↓reduceDIte]
         · simp only [ha, hb', ↓reduceDIte]
         · simp only [ha, hb', ↓reduceDIte]⟩
  refine ⟨c, ?_, ?_⟩
  · intro v hv2; exact absurd hv2 (hdeg2 v)
  · intro v hv3 u w huv hvw huw
    have hu3 : G.degree u = 3 := (hUclosed v u huv).mp hv3
    have hw3 : G.degree w = 3 := (hUclosed v w hvw).mp hv3
    have h1 : c s(v, u) = cU s(⟨v, hv3⟩, ⟨u, hu3⟩) := by simp [c, hv3, hu3]
    have h2 : c s(v, w) = cU s(⟨v, hv3⟩, ⟨w, hw3⟩) := by simp [c, hv3, hw3]
    rw [h1, h2]
    exact hcU.2 ⟨v, hv3⟩ (hGU_reg ⟨v, hv3⟩) ⟨u, hu3⟩ ⟨w, hw3⟩ huv hvw
      (fun h => huw (congrArg Subtype.val h))


/-- Main inductive theorem: every bridgeless simple subcubic graph with at most 8 vertices of
degree 3 has a valid 3-coloring. -/
theorem exists_validColoring :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = n → G.IsBridgeless → (∀ v, G.degree v ≤ 3) → deg3Card G ≤ 8 →
        ∃ c : Sym2 V → Fin 3, ValidColoring G c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hb hsub h3le
  classical
  have ihV : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 8 → ∃ c : Sym2 V → Fin 3, ValidColoring G' c :=
    fun G' _ hlt => ih G'.edgeFinset.card (hn ▸ hlt) V G' rfl
  by_cases hdeg2 : ∃ v : V, G.degree v = 2
  · obtain ⟨v, hv2⟩ := hdeg2
    obtain ⟨u, w, huw, hNv⟩ := exists_two_nbrs G hv2
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp (by rw [hNv]; simp)
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (by rw [hNv]; simp)
    have hvnbr : ∀ z, G.Adj v z ↔ z = u ∨ z = w := by
      intro z; rw [← mem_neighborFinset, hNv]; simp
    have hdu2 : 2 ≤ G.degree u := by
      have hne1 := degree_ne_one G hb u
      have hpos : 0 < G.degree u := by
        rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hvu.symm⟩
      omega
    have hdw2 : 2 ≤ G.degree w := by
      have hne1 := degree_ne_one G hb w
      have hpos : 0 < G.degree w := by
        rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨v, (mem_neighborFinset G w v).mpr hvw.symm⟩
      omega
    by_cases hadj_uw : G.Adj u w
    · by_cases hboth3 : G.degree u = 3 ∧ G.degree w = 3
      · obtain ⟨u', hu'v, hu'w, hNu⟩ := exists_third_nbr G hboth3.1 hvu.symm hadj_uw hvw.ne
        obtain ⟨w', hw'v, hw'u, hNw⟩ := exists_third_nbr G hboth3.2 hvw.symm hadj_uw.symm hvu.ne
        have huu' : G.Adj u u' := (mem_neighborFinset G u u').mp (by rw [hNu]; simp)
        have hww' : G.Adj w w' := (mem_neighborFinset G w w').mp (by rw [hNw]; simp)
        by_cases hu'w' : u' = w'
        · subst hu'w'
          exact step_deg2_tri_k4e G hb hsub h3le ihV v u w u' hv2 huw hNv hvu hvw hvnbr hboth3
            hu'v hu'w hNu hNw huu' hww'
        · exact step_deg2_tri_contract G hb hsub h3le ihV v u w u' w' hv2 huw hNv hvu hvw hvnbr hboth3
            hu'v hu'w hNu hw'v hw'u hNw huu' hww' hu'w'
      · exact step_deg2_tri_k3 G hb hsub h3le ihV v u w hv2 huw hNv hvu hvw hdu2 hdw2 hadj_uw hboth3
    · exact step_deg2_nonadj G hb hsub h3le ihV v u w hv2 huw hvu hvw hvnbr hdu2 hadj_uw
  · push Not at hdeg2
    have h03 : ∀ v, G.degree v = 0 ∨ G.degree v = 3 := by
      intro v; have := hsub v; have := degree_ne_one G hb v; have := hdeg2 v; omega
    by_cases htri : ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w
    · obtain ⟨u, v, w, huv, hvw, huw⟩ := htri
      have hdeg3_of_adj : ∀ a b, G.Adj a b → G.degree a = 3 := by
        intro a b hab
        rcases h03 a with h | h
        · exfalso; have : 0 < G.degree a := by
            rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨b, (mem_neighborFinset G a b).mpr hab⟩
          omega
        · exact h
      have hdu3 := hdeg3_of_adj u v huv
      have hdv3 := hdeg3_of_adj v u huv.symm
      have hdw3 := hdeg3_of_adj w u huw.symm
      obtain ⟨u', hu'v, hu'w, hNu⟩ := exists_third_nbr G hdu3 huv huw hvw.ne
      obtain ⟨v', hv'u, hv'w, hNv⟩ := exists_third_nbr G hdv3 huv.symm hvw huw.ne
      obtain ⟨w', hw'u, hw'v, hNw⟩ := exists_third_nbr G hdw3 huw.symm hvw.symm huv.ne
      by_cases h12 : u' = v'
      · exact step_tri_coinc G hb hsub h3le ihV hdeg2 hdeg3_of_adj u v w u' w' huv hvw huw
          hdu3 hdv3 hdw3 hNu (h12 ▸ hNv) hNw
      by_cases h13 : u' = w'
      · exact step_tri_coinc G hb hsub h3le ihV hdeg2 hdeg3_of_adj u w v u' v' huw hvw.symm huv
          hdu3 hdw3 hdv3 (by rw [hNu]; ext z; simp only [mem_insert, mem_singleton]; tauto)
          (h13 ▸ hNw) hNv
      by_cases h23 : v' = w'
      · exact step_tri_coinc G hb hsub h3le ihV hdeg2 hdeg3_of_adj v w u v' u' hvw huw.symm huv.symm
          hdv3 hdw3 hdu3 (by rw [hNv]; ext z; simp only [mem_insert, mem_singleton]; tauto)
          (by rw [hNw, ← h23]; ext z; simp only [mem_insert, mem_singleton]; tauto) hNu
      exact step_tri_distinct G hb hsub h3le ihV hdeg2 u v w u' v' w' huv hvw huw
        hdu3 hdv3 hdw3 hu'v hu'w hNu hv'u hv'w hNv hw'u hw'v hNw h12 h13 h23
    · push Not at htri
      exact step_tf_cubic G h3le hdeg2 h03 htri

end Induction

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3.H1 := by
  intro V _ _ G _ hb hsub hle
  obtain ⟨c, hc⟩ :=
    OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H1.exists_validColoring
      G.edgeFinset.card V G rfl hb hsub hle
  exact OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H1.four_flow_of_validColoring
    G hb hsub c hc
