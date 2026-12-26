import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H1

open SimpleGraph

/-! Basic Graph and Connectivity Utilities -/

lemma mk_connected {V : Type} {G : SimpleGraph V} (v : V)
    (h : ∀ u w : V, G.Reachable u w) : G.Connected := by
  have : Nonempty V := ⟨v⟩
  exact ⟨h⟩

lemma connected_induce_of_root {V : Type} {G : SimpleGraph V} {S : Set V}
    (r : V) (hr : r ∈ S)
    (h : ∀ x : V, (hx : x ∈ S) → (G.induce S).Reachable ⟨r, hr⟩ ⟨x, hx⟩) :
    (G.induce S).Connected := by
  refine mk_connected ⟨r, hr⟩ (fun a b => ?_)
  exact (h a.1 a.2).symm.trans (h b.1 b.2)

lemma connected_induce_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  refine mk_connected ⟨v, Set.mem_singleton v⟩ (fun a b => ?_)
  have hab : a = b := Subtype.ext (by rw [Set.mem_singleton_iff.1 a.2, Set.mem_singleton_iff.1 b.2])
  subst hab
  exact Reachable.refl _

lemma reachable_induce_mono {V : Type} {G : SimpleGraph V} {S T : Set V} (hST : S ⊆ T)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hr : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce T).Reachable ⟨u, hST hu⟩ ⟨v, hST hv⟩ := by
  let f : G.induce S →g G.induce T := ⟨fun x => ⟨x.1, hST x.2⟩, fun h => h⟩
  exact hr.map f

lemma connected_induce_union_of_adj {V : Type} {G : SimpleGraph V} {S T : Set V}
    (hS : (G.induce S).Connected) (hT : (G.induce T).Connected)
    {u v : V} (hu : u ∈ S) (hv : v ∈ T) (huv : G.Adj u v) :
    (G.induce (S ∪ T)).Connected := by
  refine connected_induce_of_root u (Or.inl hu) (fun x hx => ?_)
  rcases hx with hxS | hxT
  · exact reachable_induce_mono Set.subset_union_left hu hxS (hS ⟨u, hu⟩ ⟨x, hxS⟩)
  · have hstep : (G.induce (S ∪ T)).Adj ⟨u, Or.inl hu⟩ ⟨v, Or.inr hv⟩ := huv
    exact hstep.reachable.trans
      (reachable_induce_mono Set.subset_union_right hv hxT (hT ⟨v, hv⟩ ⟨x, hxT⟩))

lemma connected_induce_union_of_inter {V : Type} {G : SimpleGraph V} {S T : Set V}
    (hS : (G.induce S).Connected) (hT : (G.induce T).Connected)
    {w : V} (hwS : w ∈ S) (hwT : w ∈ T) :
    (G.induce (S ∪ T)).Connected := by
  refine connected_induce_of_root w (Or.inl hwS) (fun x hx => ?_)
  rcases hx with hxS | hxT
  · exact reachable_induce_mono Set.subset_union_left hwS hxS (hS ⟨w, hwS⟩ ⟨x, hxS⟩)
  · exact reachable_induce_mono Set.subset_union_right hwT hxT (hT ⟨w, hwT⟩ ⟨x, hxT⟩)

/-! Simple Paths as Lists -/

def IsSimplePath {V : Type} (G : SimpleGraph V) (p : List V) (u v : V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ p.head? = some u ∧ p.getLast? = some v

lemma IsSimplePath.ne_nil {V : Type} {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsSimplePath G p u v) : p ≠ [] := by
  intro h
  have := hp.2.2.1
  rw [h] at this
  simp at this

lemma IsSimplePath.head_mem {V : Type} {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsSimplePath G p u v) : u ∈ p :=
  List.mem_of_head? hp.2.2.1

lemma IsSimplePath.last_mem {V : Type} {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsSimplePath G p u v) : v ∈ p :=
  List.mem_of_getLast? hp.2.2.2

lemma IsSimplePath.reverse {V : Type} {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsSimplePath G p u v) : IsSimplePath G p.reverse v u := by
  refine ⟨List.nodup_reverse.2 hp.1, ?_, ?_, ?_⟩
  · exact List.isChain_reverse.2 (hp.2.1.imp (fun _ _ h => h.symm))
  · rw [List.head?_reverse]; exact hp.2.2.2
  · rw [List.getLast?_reverse]; exact hp.2.2.1

lemma IsSimplePath.append_edge {V : Type} {G : SimpleGraph V} {p q : List V} {a b c d : V}
    (hp : IsSimplePath G p a b) (hq : IsSimplePath G q c d)
    (hbc : G.Adj b c) (hdisj : ∀ x ∈ p, x ∉ q) :
    IsSimplePath G (p ++ q) a d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hp.1, hq.1, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩
  · rw [List.isChain_append]
    refine ⟨hp.2.1, hq.2.1, fun x hx y hy => ?_⟩
    rw [hp.2.2.2] at hx
    rw [hq.2.2.1] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx; subst hy
    exact hbc
  · rw [List.head?_append_of_ne_nil _ hp.ne_nil]
    exact hp.2.2.1
  · rw [List.getLast?_append_of_ne_nil _ hq.ne_nil]
    exact hq.2.2.2

lemma connected_of_isChain {V : Type} (G : SimpleGraph V) :
    ∀ (p : List V), p ≠ [] → p.IsChain G.Adj → (G.induce {x | x ∈ p}).Connected
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by
      have hset : ({x | x ∈ [a]} : Set V) = {a} := by ext x; simp
      rw [hset]
      exact connected_induce_singleton G a
  | a :: b :: t, _, hch => by
      have hab : G.Adj a b := (List.isChain_cons_cons.1 hch).1
      have hch' : (b :: t).IsChain G.Adj := (List.isChain_cons_cons.1 hch).2
      have hconn' : (G.induce {x | x ∈ b :: t}).Connected :=
        connected_of_isChain G (b :: t) (List.cons_ne_nil b t) hch'
      have hset : ({x | x ∈ a :: b :: t} : Set V) = {a} ∪ {x | x ∈ b :: t} := by
        ext x; simp
      rw [hset]
      exact connected_induce_union_of_adj (connected_induce_singleton G a) hconn'
        (Set.mem_singleton a) List.mem_cons_self hab

lemma IsSimplePath.connected {V : Type} {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsSimplePath G p u v) : (G.induce {x | x ∈ p}).Connected :=
  connected_of_isChain G p hp.ne_nil hp.2.1

lemma exists_simplePath_of_reachable {V : Type} {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) : ∃ p : List V, IsSimplePath G p u v := by
  classical
  obtain ⟨w⟩ := h
  let w' := w.toPath
  refine ⟨w'.1.support, w'.2.support_nodup, w'.1.isChain_adj_support, ?_, ?_⟩
  · rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _)]
    exact congrArg some (SimpleGraph.Walk.head_support _)
  · rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _)]
    exact congrArg some (SimpleGraph.Walk.getLast_support _)

lemma exists_simplePath_induce {V : Type} {G : SimpleGraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : List V, IsSimplePath G p u v ∧ ∀ x ∈ p, x ∈ S := by
  obtain ⟨q, hq⟩ := exists_simplePath_of_reachable h
  refine ⟨q.map Subtype.val, ?_, ?_⟩
  · refine ⟨hq.1.map Subtype.val_injective, ?_, ?_, ?_⟩
    · rw [List.isChain_map]
      exact hq.2.1
    · rw [List.head?_map, hq.2.2.1]; rfl
    · rw [List.getLast?_map, hq.2.2.2]; rfl
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact y.2

lemma IsSimplePath.split_at {V : Type} {G : SimpleGraph V} {p : List V} {u v x : V}
    (hp : IsSimplePath G p u v) (hx : x ∈ p) :
    ∃ (p₁ p₂ : List V), p = p₁ ++ x :: p₂ ∧
      IsSimplePath G (p₁ ++ [x]) u x ∧
      IsSimplePath G (x :: p₂) x v ∧
      (∀ z ∈ p₁, z ∉ x :: p₂) := by
  obtain ⟨p₁, p₂, heq⟩ := List.append_of_mem hx
  have hnd : (p₁ ++ x :: p₂).Nodup := heq ▸ hp.1
  have hch : (p₁ ++ x :: p₂).IsChain G.Adj := heq ▸ hp.2.1
  have hnd_split := List.nodup_append.1 hnd
  have hnd_x : x ∉ p₁ := fun h => hnd_split.2.2 x h x List.mem_cons_self rfl
  have hnd_p1x : (p₁ ++ [x]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd_split.1, List.nodup_singleton x, fun a ha b hb hab => by
      simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hnd_x ha⟩
  have hch_p1x : (p₁ ++ [x]).IsChain G.Adj := by
    have h1 := List.isChain_append.1 hch
    rw [List.isChain_append]
    refine ⟨h1.1, List.isChain_singleton x, ?_⟩
    intro a ha b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst hb
    exact h1.2.2 a ha x (by simp)
  have hch_xp2 : (x :: p₂).IsChain G.Adj := (List.isChain_append.1 hch).2.1
  have hhead_p1x : (p₁ ++ [x]).head? = some u := by
    cases p₁ with
    | nil =>
      have := hp.2.2.1
      rw [heq] at this
      simpa using this
    | cons a t =>
      have := hp.2.2.1
      rw [heq] at this
      simpa using this
  have hlast_xp2 : (x :: p₂).getLast? = some v := by
    have := hp.2.2.2
    rw [heq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x p₂)] at this
    exact this
  refine ⟨p₁, p₂, heq, ?_, ?_, ?_⟩
  · exact ⟨hnd_p1x, hch_p1x, hhead_p1x, by simp⟩
  · exact ⟨hnd_split.2.1, hch_xp2, rfl, hlast_xp2⟩
  · intro z hz1 hz2
    exact hnd_split.2.2 z hz1 z hz2 rfl

lemma IsSimplePath.split_strict_prefix {V : Type} {G : SimpleGraph V} {p : List V} {u v x : V}
    (hp : IsSimplePath G p u v) (hx : x ∈ p) (hxu : x ≠ u) :
    ∃ (p₁ p₂ : List V) (w : V), p = p₁ ++ x :: p₂ ∧
      IsSimplePath G p₁ u w ∧ G.Adj w x ∧
      IsSimplePath G (x :: p₂) x v ∧
      (∀ z ∈ p₁, z ∉ x :: p₂) := by
  obtain ⟨p₁, p₂, heq, hp1x, hxp2, hdisj⟩ := hp.split_at hx
  cases p₁ with
  | nil =>
    have hhead := hp.2.2.1
    rw [heq] at hhead
    simp at hhead
    exact absurd hhead hxu
  | cons a t =>
    let p₁' := a :: t
    have hne : p₁' ≠ [] := List.cons_ne_nil a t
    let w := p₁'.getLast hne
    have hw_last : p₁'.getLast? = some w := List.getLast?_eq_some_getLast hne
    have hch_split := List.isChain_append.1 hp1x.2.1
    have hwx : G.Adj w x := hch_split.2.2 w (by rw [hw_last]; rfl) x (by simp)
    have hhead_p1 : p₁'.head? = some u := by
      have := hp1x.2.2.1
      simpa [p₁'] using this
    refine ⟨p₁', p₂, w, heq, ?_, hwx, hxp2, hdisj⟩
    exact ⟨(List.nodup_append.1 hp1x.1).1, hch_split.1, hhead_p1, hw_last⟩

lemma IsSimplePath.split_strict_suffix {V : Type} {G : SimpleGraph V} {p : List V} {u v x : V}
    (hp : IsSimplePath G p u v) (hx : x ∈ p) (hxv : x ≠ v) :
    ∃ (p₁ p₂ : List V) (w : V), p = p₁ ++ x :: p₂ ∧
      IsSimplePath G (p₁ ++ [x]) u x ∧ G.Adj x w ∧
      IsSimplePath G p₂ w v ∧
      (∀ z ∈ p₁ ++ [x], z ∉ p₂) := by
  obtain ⟨p₁, p₂, heq, hp1x, hxp2, hdisj⟩ := hp.split_at hx
  cases p₂ with
  | nil =>
    have hlast := hxp2.2.2.2
    simp at hlast
    exact absurd hlast hxv
  | cons b t =>
    have hch := List.isChain_cons_cons.1 hxp2.2.1
    have hnd := List.nodup_cons.1 hxp2.1
    have hlast : (b :: t).getLast? = some v := by
      have := hxp2.2.2.2
      simpa using this
    refine ⟨p₁, b :: t, b, heq, hp1x, hch.1, ⟨hnd.2, hch.2, rfl, hlast⟩, ?_⟩
    intro z hz1 hz2
    simp only [List.mem_append, List.mem_singleton] at hz1
    rcases hz1 with hz1 | rfl
    · exact hdisj z hz1 (List.mem_cons_of_mem x hz2)
    · exact hnd.1 hz2

lemma IsSimplePath.interior_props {V : Type} {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsSimplePath G p u v) (huv : u ≠ v) :
    ({z | z ∈ p ∧ z ≠ u ∧ z ≠ v} = ∅ ∧ G.Adj u v) ∨
    (∃ (q : List V) (a b : V),
      IsSimplePath G q a b ∧ G.Adj u a ∧ G.Adj b v ∧
      {z | z ∈ p ∧ z ≠ u ∧ z ≠ v} = {z | z ∈ q}) := by
  obtain ⟨p₁, p₂, a, heq, hp1, hua, hp2, hdisj⟩ := hp.split_strict_suffix hp.head_mem huv
  have hp1_eq : p₁ = [] := by
    cases p₁ with
    | nil => rfl
    | cons x t =>
      have hhead := hp1.2.2.1
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      subst x
      have hnd := hp1.1
      rw [List.nodup_append] at hnd
      exact absurd rfl (hnd.2.2 u List.mem_cons_self u (List.mem_singleton_self u))
  subst hp1_eq
  simp only [List.nil_append] at heq hdisj
  by_cases hav : a = v
  · left
    subst hav
    refine ⟨?_, hua⟩
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzp hzu hzv
    rw [heq] at hzp
    rcases List.mem_cons.1 hzp with rfl | hzp2
    · exact hzu rfl
    · cases p₂ with
      | nil => exact absurd rfl hp2.ne_nil
      | cons c t =>
        have hc : c = a := by simpa using hp2.2.2.1
        subst c
        cases t with
        | nil =>
          simp only [List.mem_singleton] at hzp2
          exact hzv hzp2
        | cons d t' =>
          have hlast := hp2.2.2.2
          have ha_in_dt : a ∈ d :: t' := by
            have : (d :: t').getLast? = some a := by simpa using hlast
            exact List.mem_of_getLast? this
          exact (List.nodup_cons.1 hp2.1).1 ha_in_dt
  · right
    obtain ⟨q, p₃, b, heq2, hq, hbv, hp3, hdisj2⟩ := hp2.split_strict_prefix hp2.last_mem (Ne.symm hav)
    have hp3_eq : p₃ = [] := by
      cases p₃ with
      | nil => rfl
      | cons c t =>
        have hlast := hp3.2.2.2
        have hv_in_ct : v ∈ c :: t := by
          have : (c :: t).getLast? = some v := by simpa using hlast
          exact List.mem_of_getLast? this
        exact absurd hv_in_ct (List.nodup_cons.1 hp3.1).1
    subst hp3_eq
    refine ⟨q, a, b, hq, hua, hbv, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzp, hzu, hzv⟩
      rw [heq, heq2] at hzp
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzp
      rcases hzp with h1 | hzq | h2
      · exact absurd h1 hzu
      · exact hzq
      · exact absurd h2 hzv
    · intro hzq
      refine ⟨?_, ?_, ?_⟩
      · rw [heq, heq2]
        exact List.mem_cons_of_mem u (List.mem_append_left _ hzq)
      · intro hzu
        subst hzu
        exact hdisj z (List.mem_singleton_self z) (by rw [heq2]; exact List.mem_append_left _ hzq)
      · intro hzv
        subst hzv
        exact hdisj2 z hzq List.mem_cons_self

/-! Pillar 1: K33 Minor to K33 Subdivision -/

structure K33Subdivision {V : Type} (G : SimpleGraph V) where
  a : Fin 3 → V
  b : Fin 3 → V
  a_inj : Function.Injective a
  b_inj : Function.Injective b
  ab_disj : ∀ i j, a i ≠ b j
  path : Fin 3 → Fin 3 → List V
  path_valid : ∀ i j, IsSimplePath G (path i j) (a i) (b j)
  intern_disj_a : ∀ i j k, a k ∈ path i j → k = i
  intern_disj_b : ∀ i j k, b k ∈ path i j → k = j
  intern_disj_path : ∀ i₁ j₁ i₂ j₂ x,
    x ∈ path i₁ j₁ → x ∈ path i₂ j₂ →
    (∀ k, x ≠ a k) → (∀ k, x ≠ b k) → i₁ = i₂ ∧ j₁ = j₂

lemma exists_star_three {V : Type} {G : SimpleGraph V} {S : Set V}
    (hS : (G.induce S).Connected) (x : Fin 3 → V) (hx : ∀ i, x i ∈ S) :
    ∃ (c : V) (q : Fin 3 → List V), c ∈ S ∧
      (∀ i, IsSimplePath G (q i) c (x i)) ∧
      (∀ i z, z ∈ q i → z ∈ S) ∧
      (∀ i j, i ≠ j → ∀ z, z ∈ q i → z ∈ q j → z = c) := by
  classical
  obtain ⟨p, hp, hpS⟩ := exists_simplePath_induce (hx 0) (hx 1) (hS ⟨x 0, hx 0⟩ ⟨x 1, hx 1⟩)
  have hex : ∃ n : ℕ, ∃ (r : List V) (c : V), r.length = n ∧ c ∈ p ∧
      IsSimplePath G r (x 2) c ∧ (∀ z ∈ r, z ∈ S) := by
    obtain ⟨r, hr, hrS⟩ := exists_simplePath_induce (hx 2) (hx 0) (hS ⟨x 2, hx 2⟩ ⟨x 0, hx 0⟩)
    exact ⟨r.length, r, x 0, rfl, hp.head_mem, hr, hrS⟩
  let n0 := Nat.find hex
  obtain ⟨r, c, hrlen, hcp, hr, hrS⟩ := Nat.find_spec hex
  have hr_meet : ∀ z ∈ r, z ∈ p → z = c := by
    intro z hzr hzp
    by_contra hzc
    obtain ⟨r₁, r₂, _, heq, hr1, _, _, _⟩ := hr.split_strict_suffix hzr hzc
    have hlt : (r₁ ++ [z]).length < Nat.find hex := by
      rw [← hrlen, heq]
      simp only [List.length_append, List.length_cons, List.length_nil]
      have hne : r₂ ≠ [] := by
        intro h
        subst h
        have := hr.2.2.2
        rw [heq] at this
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z []),
          List.getLast?_singleton, Option.some.injEq] at this
        exact hzc this
      have : 0 < r₂.length := List.length_pos_of_ne_nil hne
      omega
    have hr1S : ∀ w ∈ r₁ ++ [z], w ∈ S := fun w hw => hrS w (by
      rw [heq]
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact List.mem_append_left _ hw
      · exact List.mem_append_right _ List.mem_cons_self)
    exact Nat.find_min hex hlt ⟨r₁ ++ [z], z, rfl, hzp, hr1, hr1S⟩
  obtain ⟨p₁, p₂, hp_eq, hp1, hp2, hp_disj⟩ := hp.split_at hcp
  let q : Fin 3 → List V := fun i =>
    match i with
    | ⟨0, _⟩ => (p₁ ++ [c]).reverse
    | ⟨1, _⟩ => c :: p₂
    | ⟨2, _⟩ => r.reverse
  refine ⟨c, q, hpS c hcp, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hp1.reverse
    · exact hp2
    · exact hr.reverse
  · intro i z hz
    fin_cases i
    · have hz' : z ∈ p₁ ++ [c] := List.mem_reverse.1 hz
      apply hpS z
      rw [hp_eq]
      simp only [List.mem_append, List.mem_singleton] at hz'
      rcases hz' with h | rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ List.mem_cons_self
    · exact hpS z (by rw [hp_eq]; exact List.mem_append_right _ hz)
    · exact hrS z (List.mem_reverse.1 hz)
  · intro i j hij z hzi hzj
    have hq0_sub : ∀ w ∈ (p₁ ++ [c]).reverse, w ∈ p := fun w hw => by
      have hw' := List.mem_reverse.1 hw
      rw [hp_eq]
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with h | rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ List.mem_cons_self
    have hq1_sub : ∀ w ∈ c :: p₂, w ∈ p := fun w hw => by
      rw [hp_eq]; exact List.mem_append_right _ hw
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hz1 := List.mem_reverse.1 hzi
      simp only [List.mem_append, List.mem_singleton] at hz1
      rcases hz1 with h | rfl
      · exact absurd hzj (hp_disj z h)
      · rfl
    · exact hr_meet z (List.mem_reverse.1 hzj) (hq0_sub z hzi)
    · have hz2 := List.mem_reverse.1 hzj
      simp only [List.mem_append, List.mem_singleton] at hz2
      rcases hz2 with h | rfl
      · exact absurd hzi (hp_disj z h)
      · rfl
    · exact absurd rfl hij
    · exact hr_meet z (List.mem_reverse.1 hzj) (hq1_sub z hzi)
    · exact hr_meet z (List.mem_reverse.1 hzi) (hq0_sub z hzj)
    · exact hr_meet z (List.mem_reverse.1 hzi) (hq1_sub z hzj)
    · exact absurd rfl hij

lemma k33_minor_to_subdivision {V : Type} {G : SimpleGraph V}
    (A B : Fin 3 → Set V)
    (hA : ∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected)
    (hB : ∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected)
    (hAA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hBB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hAB : ∀ i j, Disjoint (A i) (B j))
    (hadj : ∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v) :
    Nonempty (K33Subdivision G) := by
  classical
  choose u hu v hv huv using hadj
  have hstarA : ∀ i, ∃ (c : V) (q : Fin 3 → List V), c ∈ A i ∧
      (∀ j, IsSimplePath G (q j) c (u i j)) ∧
      (∀ j z, z ∈ q j → z ∈ A i) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ z, z ∈ q j₁ → z ∈ q j₂ → z = c) :=
    fun i => exists_star_three (hA i).2 (fun j => u i j) (fun j => hu i j)
  choose a pA haA hpA hpAS hpA_disj using hstarA
  have hstarB : ∀ j, ∃ (c : V) (q : Fin 3 → List V), c ∈ B j ∧
      (∀ i, IsSimplePath G (q i) c (v i j)) ∧
      (∀ i z, z ∈ q i → z ∈ B j) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → ∀ z, z ∈ q i₁ → z ∈ q i₂ → z = c) :=
    fun j => exists_star_three (hB j).2 (fun i => v i j) (fun i => hv i j)
  choose b pB hbB hpB hpBS hpB_disj using hstarB
  refine ⟨{
    a := a
    b := b
    a_inj := fun i₁ i₂ heq => by
      by_contra hne
      exact Set.disjoint_left.1 (hAA i₁ i₂ hne) (haA i₁) (heq ▸ haA i₂)
    b_inj := fun j₁ j₂ heq => by
      by_contra hne
      exact Set.disjoint_left.1 (hBB j₁ j₂ hne) (hbB j₁) (heq ▸ hbB j₂)
    ab_disj := fun i j heq =>
      Set.disjoint_left.1 (hAB i j) (haA i) (heq ▸ hbB j)
    path := fun i j => pA i j ++ (pB j i).reverse
    path_valid := fun i j =>
      (hpA i j).append_edge (hpB j i).reverse (huv i j) (fun x hxA hxB =>
        Set.disjoint_left.1 (hAB i j) (hpAS i j x hxA) (hpBS j i x (List.mem_reverse.1 hxB)))
    intern_disj_a := fun i j k hk => by
      simp only [List.mem_append, List.mem_reverse] at hk
      rcases hk with hkA | hkB
      · by_contra hki
        exact Set.disjoint_left.1 (hAA k i hki) (haA k) (hpAS i j (a k) hkA)
      · exact absurd (hpBS j i (a k) hkB) (Set.disjoint_left.1 (hAB k j) (haA k))
    intern_disj_b := fun i j k hk => by
      simp only [List.mem_append, List.mem_reverse] at hk
      rcases hk with hkA | hkB
      · exact absurd (hpAS i j (b k) hkA) (Set.disjoint_right.1 (hAB i k) (hbB k))
      · by_contra hkj
        exact Set.disjoint_left.1 (hBB k j hkj) (hbB k) (hpBS j i (b k) hkB)
    intern_disj_path := fun i₁ j₁ i₂ j₂ x hx1 hx2 hna hnb => by
      simp only [List.mem_append, List.mem_reverse] at hx1 hx2
      rcases hx1 with h1A | h1B <;> rcases hx2 with h2A | h2B
      · have hi : i₁ = i₂ := by
          by_contra hne
          exact Set.disjoint_left.1 (hAA i₁ i₂ hne) (hpAS i₁ j₁ x h1A) (hpAS i₂ j₂ x h2A)
        subst hi
        have hj : j₁ = j₂ := by
          by_contra hne
          exact hna i₁ (hpA_disj i₁ j₁ j₂ hne x h1A h2A)
        exact ⟨rfl, hj⟩
      · exact absurd (hpBS j₂ i₂ x h2B) (Set.disjoint_left.1 (hAB i₁ j₂) (hpAS i₁ j₁ x h1A))
      · exact absurd (hpBS j₁ i₁ x h1B) (Set.disjoint_left.1 (hAB i₂ j₁) (hpAS i₂ j₂ x h2A))
      · have hj : j₁ = j₂ := by
          by_contra hne
          exact Set.disjoint_left.1 (hBB j₁ j₂ hne) (hpBS j₁ i₁ x h1B) (hpBS j₂ i₂ x h2B)
        subst hj
        have hi : i₁ = i₂ := by
          by_contra hne
          exact hnb j₁ (hpB_disj j₁ i₁ i₂ hne x h1B h2B)
        exact ⟨hi, rfl⟩
  }⟩

/-! Pillar 4: Three-Component 3-Cutset Contradiction -/

def compAvoid {V : Type} (G : SimpleGraph V) (S : Set V) (x : V) (hx : x ∉ S) : Set V :=
  {y | ∃ hy : y ∉ S, (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩}

lemma mem_compAvoid_self {V : Type} {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∉ S) :
    x ∈ compAvoid G S x hx :=
  ⟨hx, Reachable.refl _⟩

lemma compAvoid_disjoint {V : Type} {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∉ S) :
    Disjoint (compAvoid G S x hx) S :=
  Set.disjoint_left.2 (fun _ hy hyS => hy.1 hyS)

lemma compAvoid_closed {V : Type} {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∉ S)
    {y z : V} (hy : y ∈ compAvoid G S x hx) (hz : z ∉ S) (hyz : G.Adj y z) :
    z ∈ compAvoid G S x hx := by
  obtain ⟨hyS, hreach⟩ := hy
  have hstep : (G.induce Sᶜ).Adj ⟨y, hyS⟩ ⟨z, hz⟩ := hyz
  exact ⟨hz, hreach.trans hstep.reachable⟩

lemma compAvoid_connected {V : Type} {G : SimpleGraph V} {S : Set V} {x : V} (hx : x ∉ S) :
    (G.induce (compAvoid G S x hx)).Connected := by
  refine connected_induce_of_root x (mem_compAvoid_self hx) (fun y hy => ?_)
  obtain ⟨hyS, hreach⟩ := hy
  obtain ⟨p, hp, hpS⟩ := exists_simplePath_induce hx hyS hreach
  have hpC : ∀ z ∈ p, z ∈ compAvoid G S x hx := by
    intro z hzp
    obtain ⟨p₁, p₂, heq, hp1, _, _⟩ := hp.split_at hzp
    have hsub1 : {w | w ∈ p₁ ++ [z]} ⊆ Sᶜ := fun w hw => by
      apply hpS w
      rw [heq]
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with h | rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ List.mem_cons_self
    exact ⟨hpS z hzp, reachable_induce_mono hsub1 hp1.head_mem hp1.last_mem
      (hp1.connected ⟨x, hp1.head_mem⟩ ⟨z, hp1.last_mem⟩)⟩
  have hsub : {w | w ∈ p} ⊆ compAvoid G S x hx := fun w hw => hpC w hw
  exact reachable_induce_mono hsub hp.head_mem hp.last_mem
    (hp.connected ⟨x, hp.head_mem⟩ ⟨y, hp.last_mem⟩)

lemma compAvoid_eq_of_mem {V : Type} {G : SimpleGraph V} {S : Set V} {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : y ∈ compAvoid G S x hx) :
    compAvoid G S y hy = compAvoid G S x hx := by
  ext z
  constructor
  · rintro ⟨hz, hr⟩
    exact ⟨hz, hxy.2.trans hr⟩
  · rintro ⟨hz, hr⟩
    exact ⟨hz, hxy.2.symm.trans hr⟩

lemma compAvoid_disjoint_of_not_reachable {V : Type} {G : SimpleGraph V} {S : Set V} {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hnr : ¬ (G.induce Sᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    Disjoint (compAvoid G S x hx) (compAvoid G S y hy) := by
  refine Set.disjoint_left.2 (fun z hzx hzy => hnr (hzx.2.trans hzy.2.symm))

lemma compAvoid_adj_all_of_3conn {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (h3conn : ∀ (S : Finset V) (A B : Set V), S.card ≤ 2 →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b)
    {S : Finset V} (hScard : S.card = 3) {x : V} (hx : x ∉ (S : Set V))
    {s : V} (hs : s ∈ S) :
    ∃ y ∈ compAvoid G (S : Set V) x hx, G.Adj y s := by
  by_contra hno
  push Not at hno
  let S' : Finset V := S.erase s
  have hS'card : S'.card ≤ 2 := by
    rw [Finset.card_erase_of_mem hs, hScard]
  let A : Set V := compAvoid G (S : Set V) x hx
  let B : Set V := (A ∪ (S' : Set V))ᶜ
  have hAne : A.Nonempty := ⟨x, mem_compAvoid_self hx⟩
  have hBne : B.Nonempty := by
    refine ⟨s, fun h => ?_⟩
    rcases h with hsA | hsS'
    · exact hsA.1 hs
    · exact (Finset.mem_erase.1 hsS').1 rfl
  have hAB : Disjoint A B := Set.disjoint_left.2 (fun v hvA hvB => hvB (Or.inl hvA))
  have hAS' : Disjoint A (S' : Set V) :=
    Set.disjoint_left.2 (fun v hvA hvS' => hvA.1 (Finset.mem_of_mem_erase hvS'))
  have hBS' : Disjoint B (S' : Set V) :=
    Set.disjoint_left.2 (fun v hvB hvS' => hvB (Or.inr hvS'))
  have hcov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S' := by
    intro v
    by_cases hvA : v ∈ A
    · exact Or.inl hvA
    · by_cases hvS' : v ∈ S'
      · exact Or.inr (Or.inr hvS')
      · exact Or.inr (Or.inl (fun h => h.elim hvA hvS'))
  obtain ⟨a, haA, b, hbB, hab⟩ := h3conn S' A B hS'card hAne hBne hAB hAS' hBS' hcov
  by_cases hbS : b ∈ S
  · have hbs : b = s := by
      by_contra hne
      exact hbB (Or.inr (Finset.mem_erase.2 ⟨hne, hbS⟩))
    subst hbs
    exact hno a haA hab
  · exact hbB (Or.inl (compAvoid_closed hx haA hbS hab))

lemma reachable_to_S_in_comp {V : Type} {G : SimpleGraph V} {S : Set V}
    {s₁ s₂ : V} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {C : Set V} (hCdisj : Disjoint C S)
    (hCclosed : ∀ y ∈ C, ∀ z, z ∉ S → G.Adj y z → z ∈ C)
    {X : Set V}
    (hXconn : ((G ⊔ SimpleGraph.edge s₁ s₂).induce X).Connected)
    {s0 : V} (hs0X : s0 ∈ X) (hs0S : s0 ∈ S)
    {x : V} (hxX : x ∈ X) (hxC : x ∈ C) :
    ∃ (s : V) (hsX : s ∈ X) (hsS : s ∈ S),
      (G.induce (X ∩ (C ∪ S))).Reachable ⟨x, hxX, Or.inl hxC⟩ ⟨s, hsX, Or.inr hsS⟩ := by
  classical
  let G' := G ⊔ SimpleGraph.edge s₁ s₂
  have hex : ∃ n : ℕ, ∃ (p : List V) (s : V), p.length = n ∧ s ∈ S ∧
      IsSimplePath G' p x s ∧ (∀ z ∈ p, z ∈ X) := by
    obtain ⟨p, hp, hpX⟩ := exists_simplePath_induce hxX hs0X (hXconn ⟨x, hxX⟩ ⟨s0, hs0X⟩)
    exact ⟨p.length, p, s0, rfl, hs0S, hp, hpX⟩
  obtain ⟨p, s, hplen, hsS, hp, hpX⟩ := Nat.find_spec hex
  have hp_notS : ∀ z ∈ p, z ≠ s → z ∉ S := by
    intro z hzp hzs hzS
    obtain ⟨p₁, p₂, _, heq, hp1, _, _, _⟩ := hp.split_strict_suffix hzp hzs
    have hlt : (p₁ ++ [z]).length < Nat.find hex := by
      rw [← hplen, heq]
      simp only [List.length_append, List.length_cons, List.length_nil]
      have hne : p₂ ≠ [] := by
        intro h
        subst h
        have := hp.2.2.2
        rw [heq] at this
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z []),
          List.getLast?_singleton, Option.some.injEq] at this
        exact hzs this
      have : 0 < p₂.length := List.length_pos_of_ne_nil hne
      omega
    have hp1X : ∀ w ∈ p₁ ++ [z], w ∈ X := fun w hw => hpX w (by
      rw [heq]
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with h | rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ List.mem_cons_self)
    exact Nat.find_min hex hlt ⟨p₁ ++ [z], z, rfl, hzS, hp1, hp1X⟩
  -- Prove by induction on any suffix of p that G'-edges are G-edges and vertices before s lie in C
  have hG_edge : ∀ a b, a ∉ S → G'.Adj a b → G.Adj a b := by
    intro a b ha hab
    rcases (SimpleGraph.sup_adj G _ a b).1 hab with hG | hedge
    · exact hG
    · rcases ((SimpleGraph.edge_adj s₁ s₂ a b).1 hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hs₁ ha
      · exact absurd hs₂ ha
  have hchain_G : p.IsChain G.Adj := by
    have aux : ∀ l : List V, l.IsChain G'.Adj → (∀ a b l₁ l₂, l = l₁ ++ a :: b :: l₂ → a ∉ S) →
        l.IsChain G.Adj := by
      intro l hch hnot
      rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hch ⊢
      intro a b l₁ l₂ hl
      exact hG_edge a b (hnot a b l₁ l₂ hl) (hch hl)
    refine aux p hp.2.1 (fun a b l₁ l₂ hl => ?_)
    have ha_mem : a ∈ p := by rw [hl]; simp
    have ha_ne : a ≠ s := by
      intro rfl
      have hlast := hp.2.2.2
      rw [hl] at hlast
      have hne : b :: l₂ ≠ [] := List.cons_ne_nil b l₂
      have hs_in_bl2 : a ∈ b :: l₂ := by
        have : (b :: l₂).getLast? = some a := by
          have h1 : (l₁ ++ a :: b :: l₂).getLast? = (a :: b :: l₂).getLast? :=
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a _)
          rw [h1] at hlast
          simpa using hlast
        exact List.mem_of_getLast? this
      have hnd := hp.1
      rw [hl, List.nodup_append] at hnd
      exact (List.nodup_cons.1 hnd.2.1).1 hs_in_bl2
    exact hp_notS a ha_mem ha_ne
  have hmem_CS : ∀ z ∈ p, z ∈ C ∪ S := by
    have aux : ∀ l : List V, l.IsChain G.Adj →
        (∀ h : l ≠ [], l.head h ∈ C) →
        (∀ z ∈ l, z ∉ S) →
        ∀ z ∈ l, z ∈ C := by
      intro l
      induction l with
      | nil => intro _ _ _ z hz; cases hz
      | cons a t ih =>
        intro hch hhead hnot z hz
        have haC : a ∈ C := hhead (List.cons_ne_nil a t)
        rcases List.mem_cons.1 hz with rfl | hzt
        · exact haC
        · cases t with
          | nil => cases hzt
          | cons b t' =>
            have hab : G.Adj a b := (List.isChain_cons_cons.1 hch).1
            have hcht : (b :: t').IsChain G.Adj := (List.isChain_cons_cons.1 hch).2
            have hbnot : b ∉ S := hnot b (List.mem_cons_of_mem a List.mem_cons_self)
            exact ih hcht (fun _ => hCclosed a haC b hbnot hab)
              (fun w hw => hnot w (List.mem_cons_of_mem a hw)) z hzt
    have hxs : x ≠ s := fun h => Set.disjoint_left.1 hCdisj hxC (h ▸ hsS)
    obtain ⟨p₁, p₂, w, heq, hp1, _, hp2, hdisj⟩ := hp.split_strict_prefix hp.last_mem (Ne.symm hxs)
    have hp2_nil : p₂ = [] := by
      cases p₂ with
      | nil => rfl
      | cons b t =>
        have hlast := hp2.2.2.2
        have hs_in : s ∈ b :: t := by
          have : (b :: t).getLast? = some s := by simpa using hlast
          exact List.mem_of_getLast? this
        exact absurd hs_in (List.nodup_cons.1 hp2.1).1
    subst hp2_nil
    have hp1_chG : p₁.IsChain G.Adj := by
      rw [heq] at hchain_G
      exact (List.isChain_append.1 hchain_G).1
    have hp1_headC : ∀ h : p₁ ≠ [], p₁.head h ∈ C := by
      intro h
      have hh := hp1.2.2.1
      rw [List.head?_eq_some_head h, Option.some.injEq] at hh
      rw [hh]; exact hxC
    have hp1_notS : ∀ z ∈ p₁, z ∉ S := by
      intro z hz
      apply hp_notS z (by rw [heq]; exact List.mem_append_left _ hz)
      intro hzs
      subst hzs
      exact hdisj z hz List.mem_cons_self
    intro z hzp
    rw [heq] at hzp
    simp only [List.mem_append, List.mem_singleton] at hzp
    rcases hzp with hzp1 | rfl
    · exact Or.inl (aux p₁ hp1_chG hp1_headC hp1_notS z hzp1)
    · exact Or.inr hsS
  have hp_sub : {z | z ∈ p} ⊆ X ∩ (C ∪ S) := fun z hz => ⟨hpX z hz, hmem_CS z hz⟩
  have hp_connG : (G.induce {z | z ∈ p}).Connected := connected_of_isChain G p hp.ne_nil hchain_G
  exact ⟨s, hpX s hp.last_mem, hsS,
    reachable_induce_mono hp_sub hp.head_mem hp.last_mem
      (hp_connG ⟨x, hp.head_mem⟩ ⟨s, hp.last_mem⟩)⟩

lemma three_comp_cutset_contradiction {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno5 : ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5)
    (hmax : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      OMA.S_arxiv_1809_05975.HasCompleteMinor (G ⊔ SimpleGraph.edge u v) 5)
    (h3conn : ∀ (S : Finset V) (A B : Set V), S.card ≤ 2 →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (hnocc : ∀ (S : Finset V) (A B : Set V), S.card ≤ 3 → G.IsClique (S : Set V) →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b)
    (S : Finset V) (hScard : S.card = 3)
    (c₀ c₁ c₂ : V) (hc₀ : c₀ ∉ (S : Set V)) (hc₁ : c₁ ∉ (S : Set V)) (hc₂ : c₂ ∉ (S : Set V))
    (h01 : ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨c₀, hc₀⟩ ⟨c₁, hc₁⟩)
    (h02 : ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨c₀, hc₀⟩ ⟨c₂, hc₂⟩)
    (h12 : ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩) :
    False := by
  classical
  let C₀ := compAvoid G (S : Set V) c₀ hc₀
  let C₁ := compAvoid G (S : Set V) c₁ hc₁
  let C₂ := compAvoid G (S : Set V) c₂ hc₂
  have hC01 : Disjoint C₀ C₁ := compAvoid_disjoint_of_not_reachable hc₀ hc₁ h01
  have hC02 : Disjoint C₀ C₂ := compAvoid_disjoint_of_not_reachable hc₀ hc₂ h02
  have hC12 : Disjoint C₁ C₂ := compAvoid_disjoint_of_not_reachable hc₁ hc₂ h12
  -- Step 1: Show S is a clique in G
  have hSclique : G.IsClique (S : Set V) := by
    intro s₁ hs₁ s₂ hs₂ hs12
    by_contra hnadj
    have hs₁' : s₁ ∈ S := Finset.mem_coe.1 hs₁
    have hs₂' : s₂ ∈ S := Finset.mem_coe.1 hs₂
    let G' := G ⊔ SimpleGraph.edge s₁ s₂
    obtain ⟨X, hX, hXdisj, hXadj⟩ := hmax s₁ s₂ hs12 hnadj
    -- At most 3 bags meet S, so at least one bag is disjoint from S
    have hex_disj : ∃ i₀ : Fin 5, Disjoint (X i₀) (S : Set V) := by
      by_contra hall
      push Not at hall
      have hmeet : ∀ i : Fin 5, ∃ s ∈ S, s ∈ X i := by
        intro i
        have := hall i
        rw [Set.not_disjoint_iff] at this
        obtain ⟨s, hsX, hsS⟩ := this
        exact ⟨s, Finset.mem_coe.1 hsS, hsX⟩
      choose f hfS hfX using hmeet
      have hfinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        exact Set.disjoint_left.1 (hXdisj i j hne) (hfX i) (hij ▸ hfX j)
      have hcard : Fintype.card (Fin 5) ≤ S.card := by
        have hsub : Finset.univ.image f ⊆ S := by
          intro y hy
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
          exact hfS i
        calc Fintype.card (Fin 5) = (Finset.univ : Finset (Fin 5)).card := (Finset.card_univ).symm
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
          _ ≤ S.card := Finset.card_le_card hsub
      rw [Fintype.card_fin, hScard] at hcard
      omega
    obtain ⟨i₀, hi₀⟩ := hex_disj
    obtain ⟨w₀, hw₀⟩ := (hX i₀).1
    have hw₀S : w₀ ∉ (S : Set V) := Set.disjoint_left.1 hi₀ hw₀
    let Cstar := compAvoid G (S : Set V) w₀ hw₀S
    have hG_of_notS : ∀ {a b : V}, a ∉ (S : Set V) → G'.Adj a b → G.Adj a b := by
      intro a b ha hab
      rcases (SimpleGraph.sup_adj G _ a b).1 hab with hG | hedge
      · exact hG
      · rcases ((SimpleGraph.edge_adj s₁ s₂ a b).1 hedge).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hs₁ ha
        · exact absurd hs₂ ha
    -- Every bag disjoint from S lies inside Cstar and is connected in G
    have hdisj_in_Cstar : ∀ i : Fin 5, Disjoint (X i) (S : Set V) →
        X i ⊆ Cstar ∧ (G.induce (X i)).Connected := by
      intro i hi
      have hconnG : (G.induce (X i)).Connected := by
        obtain ⟨xi, hxi⟩ := (hX i).1
        refine connected_induce_of_root xi hxi (fun y hy => ?_)
        let f : G'.induce (X i) →g G.induce (X i) :=
          ⟨id, fun {a b} hab => hG_of_notS (Set.disjoint_left.1 hi a.2) hab⟩
        exact ((hX i).2 ⟨xi, hxi⟩ ⟨y, hy⟩).map f
      refine ⟨?_, hconnG⟩
      by_cases hii₀ : i = i₀
      · subst hii₀
        intro y hy
        have hsub : X i ⊆ (S : Set V)ᶜ := Set.disjoint_left.1 hi
        exact ⟨hsub hy, reachable_induce_mono hsub hw₀ hy (hconnG ⟨w₀, hw₀⟩ ⟨y, hy⟩)⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hXadj i₀ i (Ne.symm hii₀)
        have huvG : G.Adj u v := hG_of_notS (Set.disjoint_left.1 hi₀ hu) huv
        have huC : u ∈ Cstar := by
          have hsub0 : X i₀ ⊆ (S : Set V)ᶜ := Set.disjoint_left.1 hi₀
          have hconn0 : (G.induce (X i₀)).Connected := by
            refine connected_induce_of_root w₀ hw₀ (fun y hy => ?_)
            let f : G'.induce (X i₀) →g G.induce (X i₀) :=
              ⟨id, fun {a b} hab => hG_of_notS (Set.disjoint_left.1 hi₀ a.2) hab⟩
            exact ((hX i₀).2 ⟨w₀, hw₀⟩ ⟨y, hy⟩).map f
          exact ⟨hsub0 hu, reachable_induce_mono hsub0 hw₀ hu (hconn0 ⟨w₀, hw₀⟩ ⟨u, hu⟩)⟩
        have hvC : v ∈ Cstar := compAvoid_closed hw₀S huC (Set.disjoint_left.1 hi hv) huvG
        intro y hy
        have hsub : X i ⊆ (S : Set V)ᶜ := Set.disjoint_left.1 hi
        have hvy : (G.induce (S : Set V)ᶜ).Reachable ⟨v, hsub hv⟩ ⟨y, hsub hy⟩ :=
          reachable_induce_mono hsub hv hy (hconnG ⟨v, hv⟩ ⟨y, hy⟩)
        exact ⟨hsub hy, hvC.2.trans hvy⟩
    -- Pick two of {C0, C1, C2} disjoint from Cstar
    have hex_D : ∃ D₁ D₂ : Set V,
        D₁.Nonempty ∧ (G.induce D₁).Connected ∧
        D₂.Nonempty ∧ (G.induce D₂).Connected ∧
        Disjoint D₁ D₂ ∧
        Disjoint D₁ (Cstar ∪ (S : Set V)) ∧
        Disjoint D₂ (Cstar ∪ (S : Set V)) ∧
        (∀ s ∈ S, ∃ d ∈ D₁, G.Adj d s) ∧
        (∀ s ∈ S, ∃ d ∈ D₂, G.Adj d s) := by
      have hCdisj_of_ne : ∀ {x : V} (hx : x ∉ (S : Set V)),
          x ∉ Cstar → Disjoint (compAvoid G (S : Set V) x hx) (Cstar ∪ (S : Set V)) := by
        intro x hx hxnC
        rw [Set.disjoint_union_right]
        refine ⟨?_, compAvoid_disjoint hx⟩
        refine Set.disjoint_left.2 (fun z hzx hzC => hxnC ⟨hx, hzC.2.trans hzx.2.symm⟩)
      by_cases h0 : c₀ ∈ Cstar
      · have h1 : c₁ ∉ Cstar := fun h => h01 (h0.2.symm.trans h.2)
        have h2 : c₂ ∉ Cstar := fun h => h02 (h0.2.symm.trans h.2)
        exact ⟨C₁, C₂, ⟨c₁, mem_compAvoid_self hc₁⟩, compAvoid_connected hc₁,
          ⟨c₂, mem_compAvoid_self hc₂⟩, compAvoid_connected hc₂,
          hC12, hCdisj_of_ne hc₁ h1, hCdisj_of_ne hc₂ h2,
          fun s hs => compAvoid_adj_all_of_3conn h3conn hScard hc₁ hs,
          fun s hs => compAvoid_adj_all_of_3conn h3conn hScard hc₂ hs⟩
      · by_cases h1 : c₁ ∈ Cstar
        · have h2 : c₂ ∉ Cstar := fun h => h12 (h1.2.symm.trans h.2)
          exact ⟨C₀, C₂, ⟨c₀, mem_compAvoid_self hc₀⟩, compAvoid_connected hc₀,
            ⟨c₂, mem_compAvoid_self hc₂⟩, compAvoid_connected hc₂,
            hC02, hCdisj_of_ne hc₀ h0, hCdisj_of_ne hc₂ h2,
            fun s hs => compAvoid_adj_all_of_3conn h3conn hScard hc₀ hs,
            fun s hs => compAvoid_adj_all_of_3conn h3conn hScard hc₂ hs⟩
        · exact ⟨C₀, C₁, ⟨c₀, mem_compAvoid_self hc₀⟩, compAvoid_connected hc₀,
            ⟨c₁, mem_compAvoid_self hc₁⟩, compAvoid_connected hc₁,
            hC01, hCdisj_of_ne hc₀ h0, hCdisj_of_ne hc₁ h1,
            fun s hs => compAvoid_adj_all_of_3conn h3conn hScard hc₀ hs,
            fun s hs => compAvoid_adj_all_of_3conn h3conn hScard hc₁ hs⟩
    obtain ⟨D₁, D₂, hD₁ne, hD₁conn, hD₂ne, hD₂conn, hD12, hD₁disj, hD₂disj, hD₁adj, hD₂adj⟩ := hex_D
    let Z : Fin 5 → Set V := fun i => X i ∩ (Cstar ∪ (S : Set V))
    -- Helper: if X i meets S in a single element s, then Z i is connected in G
    have hZ_conn_singleton : ∀ (i : Fin 5) (s : V), s ∈ X i → s ∈ S →
        (∀ t ∈ X i, t ∈ S → t = s) → (G.induce (Z i)).Connected := by
      intro i s hsX hsS huniq
      refine connected_induce_of_root s ⟨hsX, Or.inr hsS⟩ (fun x hx => ?_)
      rcases hx.2 with hxC | hxS
      · obtain ⟨t, htX, htS, hreach⟩ := reachable_to_S_in_comp hs₁ hs₂
          (compAvoid_disjoint hw₀S) (fun y hy z hz hyz => compAvoid_closed hw₀S hy hz hyz)
          (hX i).2 hsX hsS hx.1 hxC
        have hts : t = s := huniq t htX (Finset.mem_coe.1 htS)
        subst hts
        exact hreach.symm
      · have hxs : x = s := huniq x hx.1 (Finset.mem_coe.1 hxS)
        subst hxs
        exact Reachable.refl _
    -- Helper: if X i meets S and D is connected, disjoint from Cstar ∪ S, and adj to all of S, then Z i ∪ D is connected
    have hZD_conn : ∀ (i : Fin 5) (D : Set V),
        D.Nonempty → (G.induce D).Connected → (∀ s ∈ S, ∃ d ∈ D, G.Adj d s) →
        (∃ s ∈ X i, s ∈ S) → (G.induce (Z i ∪ D)).Connected := by
      intro i D hDne hDconn hDadj ⟨s0, hs0X, hs0S⟩
      obtain ⟨d0, hd0⟩ := hDne
      refine connected_induce_of_root d0 (Or.inr hd0) (fun x hx => ?_)
      rcases hx with hxZ | hxD
      · rcases hxZ.2 with hxC | hxS
        · obtain ⟨t, htX, htS, hreach⟩ := reachable_to_S_in_comp hs₁ hs₂
            (compAvoid_disjoint hw₀S) (fun y hy z hz hyz => compAvoid_closed hw₀S hy hz hyz)
            (hX i).2 hs0X hs0S hxZ.1 hxC
          obtain ⟨dt, hdtD, hdt_adj⟩ := hDadj t (Finset.mem_coe.1 htS)
          have h1 := reachable_induce_mono (Set.subset_union_right (s := Z i)) hd0 hdtD (hDconn ⟨d0, hd0⟩ ⟨dt, hdtD⟩)
          have h2 : (G.induce (Z i ∪ D)).Adj ⟨dt, Or.inr hdtD⟩ ⟨t, Or.inl ⟨htX, Or.inr htS⟩⟩ := hdt_adj
          have h3 := reachable_induce_mono (Set.subset_union_left (t := D))
            (hu := (⟨hxZ.1, Or.inl hxC⟩ : x ∈ Z i)) (hv := (⟨htX, Or.inr htS⟩ : t ∈ Z i)) hreach
          exact (h1.trans h2.reachable).trans h3.symm
        · obtain ⟨dx, hdxD, hdx_adj⟩ := hDadj x (Finset.mem_coe.1 hxS)
          have h1 := reachable_induce_mono (Set.subset_union_right (s := Z i)) hd0 hdxD (hDconn ⟨d0, hd0⟩ ⟨dx, hdxD⟩)
          have h2 : (G.induce (Z i ∪ D)).Adj ⟨dx, Or.inr hdxD⟩ ⟨x, Or.inl hxZ⟩ := hdx_adj
          exact h1.trans h2.reachable
      · exact reachable_induce_mono (Set.subset_union_right (s := Z i)) hd0 hxD (hDconn ⟨d0, hd0⟩ ⟨x, hxD⟩)
    -- Helper: if an edge (u, v) in G' between X i and X j fails to give a G-edge between Z i and Z j,
    -- then BOTH X i and X j must meet S
    have hbad_edge_meets_S : ∀ {i j : Fin 5} {u v : V},
        u ∈ X i → v ∈ X j → G'.Adj u v →
        (¬ (u ∈ Z i ∧ v ∈ Z j ∧ G.Adj u v)) →
        (∃ s ∈ X i, s ∈ S) ∧ (∃ t ∈ X j, t ∈ S) := by
      intro i j u v hu hv huv hbad
      have hboth : (∃ s ∈ X i, s ∈ S) ∧ (∃ t ∈ X j, t ∈ S) := by
        constructor
        · by_contra hno
          push Not at hno
          have hdisj_i : Disjoint (X i) (S : Set V) :=
            Set.disjoint_left.2 (fun a ha haS => hno a ha (Finset.mem_coe.1 haS))
          have huC : u ∈ Cstar := (hdisj_in_Cstar i hdisj_i).1 hu
          have huvG : G.Adj u v := hG_of_notS (Set.disjoint_left.1 hdisj_i hu) huv
          have hvZ : v ∈ Z j := by
            by_cases hvS : v ∈ (S : Set V)
            · exact ⟨hv, Or.inr hvS⟩
            · exact ⟨hv, Or.inl (compAvoid_closed hw₀S huC hvS huvG)⟩
          exact hbad ⟨⟨hu, Or.inl huC⟩, hvZ, huvG⟩
        · by_contra hno
          push Not at hno
          have hdisj_j : Disjoint (X j) (S : Set V) :=
            Set.disjoint_left.2 (fun a ha haS => hno a ha (Finset.mem_coe.1 haS))
          have hvC : v ∈ Cstar := (hdisj_in_Cstar j hdisj_j).1 hv
          have hvuG : G.Adj v u := hG_of_notS (Set.disjoint_left.1 hdisj_j hv) huv.symm
          have huZ : u ∈ Z i := by
            by_cases huS : u ∈ (S : Set V)
            · exact ⟨hu, Or.inr huS⟩
            · exact ⟨hu, Or.inl (compAvoid_closed hw₀S hvC huS hvuG)⟩
          exact hbad ⟨huZ, ⟨hv, Or.inl hvC⟩, hvuG.symm⟩
      exact hboth
    -- Split into Case A (some bag meets S in >= 2 vertices) vs Case B (every bag meets S in <= 1 vertex)
    by_cases hcaseA : ∃ k₀ : Fin 5, ∃ a b : V, a ≠ b ∧ a ∈ X k₀ ∧ a ∈ S ∧ b ∈ X k₀ ∧ b ∈ S
    · obtain ⟨k₀, a, b, hab, haX, haS, hbX, hbS⟩ := hcaseA
      -- Every other bag meets S in at most 1 vertex, and at most one other bag meets S at all
      have hother_uniq : ∀ k : Fin 5, k ≠ k₀ → ∀ t₁ ∈ X k, t₁ ∈ S → ∀ t₂ ∈ X k, t₂ ∈ S → t₁ = t₂ := by
        intro k hkk₀ t₁ ht₁X ht₁S t₂ ht₂X ht₂S
        by_contra h12'
        have hsub : ({a, b, t₁, t₂} : Finset V) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hat1 : a ≠ t₁ := fun h => Set.disjoint_left.1 (hXdisj k₀ k hkk₀.symm) haX (h ▸ ht₁X)
        have hat2 : a ≠ t₂ := fun h => Set.disjoint_left.1 (hXdisj k₀ k hkk₀.symm) haX (h ▸ ht₂X)
        have hbt1 : b ≠ t₁ := fun h => Set.disjoint_left.1 (hXdisj k₀ k hkk₀.symm) hbX (h ▸ ht₁X)
        have hbt2 : b ≠ t₂ := fun h => Set.disjoint_left.1 (hXdisj k₀ k hkk₀.symm) hbX (h ▸ ht₂X)
        have h4 : ({a, b, t₁, t₂} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hab, hat1, hat2, hbt1, hbt2, h12']
        have hle := Finset.card_le_card hsub
        rw [h4, hScard] at hle
        omega
      have htwo_other : ∀ i j : Fin 5, i ≠ j → i ≠ k₀ → j ≠ k₀ →
          (∃ s ∈ X i, s ∈ S) → (∃ t ∈ X j, t ∈ S) → False := by
        intro i j hij hik₀ hjk₀ ⟨ti, htiX, htiS⟩ ⟨tj, htjX, htjS⟩
        have hsub : ({a, b, ti, tj} : Finset V) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hati : a ≠ ti := fun h => Set.disjoint_left.1 (hXdisj k₀ i hik₀.symm) haX (h ▸ htiX)
        have hatj : a ≠ tj := fun h => Set.disjoint_left.1 (hXdisj k₀ j hjk₀.symm) haX (h ▸ htjX)
        have hbti : b ≠ ti := fun h => Set.disjoint_left.1 (hXdisj k₀ i hik₀.symm) hbX (h ▸ htiX)
        have hbtj : b ≠ tj := fun h => Set.disjoint_left.1 (hXdisj k₀ j hjk₀.symm) hbX (h ▸ htjX)
        have htitj : ti ≠ tj := fun h => Set.disjoint_left.1 (hXdisj i j hij) htiX (h ▸ htjX)
        have h4 : ({a, b, ti, tj} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hab, hati, hatj, hbti, hbtj, htitj]
        have hle := Finset.card_le_card hsub
        rw [h4, hScard] at hle
        omega
      let Y : Fin 5 → Set V := fun k => if k = k₀ then Z k ∪ D₁ else Z k
      apply hno5
      refine ⟨Y, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k = k₀
        · subst hk
          have hYk : Y k = Z k ∪ D₁ := by simp [Y]
          rw [hYk]
          exact ⟨⟨a, Or.inl ⟨haX, Or.inr haS⟩⟩, hZD_conn k D₁ hD₁ne hD₁conn hD₁adj ⟨a, haX, haS⟩⟩
        · have hYk : Y k = Z k := by simp [Y, hk]
          rw [hYk]
          by_cases hmeet : ∃ s ∈ X k, s ∈ S
          · obtain ⟨s, hsX, hsS⟩ := hmeet
            exact ⟨⟨s, hsX, Or.inr hsS⟩, hZ_conn_singleton k s hsX hsS (fun t htX htS => hother_uniq k hk t htX htS s hsX hsS)⟩
          · push Not at hmeet
            have hdisj : Disjoint (X k) (S : Set V) :=
              Set.disjoint_left.2 (fun z hz hzS => hmeet z hz (Finset.mem_coe.1 hzS))
            have hZeq : Z k = X k := by
              ext z
              exact ⟨fun h => h.1, fun h => ⟨h, Or.inl ((hdisj_in_Cstar k hdisj).1 h)⟩⟩
            rw [hZeq]
            exact ⟨(hX k).1, (hdisj_in_Cstar k hdisj).2⟩
      · intro i j hij
        refine Set.disjoint_left.2 (fun z hzi hzj => ?_)
        by_cases hi : i = k₀ <;> by_cases hj : j = k₀
        · exact hij (hi.trans hj.symm)
        · have hYi : Y i = Z i ∪ D₁ := by simp [Y, hi]
          have hYj : Y j = Z j := by simp [Y, hj]
          rw [hYi] at hzi; rw [hYj] at hzj
          rcases hzi with hzZ | hzD
          · exact Set.disjoint_left.1 (hXdisj i j hij) hzZ.1 hzj.1
          · exact Set.disjoint_left.1 hD₁disj hzD hzj.2
        · have hYi : Y i = Z i := by simp [Y, hi]
          have hYj : Y j = Z j ∪ D₁ := by simp [Y, hj]
          rw [hYi] at hzi; rw [hYj] at hzj
          rcases hzj with hzZ | hzD
          · exact Set.disjoint_left.1 (hXdisj i j hij) hzi.1 hzZ.1
          · exact Set.disjoint_left.1 hD₁disj hzD hzi.2
        · have hYi : Y i = Z i := by simp [Y, hi]
          have hYj : Y j = Z j := by simp [Y, hj]
          rw [hYi] at hzi; rw [hYj] at hzj
          exact Set.disjoint_left.1 (hXdisj i j hij) hzi.1 hzj.1
      · intro i j hij
        obtain ⟨u, hu, v, hv, huv⟩ := hXadj i j hij
        by_cases hgood : u ∈ Z i ∧ v ∈ Z j ∧ G.Adj u v
        · refine ⟨u, ?_, v, ?_, hgood.2.2⟩
          · by_cases hi : i = k₀
            · have hYi : Y i = Z i ∪ D₁ := by simp [Y, hi]
              rw [hYi]; exact Or.inl hgood.1
            · have hYi : Y i = Z i := by simp [Y, hi]
              rw [hYi]; exact hgood.1
          · by_cases hj : j = k₀
            · have hYj : Y j = Z j ∪ D₁ := by simp [Y, hj]
              rw [hYj]; exact Or.inl hgood.2.1
            · have hYj : Y j = Z j := by simp [Y, hj]
              rw [hYj]; exact hgood.2.1
        · obtain ⟨hmi, hmj⟩ := hbad_edge_meets_S hu hv huv hgood
          by_cases hi : i = k₀
          · subst hi
            obtain ⟨t, htX, htS⟩ := hmj
            obtain ⟨d, hdD, hdt⟩ := hD₁adj t htS
            exact ⟨d, by simp [Y, hdD], t, by simp [Y, hij.symm, Z, htX, htS], hdt⟩
          · by_cases hj : j = k₀
            · subst hj
              obtain ⟨t, htX, htS⟩ := hmi
              obtain ⟨d, hdD, hdt⟩ := hD₁adj t htS
              exact ⟨t, by simp [Y, hij, Z, htX, htS], d, by simp [Y, hdD], hdt.symm⟩
            · exact absurd hmj (fun h => htwo_other i j hij hi hj hmi h)
    · -- Case B: every bag meets S in at most 1 vertex
      push Not at hcaseA
      have huniq : ∀ k : Fin 5, ∀ a ∈ X k, a ∈ S → ∀ b ∈ X k, b ∈ S → a = b := by
        intro k a haX haS b hbX hbS
        by_contra hne
        exact hcaseA k a b hne haX haS hbX hbS
      let Y : Fin 5 → Set V := fun k =>
        if s₁ ∈ X k then Z k ∪ D₁ else if s₂ ∈ X k then Z k ∪ D₂ else Z k
      apply hno5
      refine ⟨Y, ?_, ?_, ?_⟩
      · intro k
        by_cases h1 : s₁ ∈ X k
        · have hYk : Y k = Z k ∪ D₁ := by simp [Y, h1]
          rw [hYk]
          exact ⟨⟨s₁, Or.inl ⟨h1, Or.inr hs₁⟩⟩, hZD_conn k D₁ hD₁ne hD₁conn hD₁adj ⟨s₁, h1, hs₁'⟩⟩
        · by_cases h2 : s₂ ∈ X k
          · have hYk : Y k = Z k ∪ D₂ := by simp [Y, h1, h2]
            rw [hYk]
            exact ⟨⟨s₂, Or.inl ⟨h2, Or.inr hs₂⟩⟩, hZD_conn k D₂ hD₂ne hD₂conn hD₂adj ⟨s₂, h2, hs₂'⟩⟩
          · have hYk : Y k = Z k := by simp [Y, h1, h2]
            rw [hYk]
            by_cases hmeet : ∃ s ∈ X k, s ∈ S
            · obtain ⟨s, hsX, hsS⟩ := hmeet
              exact ⟨⟨s, hsX, Or.inr hsS⟩, hZ_conn_singleton k s hsX hsS (fun t htX htS => huniq k t htX htS s hsX hsS)⟩
            · push Not at hmeet
              have hdisj : Disjoint (X k) (S : Set V) :=
                Set.disjoint_left.2 (fun z hz hzS => hmeet z hz (Finset.mem_coe.1 hzS))
              have hZeq : Z k = X k := by
                ext z
                exact ⟨fun h => h.1, fun h => ⟨h, Or.inl ((hdisj_in_Cstar k hdisj).1 h)⟩⟩
              rw [hZeq]
              exact ⟨(hX k).1, (hdisj_in_Cstar k hdisj).2⟩
      · intro i j hij
        have hnot1 : ¬ (s₁ ∈ X i ∧ s₁ ∈ X j) := fun h => Set.disjoint_left.1 (hXdisj i j hij) h.1 h.2
        have hnot2 : ¬ (s₂ ∈ X i ∧ s₂ ∈ X j) := fun h => Set.disjoint_left.1 (hXdisj i j hij) h.1 h.2
        refine Set.disjoint_left.2 (fun z hzi hzj => ?_)
        have hsubY : ∀ k, Y k ⊆ Z k ∪ D₁ ∪ D₂ := by
          intro k w hw
          by_cases h1 : s₁ ∈ X k
          · simp only [Y, h1, ↓reduceIte] at hw; rcases hw with h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h)
          · by_cases h2 : s₂ ∈ X k
            · simp only [Y, h1, h2, ↓reduceIte] at hw; rcases hw with h | h; exact Or.inl (Or.inl h); exact Or.inr h
            · simp only [Y, h1, h2, ↓reduceIte] at hw; exact Or.inl (Or.inl hw)
        -- Split by membership in Z, D1, D2
        have hcases : ∀ k w, w ∈ Y k → w ∈ Z k ∨ (s₁ ∈ X k ∧ w ∈ D₁) ∨ (s₂ ∈ X k ∧ w ∈ D₂) := by
          intro k w hw
          by_cases h1 : s₁ ∈ X k
          · simp only [Y, h1, ↓reduceIte] at hw
            rcases hw with h | h; exact Or.inl h; exact Or.inr (Or.inl ⟨h1, h⟩)
          · by_cases h2 : s₂ ∈ X k
            · simp only [Y, h1, h2, ↓reduceIte] at hw
              rcases hw with h | h; exact Or.inl h; exact Or.inr (Or.inr ⟨h2, h⟩)
            · simp only [Y, h1, h2, ↓reduceIte] at hw; exact Or.inl hw
        rcases hcases i z hzi with hziZ | ⟨hi1, hziD1⟩ | ⟨hi2, hziD2⟩ <;>
        rcases hcases j z hzj with hzjZ | ⟨hj1, hzjD1⟩ | ⟨hj2, hzjD2⟩
        · exact Set.disjoint_left.1 (hXdisj i j hij) hziZ.1 hzjZ.1
        · exact Set.disjoint_left.1 hD₁disj hzjD1 hziZ.2
        · exact Set.disjoint_left.1 hD₂disj hzjD2 hziZ.2
        · exact Set.disjoint_left.1 hD₁disj hziD1 hzjZ.2
        · exact hnot1 ⟨hi1, hj1⟩
        · exact Set.disjoint_left.1 hD12 hziD1 hzjD2
        · exact Set.disjoint_left.1 hD₂disj hziD2 hzjZ.2
        · exact Set.disjoint_left.1 hD12 hzjD1 hziD2
        · exact hnot2 ⟨hi2, hj2⟩
      · intro i j hij
        obtain ⟨u, hu, v, hv, huv⟩ := hXadj i j hij
        have hZ_sub_Y : ∀ k, Z k ⊆ Y k := by
          intro k z hz
          by_cases h1 : s₁ ∈ X k
          · simp [Y, h1, hz]
          · by_cases h2 : s₂ ∈ X k <;> simp [Y, h1, h2, hz]
        by_cases hgood : u ∈ Z i ∧ v ∈ Z j ∧ G.Adj u v
        · exact ⟨u, hZ_sub_Y i hgood.1, v, hZ_sub_Y j hgood.2.1, hgood.2.2⟩
        · obtain ⟨⟨ti, htiX, htiS⟩, ⟨tj, htjX, htjS⟩⟩ := hbad_edge_meets_S hu hv huv hgood
          have htitj : ti ≠ tj := fun h => Set.disjoint_left.1 (hXdisj i j hij) htiX (h ▸ htjX)
          -- Among the 3 elements of S, the 2 distinct elements ti, tj must hit s1 or s2!
          have hhit : ti = s₁ ∨ tj = s₁ ∨ ti = s₂ ∨ tj = s₂ := by
            by_contra hno
            push Not at hno
            have hsub : ({s₁, s₂, ti, tj} : Finset V) ⊆ S := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl <;> assumption
            have h4 : ({s₁, s₂, ti, tj} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton] <;>
                simp [hs12, htitj, hno.1.symm, hno.2.1.symm, hno.2.2.1.symm, hno.2.2.2.symm]
            have hle := Finset.card_le_card hsub
            rw [h4, hScard] at hle
            omega
          rcases hhit with hti1 | htj1 | hti2 | htj2
          · subst hti1
            obtain ⟨d, hdD, hdt⟩ := hD₁adj tj htjS
            exact ⟨d, by simp [Y, htiX, hdD], tj, hZ_sub_Y j ⟨htjX, Or.inr htjS⟩, hdt⟩
          · subst htj1
            obtain ⟨d, hdD, hdt⟩ := hD₁adj ti htiS
            exact ⟨ti, hZ_sub_Y i ⟨htiX, Or.inr htiS⟩, d, by simp [Y, htjX, hdD], hdt.symm⟩
          · have hns1 : s₁ ∉ X i := fun h => hs12 (huniq i s₁ h hs₁' s₂ (hti2 ▸ htiX) hs₂')
            obtain ⟨d, hdD, hdt⟩ := hD₂adj tj htjS
            exact ⟨d, by simp [Y, hns1, hti2 ▸ htiX, hdD], tj, hZ_sub_Y j ⟨htjX, Or.inr htjS⟩, hdt⟩
          · have hns1 : s₁ ∉ X j := fun h => hs12 (huniq j s₁ h hs₁' s₂ (htj2 ▸ htjX) hs₂')
            obtain ⟨d, hdD, hdt⟩ := hD₂adj ti htiS
            exact ⟨ti, hZ_sub_Y i ⟨htiX, Or.inr htiS⟩, d, by simp [Y, hns1, htj2 ▸ htjX, hdD], hdt.symm⟩
  -- Step 2: Now S is a 3-clique separating C0 from (C0 ∪ S)ᶜ (which contains c1)!
  let A : Set V := C₀
  let B : Set V := (C₀ ∪ (S : Set V))ᶜ
  have hAne : A.Nonempty := ⟨c₀, mem_compAvoid_self hc₀⟩
  have hBne : B.Nonempty := ⟨c₁, fun h => by
    rcases h with hc1C0 | hc1S
    · exact h01 hc1C0.2
    · exact hc₁ hc1S⟩
  have hAB : Disjoint A B := Set.disjoint_left.2 (fun z hzA hzB => hzB (Or.inl hzA))
  have hAS : Disjoint A (S : Set V) := compAvoid_disjoint hc₀
  have hBS : Disjoint B (S : Set V) := Set.disjoint_left.2 (fun z hzB hzS => hzB (Or.inr hzS))
  have hcov : ∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S := by
    intro v
    by_cases hvA : v ∈ A
    · exact Or.inl hvA
    · by_cases hvS : v ∈ (S : Set V)
      · exact Or.inr (Or.inr (Finset.mem_coe.1 hvS))
      · exact Or.inr (Or.inl (fun h => h.elim hvA hvS))
  obtain ⟨a, haA, b, hbB, hab⟩ := hnocc S A B (le_of_eq hScard) hSclique hAne hBne hAB hAS hBS hcov
  have hbS : b ∉ (S : Set V) := fun h => hbB (Or.inr h)
  exact hbB (Or.inl (compAvoid_closed hc₀ haA hbS hab))

/-! Pillar 2: Exclusion of V8 Subdivisions -/

def v8AdjBool (i j : Fin 8) : Bool :=
  let d := (i.val + 8 - j.val) % 8
  d == 1 || d == 7 || d == 4

def v8Graph : SimpleGraph (Fin 8) where
  Adj i j := v8AdjBool i j = true
  symm := ⟨fun a b h => by revert a b h; decide⟩
  loopless := ⟨fun a h => by revert a h; decide⟩

instance : DecidableRel v8Graph.Adj := fun i j => inferInstanceAs (Decidable (v8AdjBool i j = true))

lemma v8Graph_triangleFree : ∀ a b c : Fin 8,
    v8Graph.Adj a b → v8Graph.Adj b c → ¬ v8Graph.Adj a c := by decide

lemma v8Graph_deg_le_3 : ∀ i : Fin 8,
    (Finset.univ.filter (fun j => v8Graph.Adj i j)).card ≤ 3 := by decide

lemma v8Graph_shift_adj : ∀ a i j : Fin 8,
    v8Graph.Adj (a + i) (a + j) ↔ v8Graph.Adj i j := by decide

lemma v8Graph_nonadj_diff : ∀ a b : Fin 8, a ≠ b → ¬ v8Graph.Adj a b →
    b = a + 2 ∨ a = b + 2 ∨ b = a + 3 ∨ a = b + 3 := by decide

lemma v8Graph_two_edges_nonadj : ∀ i₁ j₁ i₂ j₂ : Fin 8,
    v8Graph.Adj i₁ j₁ → v8Graph.Adj i₂ j₂ →
    ¬ ((i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)) →
    (i₁ ≠ i₂ ∧ ¬ v8Graph.Adj i₁ i₂) ∨
    (i₁ ≠ j₂ ∧ ¬ v8Graph.Adj i₁ j₂) ∨
    (j₁ ≠ i₂ ∧ ¬ v8Graph.Adj j₁ i₂) ∨
    (j₁ ≠ j₂ ∧ ¬ v8Graph.Adj j₁ j₂) := by decide

lemma hasCompleteMinor5_of_v8_bags_plus_edge {V : Type} {G : SimpleGraph V}
    (X : Fin 8 → Set V)
    (hX : ∀ i, (X i).Nonempty ∧ (G.induce (X i)).Connected)
    (hXdisj : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hXadj : ∀ i j, v8Graph.Adj i j → ∃ u ∈ X i, ∃ v ∈ X j, G.Adj u v)
    (a b : Fin 8) (hab : a ≠ b) (hnadj : ¬ v8Graph.Adj a b)
    (hnew : ∃ u ∈ X a, ∃ v ∈ X b, G.Adj u v) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
  have hmerge_conn : ∀ i j : Fin 8, v8Graph.Adj i j → (G.induce (X i ∪ X j)).Connected := by
    intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hXadj i j hij
    exact connected_induce_union_of_adj (hX i).2 (hX j).2 hu hv huv
  have hadj_shift : ∀ (c i j : Fin 8), v8Graph.Adj i j →
      ∃ u ∈ X (c + i), ∃ v ∈ X (c + j), G.Adj u v :=
    fun c i j hij => hXadj (c + i) (c + j) ((v8Graph_shift_adj c i j).2 hij)
  have hcase2 : ∀ c : Fin 8, (∃ u ∈ X c, ∃ v ∈ X (c + 2), G.Adj u v) →
      OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
    intro c hc
    let B : Fin 5 → Set V := fun k =>
      match k with
      | ⟨0, _⟩ => X (c + 0)
      | ⟨1, _⟩ => X (c + 2)
      | ⟨2, _⟩ => X (c + 1) ∪ X (c + 5)
      | ⟨3, _⟩ => X (c + 4) ∪ X (c + 3)
      | ⟨4, _⟩ => X (c + 7) ∪ X (c + 6)
    have hdisj_sh : ∀ i j : Fin 8, i ≠ j → Disjoint (X (c + i)) (X (c + j)) :=
      fun i j hij => hXdisj (c + i) (c + j) (fun h => hij (add_left_cancel h))
    refine ⟨B, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact hX (c + 0)
      · exact hX (c + 2)
      · exact ⟨(hX (c + 1)).1.mono Set.subset_union_left,
          hmerge_conn (c + 1) (c + 5) ((v8Graph_shift_adj c 1 5).2 (by decide))⟩
      · exact ⟨(hX (c + 4)).1.mono Set.subset_union_left,
          hmerge_conn (c + 4) (c + 3) ((v8Graph_shift_adj c 4 3).2 (by decide))⟩
      · exact ⟨(hX (c + 7)).1.mono Set.subset_union_left,
          hmerge_conn (c + 7) (c + 6) ((v8Graph_shift_adj c 7 6).2 (by decide))⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [B, Set.disjoint_union_left, Set.disjoint_union_right]
      all_goals first
        | exact absurd rfl hij
        | exact hdisj_sh _ _ (by decide)
        | exact ⟨hdisj_sh _ _ (by decide), hdisj_sh _ _ (by decide)⟩
        | exact ⟨⟨hdisj_sh _ _ (by decide), hdisj_sh _ _ (by decide)⟩,
            ⟨hdisj_sh _ _ (by decide), hdisj_sh _ _ (by decide)⟩⟩
    · intro i j hij
      have h02 : ∃ u ∈ X (c + 0), ∃ v ∈ X (c + 2), G.Adj u v := by simpa using hc
      have h20 : ∃ u ∈ X (c + 2), ∃ v ∈ X (c + 0), G.Adj u v := by
        obtain ⟨u, hu, v, hv, huv⟩ := h02; exact ⟨v, hv, u, hu, huv.symm⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h02
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 0 1 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 0 4 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 0 7 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · exact h20
      · exact absurd rfl hij
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 2 1 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 2 3 (by decide)
        exact ⟨u, hu, v, Or.inr hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 2 6 (by decide)
        exact ⟨u, hu, v, Or.inr hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 1 0 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 1 2 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · exact absurd rfl hij
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 5 4 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 5 6 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inr hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 4 0 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 3 2 (by decide)
        exact ⟨u, Or.inr hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 4 5 (by decide)
        exact ⟨u, Or.inl hu, v, Or.inr hv, huv⟩
      · exact absurd rfl hij
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 3 7 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 7 0 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 6 2 (by decide)
        exact ⟨u, Or.inr hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 6 5 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inr hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 7 3 (by decide)
        exact ⟨u, Or.inl hu, v, Or.inr hv, huv⟩
      · exact absurd rfl hij
  have hcase3 : ∀ c : Fin 8, (∃ u ∈ X c, ∃ v ∈ X (c + 3), G.Adj u v) →
      OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
    intro c hc
    let B : Fin 5 → Set V := fun k =>
      match k with
      | ⟨0, _⟩ => X (c + 0)
      | ⟨1, _⟩ => X (c + 3)
      | ⟨2, _⟩ => X (c + 4) ∪ X (c + 5)
      | ⟨3, _⟩ => X (c + 7) ∪ X (c + 6)
      | ⟨4, _⟩ => X (c + 1) ∪ X (c + 2)
    have hdisj_sh : ∀ i j : Fin 8, i ≠ j → Disjoint (X (c + i)) (X (c + j)) :=
      fun i j hij => hXdisj (c + i) (c + j) (fun h => hij (add_left_cancel h))
    refine ⟨B, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact hX (c + 0)
      · exact hX (c + 3)
      · exact ⟨(hX (c + 4)).1.mono Set.subset_union_left,
          hmerge_conn (c + 4) (c + 5) ((v8Graph_shift_adj c 4 5).2 (by decide))⟩
      · exact ⟨(hX (c + 7)).1.mono Set.subset_union_left,
          hmerge_conn (c + 7) (c + 6) ((v8Graph_shift_adj c 7 6).2 (by decide))⟩
      · exact ⟨(hX (c + 1)).1.mono Set.subset_union_left,
          hmerge_conn (c + 1) (c + 2) ((v8Graph_shift_adj c 1 2).2 (by decide))⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [B, Set.disjoint_union_left, Set.disjoint_union_right]
      all_goals first
        | exact absurd rfl hij
        | exact hdisj_sh _ _ (by decide)
        | exact ⟨hdisj_sh _ _ (by decide), hdisj_sh _ _ (by decide)⟩
        | exact ⟨⟨hdisj_sh _ _ (by decide), hdisj_sh _ _ (by decide)⟩,
            ⟨hdisj_sh _ _ (by decide), hdisj_sh _ _ (by decide)⟩⟩
    · intro i j hij
      have h03 : ∃ u ∈ X (c + 0), ∃ v ∈ X (c + 3), G.Adj u v := by simpa using hc
      have h30 : ∃ u ∈ X (c + 3), ∃ v ∈ X (c + 0), G.Adj u v := by
        obtain ⟨u, hu, v, hv, huv⟩ := h03; exact ⟨v, hv, u, hu, huv.symm⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h03
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 0 4 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 0 7 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 0 1 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · exact h30
      · exact absurd rfl hij
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 3 4 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 3 7 (by decide)
        exact ⟨u, hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 3 2 (by decide)
        exact ⟨u, hu, v, Or.inr hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 4 0 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 4 3 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · exact absurd rfl hij
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 5 6 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inr hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 5 1 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inl hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 7 0 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 7 3 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 6 5 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inr hv, huv⟩
      · exact absurd rfl hij
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 6 2 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inr hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 1 0 (by decide)
        exact ⟨u, Or.inl hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 2 3 (by decide)
        exact ⟨u, Or.inr hu, v, hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 1 5 (by decide)
        exact ⟨u, Or.inl hu, v, Or.inr hv, huv⟩
      · obtain ⟨u, hu, v, hv, huv⟩ := hadj_shift c 2 6 (by decide)
        exact ⟨u, Or.inr hu, v, Or.inr hv, huv⟩
      · exact absurd rfl hij
  rcases v8Graph_nonadj_diff a b hab hnadj with rfl | rfl | rfl | rfl
  · exact hcase2 a hnew
  · obtain ⟨u, hu, v, hv, huv⟩ := hnew
    exact hcase2 b ⟨v, hv, u, hu, huv.symm⟩
  · exact hcase3 a hnew
  · obtain ⟨u, hu, v, hv, huv⟩ := hnew
    exact hcase3 b ⟨v, hv, u, hu, huv.symm⟩

structure V8Subdivision {V : Type} (G : SimpleGraph V) where
  vert : Fin 8 → V
  vert_inj : Function.Injective vert
  path : ∀ i j : Fin 8, v8Graph.Adj i j → List V
  path_valid : ∀ i j (h : v8Graph.Adj i j), IsSimplePath G (path i j h) (vert i) (vert j)
  path_symm : ∀ i j (h : v8Graph.Adj i j), path j i h.symm = (path i j h).reverse
  intern_disj_vert : ∀ i j (h : v8Graph.Adj i j) k, vert k ∈ path i j h → k = i ∨ k = j
  intern_disj_path : ∀ i₁ j₁ (h₁ : v8Graph.Adj i₁ j₁) i₂ j₂ (h₂ : v8Graph.Adj i₂ j₂) x,
    x ∈ path i₁ j₁ h₁ → x ∈ path i₂ j₂ h₂ →
    (∀ k, x ≠ vert k) → (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)

def V8Subdivision.verts {V : Type} {G : SimpleGraph V} (H : V8Subdivision G) : Set V :=
  {x | ∃ i j h, x ∈ H.path i j h}

lemma V8Subdivision.vert_mem_verts {V : Type} {G : SimpleGraph V} (H : V8Subdivision G) (k : Fin 8) :
    H.vert k ∈ H.verts := by
  have hex : ∃ j : Fin 8, v8Graph.Adj k j := by fin_cases k <;> decide
  obtain ⟨j, hj⟩ := hex
  exact ⟨k, j, hj, (H.path_valid k j hj).head_mem⟩

lemma v8Subdiv_bags_with_splits {V : Type} {G : SimpleGraph V} (H : V8Subdivision G)
    (L : ∀ i j : Fin 8, v8Graph.Adj i j → Set V)
    (hLsub : ∀ i j h, L i j h ⊆ {z | z ∈ H.path i j h})
    (hLvert : ∀ i j h, H.vert i ∈ L i j h)
    (hLconn : ∀ i j h, (G.induce (L i j h)).Connected)
    (hLdisj : ∀ i j h, Disjoint (L i j h) (L j i h.symm))
    (hLadj : ∀ i j h, ∃ u ∈ L i j h, ∃ v ∈ L j i h.symm, G.Adj u v)
    (a b : Fin 8) (hab : a ≠ b) (hnadj : ¬ v8Graph.Adj a b)
    (u v : V) (hu : u = H.vert a ∨ ∃ j h, u ∈ L a j h)
    (hv : v = H.vert b ∨ ∃ j h, v ∈ L b j h)
    (Q : List V) (hQ : IsSimplePath G Q u v)
    (hQint : ∀ z ∈ Q, z ≠ u → z ≠ v → z ∉ H.verts) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
  classical
  let X0 : Fin 8 → Set V := fun k => {H.vert k} ∪ ⋃ (j : Fin 8) (h : v8Graph.Adj k j), L k j h
  have hX0_sub : ∀ k, X0 k ⊆ H.verts := by
    intro k z hz
    rcases hz with rfl | hzU
    · exact H.vert_mem_verts k
    · simp only [Set.mem_iUnion] at hzU
      obtain ⟨j, hj, hzL⟩ := hzU
      exact ⟨k, j, hj, hLsub k j hj hzL⟩
  have hX0_conn : ∀ k, (G.induce (X0 k)).Connected := by
    intro k
    refine connected_induce_of_root (H.vert k) (Or.inl rfl) (fun z hz => ?_)
    rcases hz with rfl | hzU
    · exact Reachable.refl _
    · simp only [Set.mem_iUnion] at hzU
      obtain ⟨j, hj, hzL⟩ := hzU
      have hsub : L k j hj ⊆ X0 k := fun w hw => Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, hw⟩⟩)
      exact reachable_induce_mono hsub (hLvert k j hj) hzL
        ((hLconn k j hj) ⟨H.vert k, hLvert k j hj⟩ ⟨z, hzL⟩)
  have hL_no_other_vert : ∀ i j h k, H.vert k ∈ L i j h → k = i := by
    intro i j h k hk
    rcases H.intern_disj_vert i j h k (hLsub i j h hk) with hki | hkj
    · exact hki
    · subst hkj
      exact absurd (hLvert k i h.symm) (Set.disjoint_left.1 (hLdisj i k h) hk)
  have hX0_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (X0 k₁) (X0 k₂) := by
    intro k₁ k₂ hk12
    refine Set.disjoint_left.2 (fun z hz1 hz2 => ?_)
    by_cases hvz : ∃ m : Fin 8, z = H.vert m
    · obtain ⟨m, rfl⟩ := hvz
      have hm1 : m = k₁ := by
        rcases hz1 with h | hU
        · exact H.vert_inj h
        · simp only [Set.mem_iUnion] at hU
          obtain ⟨j, hj, hL⟩ := hU
          exact hL_no_other_vert k₁ j hj m hL
      have hm2 : m = k₂ := by
        rcases hz2 with h | hU
        · exact H.vert_inj h
        · simp only [Set.mem_iUnion] at hU
          obtain ⟨j, hj, hL⟩ := hU
          exact hL_no_other_vert k₂ j hj m hL
      exact hk12 (hm1.symm.trans hm2)
    · push Not at hvz
      have hz1' : ∃ j₁ h₁, z ∈ L k₁ j₁ h₁ := by
        rcases hz1 with h | hU
        · exact absurd h (hvz k₁)
        · simpa only [Set.mem_iUnion] using hU
      have hz2' : ∃ j₂ h₂, z ∈ L k₂ j₂ h₂ := by
        rcases hz2 with h | hU
        · exact absurd h (hvz k₂)
        · simpa only [Set.mem_iUnion] using hU
      obtain ⟨j₁, h₁, hzL1⟩ := hz1'
      obtain ⟨j₂, h₂, hzL2⟩ := hz2'
      rcases H.intern_disj_path k₁ j₁ h₁ k₂ j₂ h₂ z (hLsub k₁ j₁ h₁ hzL1) (hLsub k₂ j₂ h₂ hzL2) hvz with
        ⟨heq1, _⟩ | ⟨heq1, heq2⟩
      · exact hk12 heq1
      · subst heq1; subst heq2
        exact Set.disjoint_left.1 (hLdisj k₁ j₁ h₁) hzL1 hzL2
  have huX0 : u ∈ X0 a := by
    rcases hu with rfl | ⟨j, hj, huL⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, huL⟩⟩)
  have hvX0 : v ∈ X0 b := by
    rcases hv with rfl | ⟨j, hj, hvL⟩
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, hvL⟩⟩)
  have huv : u ≠ v := fun h => Set.disjoint_left.1 (hX0_disj a b hab) huX0 (h ▸ hvX0)
  let Qint : Set V := {z | z ∈ Q ∧ z ≠ u ∧ z ≠ v}
  let X : Fin 8 → Set V := fun k => if k = a then X0 a ∪ Qint else X0 k
  have hQint_disj : ∀ k, Disjoint Qint (X0 k) := fun k =>
    Set.disjoint_left.2 (fun z hzQ hzX => hQint z hzQ.1 hzQ.2.1 hzQ.2.2 (hX0_sub k hzX))
  have hX_conn : ∀ k, (X k).Nonempty ∧ (G.induce (X k)).Connected := by
    intro k
    by_cases hk : k = a
    · subst hk
      have hXk : X k = X0 k ∪ Qint := by simp [X]
      rw [hXk]
      refine ⟨⟨H.vert k, Or.inl (Or.inl rfl)⟩, ?_⟩
      rcases hQ.interior_props huv with ⟨hemp, _⟩ | ⟨q, q1, q2, hq, huq1, _, hqeq⟩
      · rw [show Qint = ∅ from hemp, Set.union_empty]
        exact hX0_conn k
      · rw [show Qint = {z | z ∈ q} from hqeq]
        exact connected_induce_union_of_adj (hX0_conn k) hq.connected huX0 hq.head_mem huq1
    · have hXk : X k = X0 k := by simp [X, hk]
      rw [hXk]
      exact ⟨⟨H.vert k, Or.inl rfl⟩, hX0_conn k⟩
  have hX_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (X k₁) (X k₂) := by
    intro k₁ k₂ hk12
    by_cases h1 : k₁ = a <;> by_cases h2 : k₂ = a
    · exact absurd (h1.trans h2.symm) hk12
    · have hX1 : X k₁ = X0 a ∪ Qint := by simp [X, h1]
      have hX2 : X k₂ = X0 k₂ := by simp [X, h2]
      rw [hX1, hX2, Set.disjoint_union_left]
      exact ⟨hX0_disj a k₂ (h1 ▸ hk12), hQint_disj k₂⟩
    · have hX1 : X k₁ = X0 k₁ := by simp [X, h1]
      have hX2 : X k₂ = X0 a ∪ Qint := by simp [X, h2]
      rw [hX1, hX2, Set.disjoint_union_right]
      exact ⟨hX0_disj k₁ a (h2 ▸ hk12), (hQint_disj k₁).symm⟩
    · have hX1 : X k₁ = X0 k₁ := by simp [X, h1]
      have hX2 : X k₂ = X0 k₂ := by simp [X, h2]
      rw [hX1, hX2]
      exact hX0_disj k₁ k₂ hk12
  have hX0_sub_X : ∀ k, X0 k ⊆ X k := by
    intro k z hz
    by_cases hk : k = a
    · subst hk; simp [X, hz]
    · simp [X, hk, hz]
  have hX_adj : ∀ i j, v8Graph.Adj i j → ∃ x ∈ X i, ∃ y ∈ X j, G.Adj x y := by
    intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := hLadj i j hij
    exact ⟨x, hX0_sub_X i (Or.inr (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hij, hx⟩⟩)),
      y, hX0_sub_X j (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨hij.symm, hy⟩⟩)), hxy⟩
  have hnew : ∃ x ∈ X a, ∃ y ∈ X b, G.Adj x y := by
    rcases hQ.interior_props huv with ⟨_, huv_adj⟩ | ⟨q, q1, q2, hq, _, hq2v, hqeq⟩
    · exact ⟨u, hX0_sub_X a huX0, v, hX0_sub_X b hvX0, huv_adj⟩
    · have hq2Q : q2 ∈ Qint := by
        show q2 ∈ {z | z ∈ Q ∧ z ≠ u ∧ z ≠ v}
        rw [hqeq]
        exact hq.last_mem
      exact ⟨q2, by simp [X, hq2Q], v, hX0_sub_X b hvX0, hq2v⟩
  exact hasCompleteMinor5_of_v8_bags_plus_edge X hX_conn hX_disj hX_adj a b hab hnadj hnew

lemma v8Subdiv_no_cross_path {V : Type} {G : SimpleGraph V} (H : V8Subdivision G)
    (u v : V) (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v)
    (hnot_same : ∀ i j (h : v8Graph.Adj i j), ¬ (u ∈ H.path i j h ∧ v ∈ H.path i j h))
    (Q : List V) (hQ : IsSimplePath G Q u v)
    (hQint : ∀ z ∈ Q, z ≠ u → z ≠ v → z ∉ H.verts) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
  classical
  -- Default edge split: for i.val < j.val, put path \ {vert j} in L i j and {vert j} in L j i
  have hdef_split : ∀ (i j : Fin 8) (h : v8Graph.Adj i j),
      ∃ (L R : Set V),
        L ⊆ {z | z ∈ H.path i j h} ∧ R ⊆ {z | z ∈ H.path i j h} ∧
        H.vert i ∈ L ∧ H.vert j ∈ R ∧
        (G.induce L).Connected ∧ (G.induce R).Connected ∧
        Disjoint L R ∧ (∃ x ∈ L, ∃ y ∈ R, G.Adj x y) := by
    intro i j h
    have hij : H.vert i ≠ H.vert j := fun heq => h.ne (H.vert_inj heq)
    obtain ⟨p₁, p₂, w, heq, hp1, hwx, hp2, hdisj⟩ :=
      (H.path_valid i j h).split_strict_prefix (H.path_valid i j h).last_mem hij.symm
    have hp2_nil : p₂ = [] := by
      cases p₂ with
      | nil => rfl
      | cons c t =>
        have hlast := hp2.2.2.2
        have hj_in : H.vert j ∈ c :: t := by
          have : (c :: t).getLast? = some (H.vert j) := by simpa using hlast
          exact List.mem_of_getLast? this
        exact absurd hj_in (List.nodup_cons.1 hp2.1).1
    subst hp2_nil
    refine ⟨{z | z ∈ p₁}, {H.vert j}, ?_, ?_, hp1.head_mem, Set.mem_singleton _,
      hp1.connected, connected_induce_singleton G (H.vert j), ?_, ⟨w, hp1.last_mem, H.vert j, Set.mem_singleton _, hwx⟩⟩
    · intro z hz; rw [heq]; exact List.mem_append_left _ hz
    · intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact (H.path_valid i j h).last_mem
    · refine Set.disjoint_left.2 (fun z hz1 hz2 => ?_)
      rw [Set.mem_singleton_iff.1 hz2] at hz1
      exact hdisj (H.vert j) hz1 List.mem_cons_self
  -- Split of H.path i j h putting [i..x] in L and (x..j] in R (for internal x)
  have hat_split : ∀ (i j : Fin 8) (h : v8Graph.Adj i j) (x : V),
      x ∈ H.path i j h → x ≠ H.vert j →
      ∃ (L R : Set V),
        L ⊆ {z | z ∈ H.path i j h} ∧ R ⊆ {z | z ∈ H.path i j h} ∧
        H.vert i ∈ L ∧ H.vert j ∈ R ∧ x ∈ L ∧
        (G.induce L).Connected ∧ (G.induce R).Connected ∧
        Disjoint L R ∧ (∃ a ∈ L, ∃ b ∈ R, G.Adj a b) := by
    intro i j h x hx hxj
    obtain ⟨p₁, p₂, w, heq, hp1, hxw, hp2, hdisj⟩ :=
      (H.path_valid i j h).split_strict_suffix hx hxj
    refine ⟨{z | z ∈ p₁ ++ [x]}, {z | z ∈ p₂}, ?_, ?_, hp1.head_mem, hp2.last_mem,
      hp1.last_mem, hp1.connected, hp2.connected, ?_, ⟨x, hp1.last_mem, w, hp2.head_mem, hxw⟩⟩
    · intro z hz
      rw [heq]
      simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with h1 | rfl
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ List.mem_cons_self
    · intro z hz; rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem x hz)
    · exact Set.disjoint_left.2 (fun z hz1 hz2 => hdisj z hz1 hz2)
  -- Helper: build symmetric split table L from a default choice + optional overrides on up to 2 edges
  choose Ldef Rdef hLdef_sub hRdef_sub hLdef_v hRdef_v hLdef_c hRdef_c hdef_disj hdef_adj using hdef_split
  let L0 : ∀ i j : Fin 8, v8Graph.Adj i j → Set V := fun i j h =>
    if i.val < j.val then Ldef i j h else Rdef j i h.symm
  have hL0_sub : ∀ i j h, L0 i j h ⊆ {z | z ∈ H.path i j h} := by
    intro i j h
    by_cases hlt : i.val < j.val
    · simp only [L0, hlt, ↓reduceIte]; exact hLdef_sub i j h
    · simp only [L0, hlt, ↓reduceIte]
      intro z hz
      have := hRdef_sub j i h.symm hz
      rw [H.path_symm i j h] at this
      exact List.mem_reverse.1 this
  have hL0_v : ∀ i j h, H.vert i ∈ L0 i j h := by
    intro i j h
    by_cases hlt : i.val < j.val
    · simp only [L0, hlt, ↓reduceIte]; exact hLdef_v i j h
    · simp only [L0, hlt, ↓reduceIte]; exact hRdef_v j i h.symm
  have hL0_c : ∀ i j h, (G.induce (L0 i j h)).Connected := by
    intro i j h
    by_cases hlt : i.val < j.val
    · have hEq : L0 i j h = Ldef i j h := by simp only [L0, if_pos hlt]
      rw [hEq]; exact hLdef_c i j h
    · have hEq : L0 i j h = Rdef j i h.symm := by simp only [L0, if_neg hlt]
      rw [hEq]; exact hRdef_c j i h.symm
  have hL0_disj : ∀ i j h, Disjoint (L0 i j h) (L0 j i h.symm) := by
    intro i j h
    have hne : i.val ≠ j.val := fun heq => h.ne (Fin.ext heq)
    by_cases hlt : i.val < j.val
    · have hgt : ¬ j.val < i.val := by omega
      simp only [L0, hlt, hgt, ↓reduceIte]
      exact hdef_disj i j h
    · have hgt : j.val < i.val := by omega
      simp only [L0, hlt, hgt, ↓reduceIte]
      exact (hdef_disj j i h.symm).symm
  have hL0_adj : ∀ i j h, ∃ x ∈ L0 i j h, ∃ y ∈ L0 j i h.symm, G.Adj x y := by
    intro i j h
    have hne : i.val ≠ j.val := fun heq => h.ne (Fin.ext heq)
    by_cases hlt : i.val < j.val
    · have hgt : ¬ j.val < i.val := by omega
      simp only [L0, hlt, hgt, ↓reduceIte]
      exact hdef_adj i j h
    · have hgt : j.val < i.val := by omega
      simp only [L0, hlt, hgt, ↓reduceIte]
      obtain ⟨x, hx, y, hy, hxy⟩ := hdef_adj j i h.symm
      exact ⟨y, hy, x, hx, hxy.symm⟩
  -- Helper: override ONE undirected edge {e1, e2} in a split table
  let override (Lbase : ∀ i j, v8Graph.Adj i j → Set V)
      (e1 e2 : Fin 8) (he : v8Graph.Adj e1 e2) (Le Re : Set V) :
      ∀ i j, v8Graph.Adj i j → Set V := fun i j h =>
    if i = e1 ∧ j = e2 then Le else if i = e2 ∧ j = e1 then Re else Lbase i j h
  have hoverride_ok : ∀ (Lbase : ∀ i j, v8Graph.Adj i j → Set V),
      (∀ i j h, Lbase i j h ⊆ {z | z ∈ H.path i j h}) →
      (∀ i j h, H.vert i ∈ Lbase i j h) →
      (∀ i j h, (G.induce (Lbase i j h)).Connected) →
      (∀ i j h, Disjoint (Lbase i j h) (Lbase j i h.symm)) →
      (∀ i j h, ∃ x ∈ Lbase i j h, ∃ y ∈ Lbase j i h.symm, G.Adj x y) →
      ∀ (e1 e2 : Fin 8) (he : v8Graph.Adj e1 e2) (Le Re : Set V),
      Le ⊆ {z | z ∈ H.path e1 e2 he} → Re ⊆ {z | z ∈ H.path e1 e2 he} →
      H.vert e1 ∈ Le → H.vert e2 ∈ Re →
      (G.induce Le).Connected → (G.induce Re).Connected →
      Disjoint Le Re → (∃ x ∈ Le, ∃ y ∈ Re, G.Adj x y) →
      let L' := override Lbase e1 e2 he Le Re
      (∀ i j h, L' i j h ⊆ {z | z ∈ H.path i j h}) ∧
      (∀ i j h, H.vert i ∈ L' i j h) ∧
      (∀ i j h, (G.induce (L' i j h)).Connected) ∧
      (∀ i j h, Disjoint (L' i j h) (L' j i h.symm)) ∧
      (∀ i j h, ∃ x ∈ L' i j h, ∃ y ∈ L' j i h.symm, G.Adj x y) ∧
      L' e1 e2 he = Le ∧
      (∀ i j h, ¬ ((i = e1 ∧ j = e2) ∨ (i = e2 ∧ j = e1)) → L' i j h = Lbase i j h) := by
    intro Lbase hsub hv hc hdisj hadj e1 e2 he Le Re hLesub hResub hLev hRev hLec hRec hLeRe hLeReadj
    have hne : e1 ≠ e2 := he.ne
    have hResub' : Re ⊆ {z | z ∈ H.path e2 e1 he.symm} := by
      intro z hz
      show z ∈ H.path e2 e1 he.symm
      rw [H.path_symm e1 e2 he, List.mem_reverse]
      exact hResub hz
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h
      by_cases h1 : i = e1 ∧ j = e2
      · rcases h1 with ⟨rfl, rfl⟩; simp only [override, and_self, ↓reduceIte]; exact hLesub
      · by_cases h2 : i = e2 ∧ j = e1
        · rcases h2 with ⟨rfl, rfl⟩; simp only [override, h1, and_self, ↓reduceIte]; exact hResub'
        · simp only [override, h1, h2, ↓reduceIte]; exact hsub i j h
    · intro i j h
      by_cases h1 : i = e1 ∧ j = e2
      · rcases h1 with ⟨rfl, rfl⟩; simp only [override, and_self, ↓reduceIte]; exact hLev
      · by_cases h2 : i = e2 ∧ j = e1
        · rcases h2 with ⟨rfl, rfl⟩; simp only [override, h1, and_self, ↓reduceIte]; exact hRev
        · simp only [override, h1, h2, ↓reduceIte]; exact hv i j h
    · intro i j h
      by_cases h1 : i = e1 ∧ j = e2
      · have hEq : override Lbase e1 e2 he Le Re i j h = Le := by simp only [override, if_pos h1]
        rw [hEq]; exact hLec
      · by_cases h2 : i = e2 ∧ j = e1
        · have hEq : override Lbase e1 e2 he Le Re i j h = Re := by simp only [override, if_neg h1, if_pos h2]
          rw [hEq]; exact hRec
        · have hEq : override Lbase e1 e2 he Le Re i j h = Lbase i j h := by simp only [override, if_neg h1, if_neg h2]
          rw [hEq]; exact hc i j h
    · intro i j h
      by_cases h1 : i = e1 ∧ j = e2
      · rcases h1 with ⟨hi, hj⟩; subst i; subst j
        have h2 : ¬ (e2 = e1 ∧ e1 = e2) := fun h => hne h.1.symm
        simp only [override, and_self, h2, ↓reduceIte]; exact hLeRe
      · by_cases h2 : i = e2 ∧ j = e1
        · rcases h2 with ⟨hi, hj⟩; subst i; subst j
          simp only [override, h1, and_self, ↓reduceIte]; exact hLeRe.symm
        · have h1' : ¬ (j = e1 ∧ i = e2) := fun h => h2 ⟨h.2, h.1⟩
          have h2' : ¬ (j = e2 ∧ i = e1) := fun h => h1 ⟨h.2, h.1⟩
          simp only [override, h1, h2, h1', h2', ↓reduceIte]; exact hdisj i j h
    · intro i j h
      by_cases h1 : i = e1 ∧ j = e2
      · rcases h1 with ⟨hi, hj⟩; subst i; subst j
        have h2 : ¬ (e2 = e1 ∧ e1 = e2) := fun h => hne h.1.symm
        simp only [override, and_self, h2, ↓reduceIte]; exact hLeReadj
      · by_cases h2 : i = e2 ∧ j = e1
        · rcases h2 with ⟨hi, hj⟩; subst i; subst j
          simp only [override, h1, and_self, ↓reduceIte]
          obtain ⟨x, hx, y, hy, hxy⟩ := hLeReadj
          exact ⟨y, hy, x, hx, hxy.symm⟩
        · have h1' : ¬ (j = e1 ∧ i = e2) := fun h => h2 ⟨h.2, h.1⟩
          have h2' : ¬ (j = e2 ∧ i = e1) := fun h => h1 ⟨h.2, h.1⟩
          simp only [override, h1, h2, h1', h2', ↓reduceIte]; exact hadj i j h
    · simp only [override, and_self, ↓reduceIte]
    · intro i j h hnot
      have h1 : ¬ (i = e1 ∧ j = e2) := fun h' => hnot (Or.inl h')
      have h2 : ¬ (i = e2 ∧ j = e1) := fun h' => hnot (Or.inr h')
      simp only [override, h1, h2, ↓reduceIte]
  -- Now case-split on whether u and v are branch vertices or internal vertices!
  by_cases hu_v : ∃ a : Fin 8, u = H.vert a
  · obtain ⟨a, rfl⟩ := hu_v
    by_cases hv_v : ∃ b : Fin 8, v = H.vert b
    · obtain ⟨b, rfl⟩ := hv_v
      have hab : a ≠ b := fun h => huv (congrArg H.vert h)
      have hnadj : ¬ v8Graph.Adj a b := fun h =>
        hnot_same a b h ⟨(H.path_valid a b h).head_mem, (H.path_valid a b h).last_mem⟩
      exact v8Subdiv_bags_with_splits H L0 hL0_sub hL0_v hL0_c hL0_disj hL0_adj
        a b hab hnadj (H.vert a) (H.vert b) (Or.inl rfl) (Or.inl rfl) Q hQ hQint
    · obtain ⟨i₂, j₂, h₂, hv_mem⟩ := hv
      have hne_i₂ : v ≠ H.vert i₂ := fun h => hv_v ⟨i₂, h⟩
      have hne_j₂ : v ≠ H.vert j₂ := fun h => hv_v ⟨j₂, h⟩
      have ha_ne_i₂ : a ≠ i₂ := fun h => hnot_same i₂ j₂ h₂ ⟨h ▸ (H.path_valid i₂ j₂ h₂).head_mem, hv_mem⟩
      have ha_ne_j₂ : a ≠ j₂ := fun h => hnot_same i₂ j₂ h₂ ⟨h ▸ (H.path_valid i₂ j₂ h₂).last_mem, hv_mem⟩
      -- By triangle-freeness of V8, a is non-adjacent to either i2 or j2
      have hpick : (¬ v8Graph.Adj a i₂) ∨ (¬ v8Graph.Adj a j₂) := by
        by_contra hboth
        push Not at hboth
        exact v8Graph_triangleFree a i₂ j₂ hboth.1 h₂ hboth.2
      rcases hpick with hna | hna
      · obtain ⟨Le, Re, hLs, hRs, hLv, hRv, hvL, hLc, hRc, hLRd, hLRa⟩ := hat_split i₂ j₂ h₂ v hv_mem hne_j₂
        obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hoverride_ok L0 hL0_sub hL0_v hL0_c hL0_disj hL0_adj
          i₂ j₂ h₂ Le Re hLs hRs hLv hRv hLc hRc hLRd hLRa
        exact v8Subdiv_bags_with_splits H _ h1 h2 h3 h4 h5 a i₂ ha_ne_i₂ hna
          (H.vert a) v (Or.inl rfl) (Or.inr ⟨j₂, h₂, by rw [h6]; exact hvL⟩) Q hQ hQint
      · have hv_mem' : v ∈ H.path j₂ i₂ h₂.symm := by
          rw [H.path_symm i₂ j₂ h₂, List.mem_reverse]; exact hv_mem
        obtain ⟨Le, Re, hLs, hRs, hLv, hRv, hvL, hLc, hRc, hLRd, hLRa⟩ := hat_split j₂ i₂ h₂.symm v hv_mem' hne_i₂
        obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hoverride_ok L0 hL0_sub hL0_v hL0_c hL0_disj hL0_adj
          j₂ i₂ h₂.symm Le Re hLs hRs hLv hRv hLc hRc hLRd hLRa
        exact v8Subdiv_bags_with_splits H _ h1 h2 h3 h4 h5 a j₂ ha_ne_j₂ hna
          (H.vert a) v (Or.inl rfl) (Or.inr ⟨i₂, h₂.symm, by rw [h6]; exact hvL⟩) Q hQ hQint
  · by_cases hv_v : ∃ b : Fin 8, v = H.vert b
    · -- Symmetric to previous case: reverse Q!
      obtain ⟨b, rfl⟩ := hv_v
      obtain ⟨i₁, j₁, h₁, hu_mem⟩ := hu
      have hne_i₁ : u ≠ H.vert i₁ := fun h => hu_v ⟨i₁, h⟩
      have hne_j₁ : u ≠ H.vert j₁ := fun h => hu_v ⟨j₁, h⟩
      have hb_ne_i₁ : b ≠ i₁ := fun h => hnot_same i₁ j₁ h₁ ⟨hu_mem, h ▸ (H.path_valid i₁ j₁ h₁).head_mem⟩
      have hb_ne_j₁ : b ≠ j₁ := fun h => hnot_same i₁ j₁ h₁ ⟨hu_mem, h ▸ (H.path_valid i₁ j₁ h₁).last_mem⟩
      have hQint' : ∀ z ∈ Q.reverse, z ≠ H.vert b → z ≠ u → z ∉ H.verts :=
        fun z hz hzb hzu => hQint z (List.mem_reverse.1 hz) hzu hzb
      have hpick : (¬ v8Graph.Adj b i₁) ∨ (¬ v8Graph.Adj b j₁) := by
        by_contra hboth
        push Not at hboth
        exact v8Graph_triangleFree b i₁ j₁ hboth.1 h₁ hboth.2
      rcases hpick with hna | hna
      · obtain ⟨Le, Re, hLs, hRs, hLv, hRv, huL, hLc, hRc, hLRd, hLRa⟩ := hat_split i₁ j₁ h₁ u hu_mem hne_j₁
        obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hoverride_ok L0 hL0_sub hL0_v hL0_c hL0_disj hL0_adj
          i₁ j₁ h₁ Le Re hLs hRs hLv hRv hLc hRc hLRd hLRa
        exact v8Subdiv_bags_with_splits H _ h1 h2 h3 h4 h5 b i₁ hb_ne_i₁ hna
          (H.vert b) u (Or.inl rfl) (Or.inr ⟨j₁, h₁, by rw [h6]; exact huL⟩) Q.reverse hQ.reverse hQint'
      · have hu_mem' : u ∈ H.path j₁ i₁ h₁.symm := by
          rw [H.path_symm i₁ j₁ h₁, List.mem_reverse]; exact hu_mem
        obtain ⟨Le, Re, hLs, hRs, hLv, hRv, huL, hLc, hRc, hLRd, hLRa⟩ := hat_split j₁ i₁ h₁.symm u hu_mem' hne_i₁
        obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hoverride_ok L0 hL0_sub hL0_v hL0_c hL0_disj hL0_adj
          j₁ i₁ h₁.symm Le Re hLs hRs hLv hRv hLc hRc hLRd hLRa
        exact v8Subdiv_bags_with_splits H _ h1 h2 h3 h4 h5 b j₁ hb_ne_j₁ hna
          (H.vert b) u (Or.inl rfl) (Or.inr ⟨i₁, h₁.symm, by rw [h6]; exact huL⟩) Q.reverse hQ.reverse hQint'
    · -- Both u and v are internal vertices on two distinct edges!
      obtain ⟨i₁, j₁, h₁, hu_mem⟩ := hu
      obtain ⟨i₂, j₂, h₂, hv_mem⟩ := hv
      have hdiff_edges : ¬ ((i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)) := by
        rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
        · subst hi; subst hj; exact hnot_same i₁ j₁ h₁ ⟨hu_mem, hv_mem⟩
        · subst hi; subst hj
          rw [H.path_symm i₁ j₁ h₁, List.mem_reverse] at hv_mem
          exact hnot_same i₁ j₁ h₁ ⟨hu_mem, hv_mem⟩
      -- Helper for two oriented distinct edges (a, a') and (b, b') with a ≠ b, ¬ v8Graph.Adj a b
      have htwo : ∀ (a a' b b' : Fin 8) (ha : v8Graph.Adj a a') (hb : v8Graph.Adj b b'),
          ¬ ((a = b ∧ a' = b') ∨ (a = b' ∧ a' = b)) →
          a ≠ b → ¬ v8Graph.Adj a b →
          u ∈ H.path a a' ha → v ∈ H.path b b' hb →
          OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
        intro a a' b b' ha hb hde hab hnab hu' hv'
        have hu_ne : u ≠ H.vert a' := fun h => hu_v ⟨a', h⟩
        have hv_ne : v ≠ H.vert b' := fun h => hv_v ⟨b', h⟩
        obtain ⟨L1, R1, h1s, h1rs, h1v, h1rv, huL1, h1c, h1rc, h1d, h1a⟩ := hat_split a a' ha u hu' hu_ne
        obtain ⟨L2, R2, h2s, h2rs, h2v, h2rv, hvL2, h2c, h2rc, h2d, h2a⟩ := hat_split b b' hb v hv' hv_ne
        obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hoverride_ok L0 hL0_sub hL0_v hL0_c hL0_disj hL0_adj
          a a' ha L1 R1 h1s h1rs h1v h1rv h1c h1rc h1d h1a
        obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hoverride_ok _ p1 p2 p3 p4 p5
          b b' hb L2 R2 h2s h2rs h2v h2rv h2c h2rc h2d h2a
        have hu_still : u ∈ override (override L0 a a' ha L1 R1) b b' hb L2 R2 a a' ha := by
          rw [q7 a a' ha hde, p6]; exact huL1
        exact v8Subdiv_bags_with_splits H _ q1 q2 q3 q4 q5 a b hab hnab
          u v (Or.inr ⟨a', ha, hu_still⟩) (Or.inr ⟨b', hb, by rw [q6]; exact hvL2⟩) Q hQ hQint
      have hu_rev : u ∈ H.path j₁ i₁ h₁.symm := by rw [H.path_symm i₁ j₁ h₁, List.mem_reverse]; exact hu_mem
      have hv_rev : v ∈ H.path j₂ i₂ h₂.symm := by rw [H.path_symm i₂ j₂ h₂, List.mem_reverse]; exact hv_mem
      rcases v8Graph_two_edges_nonadj i₁ j₁ i₂ j₂ h₁ h₂ hdiff_edges with
        ⟨hab, hnab⟩ | ⟨hab, hnab⟩ | ⟨hab, hnab⟩ | ⟨hab, hnab⟩
      · exact htwo i₁ j₁ i₂ j₂ h₁ h₂ hdiff_edges hab hnab hu_mem hv_mem
      · exact htwo i₁ j₁ j₂ i₂ h₁ h₂.symm (fun h => hdiff_edges (by tauto)) hab hnab hu_mem hv_rev
      · exact htwo j₁ i₁ i₂ j₂ h₁.symm h₂ (fun h => hdiff_edges (by tauto)) hab hnab hu_rev hv_mem
      · exact htwo j₁ i₁ j₂ i₂ h₁.symm h₂.symm (fun h => hdiff_edges (by tauto)) hab hnab hu_rev hv_rev

lemma no_v8_subdivision {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hno5 : ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5)
    (hdeg : ∀ v : V, 4 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card)
    (h3conn : ∀ (S : Finset V) (A B : Set V), S.card ≤ 2 →
      A.Nonempty → B.Nonempty →
      Disjoint A B → Disjoint A (S : Set V) → Disjoint B (S : Set V) →
      (∀ v : V, v ∈ A ∨ v ∈ B ∨ v ∈ S) →
      ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) :
    ¬ Nonempty (V8Subdivision G) := by
  classical
  rintro ⟨H⟩
  -- Step 1: No edge path H.path i j h has an internal vertex
  have hno_intern : ∀ i j (h : v8Graph.Adj i j) w, w ∈ H.path i j h → w = H.vert i ∨ w = H.vert j := by
    intro i j h w hw
    by_contra hni
    push Not at hni
    let S : Finset V := {H.vert i, H.vert j}
    have hScard : S.card ≤ 2 := Finset.card_le_two
    have hwS : w ∉ (S : Set V) := by
      simp [S, hni.1, hni.2]
    let A : Set V := compAvoid G (S : Set V) w hwS
    let B : Set V := (A ∪ (S : Set V))ᶜ
    have hAne : A.Nonempty := ⟨w, mem_compAvoid_self hwS⟩
    -- Pick a third branch vertex k ≠ i, j and prove H.vert k ∉ A
    have hex_k : ∃ k : Fin 8, k ≠ i ∧ k ≠ j := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin 8)) ⊆ {i, j} := by
        intro k _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hki : k = i
        · exact Or.inl hki
        · exact Or.inr (hall k hki)
      have hle := Finset.card_le_card hsub
      have h2 : ({i, j} : Finset (Fin 8)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨k, hki, hkj⟩ := hex_k
    have hvk_not_S : H.vert k ∉ (S : Set V) := by
      simp [S, H.vert_inj.ne hki, H.vert_inj.ne hkj]
    have hvk_not_A : H.vert k ∉ A := by
      intro hvkA
      obtain ⟨p, hp, hpnotS⟩ := exists_simplePath_induce hwS hvk_not_S hvkA.2
      -- Find the shortest suffix of p from some u ∈ H.path i j h to H.vert k, then shortest prefix to H.verts \ H.path i j h
      have hex_u : ∃ n : ℕ, ∃ (q : List V) (u : V), q.length = n ∧
          u ∈ H.path i j h ∧ IsSimplePath G q u (H.vert k) ∧ (∀ z ∈ q, z ∉ (S : Set V)) :=
        ⟨p.length, p, w, rfl, hw, hp, hpnotS⟩
      obtain ⟨q, u, hqlen, hu_mem, hq, hqnotS⟩ := Nat.find_spec hex_u
      have hq_only_u : ∀ z ∈ q, z ∈ H.path i j h → z = u := by
        intro z hzq hz_path
        by_contra hzu
        obtain ⟨q₁, q₂, _, heq, _, _, hq2, _⟩ := hq.split_strict_prefix hzq hzu
        have hlt : (z :: q₂).length < Nat.find hex_u := by
          rw [← hqlen, heq]
          simp only [List.length_append, List.length_cons]
          have hne : q₁ ≠ [] := by
            intro hnil
            subst hnil
            have := hq.2.2.1
            rw [heq] at this
            simp at this
            exact hzu this
          have : 0 < q₁.length := List.length_pos_of_ne_nil hne
          omega
        have hq2notS : ∀ y ∈ z :: q₂, y ∉ (S : Set V) :=
          fun y hy => hqnotS y (by rw [heq]; exact List.mem_append_right _ hy)
        exact Nat.find_min hex_u hlt ⟨z :: q₂, z, rfl, hz_path, hq2, hq2notS⟩
      -- Now minimize prefix of q from u to a vertex v ∈ H.verts \ {u}
      have hvk_ne_u : H.vert k ≠ u := by
        intro heq
        rw [← heq] at hu_mem
        rcases H.intern_disj_vert i j h k hu_mem with rfl | rfl
        · exact hki rfl
        · exact hkj rfl
      have hex_v : ∃ n : ℕ, ∃ (r : List V) (v : V), r.length = n ∧
          v ∈ H.verts ∧ v ≠ u ∧ IsSimplePath G r u v ∧ (∀ z ∈ r, z ∈ q) :=
        ⟨q.length, q, H.vert k, rfl, H.vert_mem_verts k, hvk_ne_u, hq, fun _ hz => hz⟩
      obtain ⟨r, v, hrlen, hv_verts, hvu, hr, hrsub⟩ := Nat.find_spec hex_v
      have hr_int : ∀ z ∈ r, z ≠ u → z ≠ v → z ∉ H.verts := by
        intro z hzr hzu hzv hzV
        obtain ⟨r₁, r₂, _, heq, hr1, _, _, _⟩ := hr.split_strict_suffix hzr hzv
        have hlt : (r₁ ++ [z]).length < Nat.find hex_v := by
          rw [← hrlen, heq]
          simp only [List.length_append, List.length_cons, List.length_nil]
          have hne : r₂ ≠ [] := by
            intro hnil
            subst hnil
            have := hr.2.2.2
            rw [heq] at this
            simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z []),
              List.getLast?_singleton, Option.some.injEq] at this
            exact hzv this
          have : 0 < r₂.length := List.length_pos_of_ne_nil hne
          omega
        have hr1sub : ∀ y ∈ r₁ ++ [z], y ∈ q := fun y hy => hrsub y (by
          rw [heq]
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with h1 | rfl
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ List.mem_cons_self)
        exact Nat.find_min hex_v hlt ⟨r₁ ++ [z], z, rfl, hzV, hzu, hr1, hr1sub⟩
      -- u is an internal vertex of H.path i j h (since u ∉ S), and v ∉ H.path i j h (by hq_only_u)!
      have hu_not_vert : ∀ m : Fin 8, u ≠ H.vert m := by
        intro m rfl
        rcases H.intern_disj_vert i j h m hu_mem with rfl | rfl
        · exact hqnotS (H.vert m) hq.head_mem (by simp [S])
        · exact hqnotS (H.vert m) hq.head_mem (by simp [S])
      have hv_not_ij : v ∉ H.path i j h := fun hvij => hvu (hq_only_u v (hrsub v hr.last_mem) hvij)
      have hnot_same : ∀ i' j' (h' : v8Graph.Adj i' j'), ¬ (u ∈ H.path i' j' h' ∧ v ∈ H.path i' j' h') := by
        intro i' j' h' ⟨hu', hv'⟩
        rcases H.intern_disj_path i j h i' j' h' u hu_mem hu' hu_not_vert with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv_not_ij hv'
        · rw [H.path_symm i j h, List.mem_reverse] at hv'
          exact hv_not_ij hv'
      exact hno5 (v8Subdiv_no_cross_path H u v ⟨i, j, h, hu_mem⟩ hv_verts hvu.symm hnot_same r hr hr_int)
    have hBne : B.Nonempty := ⟨H.vert k, fun h => h.elim hvk_not_A hvk_not_S⟩
    have hAB : Disjoint A B := Set.disjoint_left.2 (fun z hzA hzB => hzB (Or.inl hzA))
    have hAS : Disjoint A (S : Set V) := compAvoid_disjoint hwS
    have hBS : Disjoint B (S : Set V) := Set.disjoint_left.2 (fun z hzB hzS => hzB (Or.inr hzS))
    have hcov : ∀ z : V, z ∈ A ∨ z ∈ B ∨ z ∈ S := by
      intro z
      by_cases hzA : z ∈ A
      · exact Or.inl hzA
      · by_cases hzS : z ∈ (S : Set V)
        · exact Or.inr (Or.inr (Finset.mem_coe.1 hzS))
        · exact Or.inr (Or.inl (fun h => h.elim hzA hzS))
    obtain ⟨a, haA, b, hbB, hab⟩ := h3conn S A B hScard hAne hBne hAB hAS hBS hcov
    have hbS : b ∉ (S : Set V) := fun h => hbB (Or.inr h)
    exact hbB (Or.inl (compAvoid_closed hwS haA hbS hab))
  -- Step 2: Therefore H.verts = Set.range H.vert
  have hverts_eq : H.verts = Set.range H.vert := by
    ext x
    constructor
    · rintro ⟨i, j, h, hx⟩
      rcases hno_intern i j h x hx with rfl | rfl
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
    · rintro ⟨k, rfl⟩
      exact H.vert_mem_verts k
  -- Step 3: Every vertex of V lies in H.verts (no components of G - H.verts)
  have hall_verts : ∀ x : V, x ∈ H.verts := by
    intro x
    by_contra hx
    let C : Set V := compAvoid G H.verts x hx
    let N : Finset (Fin 8) := Finset.univ.filter (fun k => ∃ y ∈ C, G.Adj y (H.vert k))
    by_cases hNle : N.card ≤ 2
    · let S : Finset V := N.image H.vert
      have hScard : S.card ≤ 2 := (Finset.card_image_le).trans hNle
      let B : Set V := (C ∪ (S : Set V))ᶜ
      have hex_k : ∃ k : Fin 8, k ∉ N := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin 8)) ⊆ N := fun k _ => hall k
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_univ, Fintype.card_fin] at hle
        omega
      obtain ⟨k, hkN⟩ := hex_k
      have hBne : B.Nonempty := by
        refine ⟨H.vert k, fun h => ?_⟩
        rcases h with hC | hS
        · exact hC.1 (H.vert_mem_verts k)
        · obtain ⟨m, hmN, hmk⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
          exact hkN (H.vert_inj hmk ▸ hmN)
      have hCne : C.Nonempty := ⟨x, mem_compAvoid_self hx⟩
      have hCB : Disjoint C B := Set.disjoint_left.2 (fun z hzC hzB => hzB (Or.inl hzC))
      have hCS : Disjoint C (S : Set V) := Set.disjoint_left.2 (fun z hzC hzS => by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hzS)
        exact hzC.1 (H.vert_mem_verts m))
      have hBS : Disjoint B (S : Set V) := Set.disjoint_left.2 (fun z hzB hzS => hzB (Or.inr hzS))
      have hcov : ∀ z : V, z ∈ C ∨ z ∈ B ∨ z ∈ S := by
        intro z
        by_cases hzC : z ∈ C
        · exact Or.inl hzC
        · by_cases hzS : z ∈ (S : Set V)
          · exact Or.inr (Or.inr (Finset.mem_coe.1 hzS))
          · exact Or.inr (Or.inl (fun h => h.elim hzC hzS))
      obtain ⟨a, haC, b, hbB, hab⟩ := h3conn S C B hScard hCne hBne hCB hCS hBS hcov
      by_cases hbV : b ∈ H.verts
      · rw [hverts_eq] at hbV
        obtain ⟨m, rfl⟩ := hbV
        have hmN : m ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ m, a, haC, hab⟩
        exact hbB (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem H.vert hmN)))
      · exact hbB (Or.inl (compAvoid_closed hx haC hbV hab))
    · -- 3 ≤ N.card: pick 3 distinct elements of N; by triangle-freeness of V8, two are non-adjacent
      have h3 : 2 < N.card := by omega
      obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ := Finset.two_lt_card.1 h3
      have hpair : ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ ¬ v8Graph.Adj a b := by
        by_cases ha12 : v8Graph.Adj k₁ k₂
        · by_cases ha23 : v8Graph.Adj k₂ k₃
          · exact ⟨k₁, hk₁, k₃, hk₃, h13, v8Graph_triangleFree k₁ k₂ k₃ ha12 ha23⟩
          · exact ⟨k₂, hk₂, k₃, hk₃, h23, ha23⟩
        · exact ⟨k₁, hk₁, k₂, hk₂, h12, ha12⟩
      obtain ⟨a, haN, b, hbN, hab, hnab⟩ := hpair
      obtain ⟨ya, hyaC, hya_adj⟩ := (Finset.mem_filter.1 haN).2
      obtain ⟨yb, hybC, hyb_adj⟩ := (Finset.mem_filter.1 hbN).2
      obtain ⟨r, hr, hrC⟩ := exists_simplePath_induce hyaC hybC
        ((compAvoid_connected hx) ⟨ya, hyaC⟩ ⟨yb, hybC⟩)
      let Q : List V := H.vert a :: r ++ [H.vert b]
      have hQ : IsSimplePath G Q (H.vert a) (H.vert b) := by
        have h1 : IsSimplePath G [H.vert a] (H.vert a) (H.vert a) :=
          ⟨List.nodup_singleton _, List.isChain_singleton _, rfl, rfl⟩
        have h2 : IsSimplePath G [H.vert b] (H.vert b) (H.vert b) :=
          ⟨List.nodup_singleton _, List.isChain_singleton _, rfl, rfl⟩
        have hr1 : IsSimplePath G ([H.vert a] ++ r) (H.vert a) yb :=
          h1.append_edge hr hya_adj.symm (fun z hz1 hzr => by
            rw [List.mem_singleton.1 hz1] at hzr
            exact (hrC (H.vert a) hzr).1 (H.vert_mem_verts a))
        have hdisj_b : ∀ z ∈ [H.vert a] ++ r, z ∉ [H.vert b] := by
          intro z hz1 hz2
          rw [List.mem_singleton.1 hz2] at hz1
          simp only [List.mem_append, List.mem_singleton] at hz1
          rcases hz1 with heq | hzr
          · exact hab (H.vert_inj heq.symm)
          · exact (hrC (H.vert b) hzr).1 (H.vert_mem_verts b)
        simpa [Q] using hr1.append_edge h2 hyb_adj hdisj_b
      have hQint : ∀ z ∈ Q, z ≠ H.vert a → z ≠ H.vert b → z ∉ H.verts := by
        intro z hz hza hzb
        simp only [Q, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
        rcases hz with h1 | hzr | h2
        · exact absurd h1 hza
        · exact (hrC z hzr).1
        · exact absurd h2 hzb
      have hnot_same : ∀ i j (h : v8Graph.Adj i j), ¬ (H.vert a ∈ H.path i j h ∧ H.vert b ∈ H.path i j h) := by
        intro i j h ⟨ha', hb'⟩
        rcases H.intern_disj_vert i j h a ha' with ha1 | ha2 <;>
        rcases H.intern_disj_vert i j h b hb' with hb1 | hb2
        · exact hab (ha1.trans hb1.symm)
        · exact hnab (ha1 ▸ hb2 ▸ h)
        · exact hnab (ha2 ▸ hb1 ▸ h.symm)
        · exact hab (ha2.trans hb2.symm)
      exact hno5 (v8Subdiv_no_cross_path H (H.vert a) (H.vert b) (H.vert_mem_verts a) (H.vert_mem_verts b)
        (H.vert_inj.ne hab) hnot_same Q hQ hQint)
  -- Step 4: Every neighbor of H.vert 0 is H.vert k with v8Graph.Adj 0 k, contradicting deg(H.vert 0) ≥ 4!
  have hnbr_sub : Finset.univ.filter (fun u => G.Adj (H.vert 0) u) ⊆
      (Finset.univ.filter (fun k : Fin 8 => v8Graph.Adj 0 k)).image H.vert := by
    intro u hu
    have hadj : G.Adj (H.vert 0) u := (Finset.mem_filter.1 hu).2
    have huV : u ∈ Set.range H.vert := hverts_eq ▸ hall_verts u
    obtain ⟨k, rfl⟩ := huV
    have h0k : (0 : Fin 8) ≠ k := fun h => hadj.ne (congrArg H.vert h)
    have hv8adj : v8Graph.Adj 0 k := by
      by_contra hna
      let Q : List V := [H.vert 0, H.vert k]
      have hQ : IsSimplePath G Q (H.vert 0) (H.vert k) := by
        refine ⟨?_, ?_, rfl, rfl⟩
        · simp [Q, hadj.ne]
        · exact List.isChain_cons_cons.2 ⟨hadj, List.isChain_singleton _⟩
      have hQint : ∀ z ∈ Q, z ≠ H.vert 0 → z ≠ H.vert k → z ∉ H.verts := by
        intro z hz h0 hk
        simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with h1 | h2
        · exact absurd h1 h0
        · exact absurd h2 hk
      have hnot_same : ∀ i j (h : v8Graph.Adj i j), ¬ (H.vert 0 ∈ H.path i j h ∧ H.vert k ∈ H.path i j h) := by
        intro i j h ⟨h0', hk'⟩
        rcases H.intern_disj_vert i j h 0 h0' with h01 | h02 <;>
        rcases H.intern_disj_vert i j h k hk' with hk1 | hk2
        · exact h0k (h01.trans hk1.symm)
        · exact hna (h01 ▸ hk2 ▸ h)
        · exact hna (h02 ▸ hk1 ▸ h.symm)
        · exact h0k (h02.trans hk2.symm)
      exact hno5 (v8Subdiv_no_cross_path H (H.vert 0) (H.vert k) (H.vert_mem_verts 0) (H.vert_mem_verts k)
        hadj.ne hnot_same Q hQ hQint)
    exact Finset.mem_image_of_mem H.vert (Finset.mem_filter.2 ⟨Finset.mem_univ k, hv8adj⟩)
  have hcard1 := hdeg (H.vert 0)
  have hcard2 := Finset.card_le_card hnbr_sub
  have hcard3 : ((Finset.univ.filter (fun k : Fin 8 => v8Graph.Adj 0 k)).image H.vert).card ≤ 3 :=
    Finset.card_image_le.trans (v8Graph_deg_le_3 0)
  omega

/-! Pillar 3: Miracle Lemma for K33 Subdivisions -/

def K33Subdivision.verts {V : Type} {G : SimpleGraph V} (H : K33Subdivision G) : Set V :=
  {x | ∃ i j, x ∈ H.path i j}

def K33Subdivision.starA {V : Type} {G : SimpleGraph V} (H : K33Subdivision G) (i : Fin 3) : Set V :=
  {x | ∃ j, x ∈ H.path i j ∧ x ≠ H.b j}

def K33Subdivision.starB {V : Type} {G : SimpleGraph V} (H : K33Subdivision G) (j : Fin 3) : Set V :=
  {x | ∃ i, x ∈ H.path i j ∧ x ≠ H.a i}

def K33Subdivision.reindex {V : Type} {G : SimpleGraph V} (H : K33Subdivision G)
    (σA σB : Equiv.Perm (Fin 3)) : K33Subdivision G where
  a := fun i => H.a (σA i)
  b := fun j => H.b (σB j)
  a_inj := fun _ _ h => σA.injective (H.a_inj h)
  b_inj := fun _ _ h => σB.injective (H.b_inj h)
  ab_disj := fun i j => H.ab_disj (σA i) (σB j)
  path := fun i j => H.path (σA i) (σB j)
  path_valid := fun i j => H.path_valid (σA i) (σB j)
  intern_disj_a := fun i j k hk => σA.injective (H.intern_disj_a (σA i) (σB j) (σA k) hk)
  intern_disj_b := fun i j k hk => σB.injective (H.intern_disj_b (σA i) (σB j) (σB k) hk)
  intern_disj_path := fun i₁ j₁ i₂ j₂ x hx1 hx2 hna hnb => by
    have hna' : ∀ k, x ≠ H.a k := fun k => by
      have := hna (σA.symm k)
      simpa using this
    have hnb' : ∀ k, x ≠ H.b k := fun k => by
      have := hnb (σB.symm k)
      simpa using this
    obtain ⟨h1, h2⟩ := H.intern_disj_path (σA i₁) (σB j₁) (σA i₂) (σB j₂) x hx1 hx2 hna' hnb'
    exact ⟨σA.injective h1, σB.injective h2⟩

lemma K33Subdivision.reindex_verts {V : Type} {G : SimpleGraph V} (H : K33Subdivision G)
    (σA σB : Equiv.Perm (Fin 3)) : (H.reindex σA σB).verts = H.verts := by
  ext x
  constructor
  · rintro ⟨i, j, h⟩; exact ⟨σA i, σB j, h⟩
  · rintro ⟨i, j, h⟩; exact ⟨σA.symm i, σB.symm j, by simpa [K33Subdivision.reindex] using h⟩

lemma exists_perm_fin3 (x y : Fin 3) (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = x ∧ σ 1 = y := by
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact absurd rfl hxy
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by decide, by decide⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2), by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact absurd rfl hxy

def v8EdgeOwner (i j : Fin 8) : Option (Fin 3 × Fin 3) :=
  let a := if i.val < j.val then i else j
  let b := if i.val < j.val then j else i
  if a = 0 ∧ b = 1 then some (0, 0)
  else if a = 1 ∧ b = 2 then some (0, 0)
  else if a = 2 ∧ b = 3 then some (2, 0)
  else if a = 3 ∧ b = 4 then some (2, 1)
  else if a = 4 ∧ b = 5 then some (1, 1)
  else if a = 5 ∧ b = 6 then some (1, 1)
  else if a = 6 ∧ b = 7 then some (1, 2)
  else if a = 0 ∧ b = 7 then some (0, 2)
  else if a = 0 ∧ b = 4 then some (0, 1)
  else if a = 2 ∧ b = 6 then some (1, 0)
  else if a = 3 ∧ b = 7 then some (2, 2)
  else none

lemma v8Graph_adj_lt_cases : ∀ i j : Fin 8, v8Graph.Adj i j → i.val < j.val →
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨
    (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨ (i = 0 ∧ j = 7) ∨
    (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 7) := by decide

lemma v8EdgeOwner_none_iff : ∀ i j : Fin 8, v8Graph.Adj i j →
    v8EdgeOwner i j = none → (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by decide

lemma v8EdgeOwner_eq_some_iff (i j : Fin 8) (hij : v8Graph.Adj i j) (r s : Fin 3)
    (hsome : v8EdgeOwner i j = some (r, s)) :
    (r = 0 ∧ s = 0 ∧ (((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∨ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))) ∨
    (r = 2 ∧ s = 0 ∧ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))) ∨
    (r = 2 ∧ s = 1 ∧ ((i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3))) ∨
    (r = 1 ∧ s = 1 ∧ (((i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)) ∨ ((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)))) ∨
    (r = 1 ∧ s = 2 ∧ ((i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6))) ∨
    (r = 0 ∧ s = 2 ∧ ((i = 0 ∧ j = 7) ∨ (i = 7 ∧ j = 0))) ∨
    (r = 0 ∧ s = 1 ∧ ((i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0))) ∨
    (r = 1 ∧ s = 0 ∧ ((i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2))) ∨
    (r = 2 ∧ s = 2 ∧ ((i = 3 ∧ j = 7) ∨ (i = 7 ∧ j = 3))) := by
  have hne : i.val ≠ j.val := fun heq => hij.ne (Fin.ext heq)
  by_cases hlt : i.val < j.val
  · rcases v8Graph_adj_lt_cases i j hij hlt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp [v8EdgeOwner] at hsome; try rcases hsome with ⟨rfl, rfl⟩; simp)
  · have hgt : j.val < i.val := by omega
    rcases v8Graph_adj_lt_cases j i hij.symm hgt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (simp [v8EdgeOwner] at hsome; try rcases hsome with ⟨rfl, rfl⟩; simp)

lemma v8EdgeOwner_same_iff (i₁ j₁ i₂ j₂ : Fin 8)
    (h₁ : v8Graph.Adj i₁ j₁) (h₂ : v8Graph.Adj i₂ j₂)
    (r s : Fin 3)
    (ho₁ : v8EdgeOwner i₁ j₁ = some (r, s)) (ho₂ : v8EdgeOwner i₂ j₂ = some (r, s)) :
    ((i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)) ∨
    ((r = 0 ∧ s = 0) ∧ (((i₁ = 0 ∧ j₁ = 1) ∨ (i₁ = 1 ∧ j₁ = 0)) ∧ ((i₂ = 1 ∧ j₂ = 2) ∨ (i₂ = 2 ∧ j₂ = 1)) ∨
                        ((i₁ = 1 ∧ j₁ = 2) ∨ (i₁ = 2 ∧ j₁ = 1)) ∧ ((i₂ = 0 ∧ j₂ = 1) ∨ (i₂ = 1 ∧ j₂ = 0)))) ∨
    ((r = 1 ∧ s = 1) ∧ (((i₁ = 4 ∧ j₁ = 5) ∨ (i₁ = 5 ∧ j₁ = 4)) ∧ ((i₂ = 5 ∧ j₂ = 6) ∨ (i₂ = 6 ∧ j₂ = 5)) ∨
                        ((i₁ = 5 ∧ j₁ = 6) ∨ (i₁ = 6 ∧ j₁ = 5)) ∧ ((i₂ = 4 ∧ j₂ = 5) ∨ (i₂ = 5 ∧ j₂ = 4)))) := by
  have c1 := v8EdgeOwner_eq_some_iff i₁ j₁ h₁ r s ho₁
  have c2 := v8EdgeOwner_eq_some_iff i₂ j₂ h₂ r s ho₂
  rcases c1 with ⟨rfl, rfl, e1⟩ | ⟨rfl, rfl, e1⟩ | ⟨rfl, rfl, e1⟩ | ⟨rfl, rfl, e1⟩ |
                 ⟨rfl, rfl, e1⟩ | ⟨rfl, rfl, e1⟩ | ⟨rfl, rfl, e1⟩ | ⟨rfl, rfl, e1⟩ | ⟨rfl, rfl, e1⟩ <;>
  rcases c2 with ⟨hr, hs, e2⟩ | ⟨hr, hs, e2⟩ | ⟨hr, hs, e2⟩ | ⟨hr, hs, e2⟩ |
                 ⟨hr, hs, e2⟩ | ⟨hr, hs, e2⟩ | ⟨hr, hs, e2⟩ | ⟨hr, hs, e2⟩ | ⟨hr, hs, e2⟩
  all_goals first
    | exact absurd hr (by decide)
    | exact absurd hs (by decide)
    | (rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp; done)
    | (rcases e1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
       rcases e2 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp; done)

lemma v8EdgeOwner_vert_iff : ∀ i j : Fin 8, v8Graph.Adj i j → i.val < j.val →
    ∀ (r s : Fin 3), v8EdgeOwner i j = some (r, s) →
    ∀ k : Fin 8,
      ((k = 0 ∧ r = 0) ∨ (k = 1 ∧ r = 0 ∧ s = 0) ∨ (k = 2 ∧ s = 0) ∨
       (k = 3 ∧ r = 2) ∨ (k = 4 ∧ s = 1) ∨ (k = 5 ∧ r = 1 ∧ s = 1) ∨ (k = 6 ∧ r = 1) ∨ (k = 7 ∧ s = 2)) →
      k = i ∨ k = j ∨ (k = 0 ∧ i = 1 ∧ j = 2) ∨ (k = 2 ∧ i = 0 ∧ j = 1) ∨
      (k = 4 ∧ i = 5 ∧ j = 6) ∨ (k = 6 ∧ i = 4 ∧ j = 5) := by
  intro i j hij hlt r s hsome k hk
  rcases v8Graph_adj_lt_cases i j hij hlt with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  (simp [v8EdgeOwner] at hsome; try (rcases hsome with ⟨rfl, rfl⟩; fin_cases k <;> simp at hk ⊢))

lemma tk33_cross_path_gives_v8 {V : Type} {G : SimpleGraph V} (H : K33Subdivision G)
    (i₁ i₂ j₁ j₂ : Fin 3) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (u v : V)
    (hu : u ∈ H.path i₁ j₁) (hua : u ≠ H.a i₁) (hub : u ≠ H.b j₁)
    (hv : v ∈ H.path i₂ j₂) (hva : v ≠ H.a i₂) (hvb : v ≠ H.b j₂)
    (Q : List V) (hQ : IsSimplePath G Q u v)
    (hQint : ∀ z ∈ Q, z ≠ u → z ≠ v → z ∉ H.verts) :
    Nonempty (V8Subdivision G) := by
  obtain ⟨σA, hσA0, hσA1⟩ := exists_perm_fin3 i₁ i₂ hi
  obtain ⟨σB, hσB0, hσB1⟩ := exists_perm_fin3 j₁ j₂ hj
  let H' := H.reindex σA σB
  have hu' : u ∈ H'.path 0 0 := by simpa [H', K33Subdivision.reindex, hσA0, hσB0] using hu
  have hua' : u ≠ H'.a 0 := by simpa [H', K33Subdivision.reindex, hσA0] using hua
  have hub' : u ≠ H'.b 0 := by simpa [H', K33Subdivision.reindex, hσB0] using hub
  have hv' : v ∈ H'.path 1 1 := by simpa [H', K33Subdivision.reindex, hσA1, hσB1] using hv
  have hva' : v ≠ H'.a 1 := by simpa [H', K33Subdivision.reindex, hσA1] using hva
  have hvb' : v ≠ H'.b 1 := by simpa [H', K33Subdivision.reindex, hσB1] using hvb
  have hQint' : ∀ z ∈ Q, z ≠ u → z ≠ v → z ∉ H'.verts := by
    rw [H.reindex_verts]; exact hQint
  obtain ⟨p00₁, p00₂, hp00_eq, hp00a, hp00b, hp00_disj⟩ := (H'.path_valid 0 0).split_at hu'
  obtain ⟨p11₁, p11₂, hp11_eq, hp11a, hp11b, hp11_disj⟩ := (H'.path_valid 1 1).split_at hv'
  let vert : Fin 8 → V := fun k =>
    match k with
    | ⟨0, _⟩ => H'.a 0
    | ⟨1, _⟩ => u
    | ⟨2, _⟩ => H'.b 0
    | ⟨3, _⟩ => H'.a 2
    | ⟨4, _⟩ => H'.b 1
    | ⟨5, _⟩ => v
    | ⟨6, _⟩ => H'.a 1
    | ⟨7, _⟩ => H'.b 2
  have hu_na : ∀ k, u ≠ H'.a k := fun k h => hua' (by rw [h, H'.intern_disj_a 0 0 k (h ▸ hu')])
  have hu_nb : ∀ k, u ≠ H'.b k := fun k h => hub' (by rw [h, H'.intern_disj_b 0 0 k (h ▸ hu')])
  have hv_na : ∀ k, v ≠ H'.a k := fun k h => hva' (by rw [h, H'.intern_disj_a 1 1 k (h ▸ hv')])
  have hv_nb : ∀ k, v ≠ H'.b k := fun k h => hvb' (by rw [h, H'.intern_disj_b 1 1 k (h ▸ hv')])
  have huv : u ≠ v := fun h => by
    have := H'.intern_disj_path 0 0 1 1 u hu' (h ▸ hv') hu_na hu_nb
    exact absurd this.1 (by decide)
  have hvert_inj : Function.Injective vert := by
    intro k₁ k₂ h
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [vert] at h
    all_goals first
      | rfl
      | exact absurd (H'.a_inj h) (by decide)
      | exact absurd (H'.b_inj h) (by decide)
      | exact absurd h (H'.ab_disj _ _)
      | exact absurd h.symm (H'.ab_disj _ _)
      | exact absurd h (hu_na _)
      | exact absurd h.symm (hu_na _)
      | exact absurd h (hu_nb _)
      | exact absurd h.symm (hu_nb _)
      | exact absurd h (hv_na _)
      | exact absurd h.symm (hv_na _)
      | exact absurd h (hv_nb _)
      | exact absurd h.symm (hv_nb _)
      | exact absurd h huv
      | exact absurd h.symm huv
  -- Oriented edge path for i < j
  let rawPath (i j : Fin 8) : List V :=
    if i = 0 ∧ j = 1 then p00₁ ++ [u]
    else if i = 1 ∧ j = 2 then u :: p00₂
    else if i = 2 ∧ j = 3 then (H'.path 2 0).reverse
    else if i = 3 ∧ j = 4 then H'.path 2 1
    else if i = 4 ∧ j = 5 then (v :: p11₂).reverse
    else if i = 5 ∧ j = 6 then (p11₁ ++ [v]).reverse
    else if i = 6 ∧ j = 7 then H'.path 1 2
    else if i = 0 ∧ j = 7 then H'.path 0 2
    else if i = 0 ∧ j = 4 then H'.path 0 1
    else if i = 1 ∧ j = 5 then Q
    else if i = 2 ∧ j = 6 then (H'.path 1 0).reverse
    else H'.path 2 2
  let path : ∀ i j : Fin 8, v8Graph.Adj i j → List V := fun i j _ =>
    if i.val < j.val then rawPath i j else (rawPath j i).reverse
  have hp00a_sub : ∀ z ∈ p00₁ ++ [u], z ∈ H'.path 0 0 := fun z hz => by
    rw [hp00_eq]; simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h | rfl; exact List.mem_append_left _ h; exact List.mem_append_right _ List.mem_cons_self
  have hp00b_sub : ∀ z ∈ u :: p00₂, z ∈ H'.path 0 0 := fun z hz => by
    rw [hp00_eq]; exact List.mem_append_right _ hz
  have hp11a_sub : ∀ z ∈ p11₁ ++ [v], z ∈ H'.path 1 1 := fun z hz => by
    rw [hp11_eq]; simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h | rfl; exact List.mem_append_left _ h; exact List.mem_append_right _ List.mem_cons_self
  have hp11b_sub : ∀ z ∈ v :: p11₂, z ∈ H'.path 1 1 := fun z hz => by
    rw [hp11_eq]; exact List.mem_append_right _ hz
  have hraw_valid : ∀ i j : Fin 8, v8Graph.Adj i j → i.val < j.val →
      IsSimplePath G (rawPath i j) (vert i) (vert j) := by
    intro i j hij hlt
    rcases v8Graph_adj_lt_cases i j hij hlt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp00a
    · exact hp00b
    · exact (H'.path_valid 2 0).reverse
    · exact H'.path_valid 2 1
    · exact hp11b.reverse
    · exact hp11a.reverse
    · exact H'.path_valid 1 2
    · exact H'.path_valid 0 2
    · exact H'.path_valid 0 1
    · exact hQ
    · exact (H'.path_valid 1 0).reverse
    · exact H'.path_valid 2 2
  have hpath_symm : ∀ i j (h : v8Graph.Adj i j), path j i h.symm = (path i j h).reverse := by
    intro i j h
    have hne : i.val ≠ j.val := fun heq => h.ne (Fin.ext heq)
    by_cases hlt : i.val < j.val
    · have hgt : ¬ j.val < i.val := by omega
      simp only [path, hlt, hgt, ↓reduceIte]
    · have hgt : j.val < i.val := by omega
      simp only [path, hlt, hgt, ↓reduceIte, List.reverse_reverse]
  have hraw_mem_owner : ∀ i j : Fin 8, v8Graph.Adj i j → i.val < j.val → ∀ z ∈ rawPath i j,
      (v8EdgeOwner i j = none ∧ z ∈ Q) ∨
      (∃ r s, v8EdgeOwner i j = some (r, s) ∧ z ∈ H'.path r s) := by
    intro i j hij hlt z hz
    rcases v8Graph_adj_lt_cases i j hij hlt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨0, 0, rfl, hp00a_sub z hz⟩
    · exact Or.inr ⟨0, 0, rfl, hp00b_sub z hz⟩
    · exact Or.inr ⟨2, 0, rfl, List.mem_reverse.1 hz⟩
    · exact Or.inr ⟨2, 1, rfl, hz⟩
    · exact Or.inr ⟨1, 1, rfl, hp11b_sub z (List.mem_reverse.1 hz)⟩
    · exact Or.inr ⟨1, 1, rfl, hp11a_sub z (List.mem_reverse.1 hz)⟩
    · exact Or.inr ⟨1, 2, rfl, hz⟩
    · exact Or.inr ⟨0, 2, rfl, hz⟩
    · exact Or.inr ⟨0, 1, rfl, hz⟩
    · exact Or.inl ⟨rfl, hz⟩
    · exact Or.inr ⟨1, 0, rfl, List.mem_reverse.1 hz⟩
    · exact Or.inr ⟨2, 2, rfl, hz⟩
  have howner_symm : ∀ i j : Fin 8, v8EdgeOwner i j = v8EdgeOwner j i := by decide
  have hpath_mem_owner : ∀ i j (h : v8Graph.Adj i j) z, z ∈ path i j h →
      (v8EdgeOwner i j = none ∧ z ∈ Q) ∨
      (∃ r s, v8EdgeOwner i j = some (r, s) ∧ z ∈ H'.path r s) := by
    intro i j h z hz
    have hne : i.val ≠ j.val := fun heq => h.ne (Fin.ext heq)
    by_cases hlt : i.val < j.val
    · simp only [path, hlt, ↓reduceIte] at hz
      exact hraw_mem_owner i j h hlt z hz
    · have hgt : j.val < i.val := by omega
      simp only [path, hlt, ↓reduceIte, List.mem_reverse] at hz
      rw [howner_symm i j]
      exact hraw_mem_owner j i h.symm hgt z hz
  have hvert_disj_raw : ∀ i j : Fin 8, v8Graph.Adj i j → i.val < j.val →
      ∀ k : Fin 8, vert k ∈ rawPath i j → k = i ∨ k = j := by
    intro i j hij hlt k hk
    rcases hraw_mem_owner i j hij hlt (vert k) hk with ⟨hnone, hkQ⟩ | ⟨r, s, hsome, hkrs⟩
    · have hij15 : i = 1 ∧ j = 5 := by
        rcases v8EdgeOwner_none_iff i j hij hnone with h | ⟨rfl, rfl⟩
        · exact h
        · exact absurd hlt (by decide)
      rcases hij15 with ⟨rfl, rfl⟩
      by_contra hnot
      push Not at hnot
      have hne_u : vert k ≠ u := fun h => hnot.1 (hvert_inj h)
      have hne_v : vert k ≠ v := fun h => hnot.2 (hvert_inj h)
      have hmemV : vert k ∈ H'.verts := by
        fin_cases k
        · exact ⟨0, 0, (H'.path_valid 0 0).head_mem⟩
        · exact ⟨0, 0, hu'⟩
        · exact ⟨0, 0, (H'.path_valid 0 0).last_mem⟩
        · exact ⟨2, 0, (H'.path_valid 2 0).head_mem⟩
        · exact ⟨0, 1, (H'.path_valid 0 1).last_mem⟩
        · exact ⟨1, 1, hv'⟩
        · exact ⟨1, 0, (H'.path_valid 1 0).head_mem⟩
        · exact ⟨0, 2, (H'.path_valid 0 2).last_mem⟩
      exact hQint' (vert k) hkQ hne_u hne_v hmemV
    · -- vert k ∈ H'.path r s, where v8EdgeOwner i j = some (r, s)!
      have hfin := v8EdgeOwner_vert_iff i j hij hlt r s hsome k
      have hk_cond : (k = 0 ∧ r = 0) ∨ (k = 1 ∧ r = 0 ∧ s = 0) ∨ (k = 2 ∧ s = 0) ∨
          (k = 3 ∧ r = 2) ∨ (k = 4 ∧ s = 1) ∨ (k = 5 ∧ r = 1 ∧ s = 1) ∨ (k = 6 ∧ r = 1) ∨ (k = 7 ∧ s = 2) := by
        fin_cases k <;> simp only [vert] at hkrs
        · exact Or.inl ⟨rfl, (H'.intern_disj_a r s 0 hkrs).symm⟩
        · have := H'.intern_disj_path 0 0 r s u hu' hkrs hu_na hu_nb
          exact Or.inr (Or.inl ⟨rfl, this.1.symm, this.2.symm⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, (H'.intern_disj_b r s 0 hkrs).symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (H'.intern_disj_a r s 2 hkrs).symm⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (H'.intern_disj_b r s 1 hkrs).symm⟩))))
        · have := H'.intern_disj_path 1 1 r s v hv' hkrs hv_na hv_nb
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, this.1.symm, this.2.symm⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (H'.intern_disj_a r s 1 hkrs).symm⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (H'.intern_disj_b r s 2 hkrs).symm⟩))))))
      rcases hfin hk_cond with h | h | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr h
      · simp [rawPath, vert] at hk
        exact absurd (List.mem_cons.2 hk) (hp00_disj (H'.a 0) (by
          have hm := hp00a.head_mem
          simp only [List.mem_append, List.mem_singleton] at hm
          exact hm.resolve_right hua'.symm))
      · simp [rawPath, vert] at hk
        rcases hk with h1 | h2
        · exact absurd hp00b.last_mem (hp00_disj (H'.b 0) h1)
        · exact absurd h2.symm hub'
      · simp [rawPath, vert] at hk
        rcases hk with h2 | h1
        · exact absurd h2.symm hvb'
        · exact absurd hp11b.last_mem (hp11_disj (H'.b 1) h1)
      · simp [rawPath, vert] at hk
        exact absurd (List.mem_cons.2 hk.symm) (hp11_disj (H'.a 1) (by
          have hm := hp11a.head_mem
          simp only [List.mem_append, List.mem_singleton] at hm
          exact hm.resolve_right hva'.symm))
  refine ⟨{
    vert := vert
    vert_inj := hvert_inj
    path := path
    path_valid := fun i j h => by
      have hne : i.val ≠ j.val := fun heq => h.ne (Fin.ext heq)
      by_cases hlt : i.val < j.val
      · simp only [path, hlt, ↓reduceIte]; exact hraw_valid i j h hlt
      · have hgt : j.val < i.val := by omega
        simp only [path, hlt, ↓reduceIte]; exact (hraw_valid j i h.symm hgt).reverse
    path_symm := hpath_symm
    intern_disj_vert := fun i j h k hk => by
      have hne : i.val ≠ j.val := fun heq => h.ne (Fin.ext heq)
      by_cases hlt : i.val < j.val
      · simp only [path, hlt, ↓reduceIte] at hk; exact hvert_disj_raw i j h hlt k hk
      · have hgt : j.val < i.val := by omega
        simp only [path, hlt, ↓reduceIte, List.mem_reverse] at hk
        exact (hvert_disj_raw j i h.symm hgt k hk).symm
    intern_disj_path := fun i₁ j₁ h₁ i₂ j₂ h₂ x hx1 hx2 hnotv => by
      have hna : ∀ k, x ≠ H'.a k := fun k => by
        fin_cases k
        · exact hnotv 0
        · exact hnotv 6
        · exact hnotv 3
      have hnb : ∀ k, x ≠ H'.b k := fun k => by
        fin_cases k
        · exact hnotv 2
        · exact hnotv 4
        · exact hnotv 7
      have hne_u : x ≠ u := hnotv 1
      have hne_v : x ≠ v := hnotv 5
      rcases hpath_mem_owner i₁ j₁ h₁ x hx1 with ⟨h1n, hxQ1⟩ | ⟨r₁, s₁, h1s, hxrs1⟩ <;>
      rcases hpath_mem_owner i₂ j₂ h₂ x hx2 with ⟨h2n, hxQ2⟩ | ⟨r₂, s₂, h2s, hxrs2⟩
      · rcases v8EdgeOwner_none_iff i₁ j₁ h₁ h1n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases v8EdgeOwner_none_iff i₂ j₂ h₂ h2n with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact absurd ⟨r₂, s₂, hxrs2⟩ (hQint' x hxQ1 hne_u hne_v)
      · exact absurd ⟨r₁, s₁, hxrs1⟩ (hQint' x hxQ2 hne_u hne_v)
      · obtain ⟨hr, hs⟩ := H'.intern_disj_path r₁ s₁ r₂ s₂ x hxrs1 hxrs2 hna hnb
        subst hr; subst hs
        rcases v8EdgeOwner_same_iff i₁ j₁ i₂ j₂ h₁ h₂ r₁ s₁ h1s h2s with hsame | ⟨_, h00⟩ | ⟨_, h11⟩
        · exact hsame
        · exfalso
          have hmem_p00a_and_b : x ∈ p00₁ ++ [u] ∧ x ∈ u :: p00₂ := by
            rcases h00 with ⟨hA, hB⟩ | ⟨hB, hA⟩
            · constructor
              · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [path, rawPath] using hx1
                · simpa [path, rawPath, or_comm] using hx1
              · rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [path, rawPath] using hx2
                · simpa [path, rawPath, or_comm] using hx2
            · constructor
              · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [path, rawPath] using hx2
                · simpa [path, rawPath, or_comm] using hx2
              · rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [path, rawPath] using hx1
                · simpa [path, rawPath, or_comm] using hx1
          simp only [List.mem_append, List.mem_singleton] at hmem_p00a_and_b
          rcases hmem_p00a_and_b.1 with hx1' | hxu
          · exact hp00_disj x hx1' hmem_p00a_and_b.2
          · exact hne_u hxu
        · exfalso
          have hmem_p11a_and_b : x ∈ p11₁ ++ [v] ∧ x ∈ v :: p11₂ := by
            rcases h11 with ⟨hB, hA⟩ | ⟨hA, hB⟩
            · constructor
              · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [path, rawPath, or_comm] using hx2
                · simpa [path, rawPath] using hx2
              · rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [path, rawPath, or_comm] using hx1
                · simpa [path, rawPath] using hx1
            · constructor
              · rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [path, rawPath, or_comm] using hx1
                · simpa [path, rawPath] using hx1
              · rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [path, rawPath, or_comm] using hx2
                · simpa [path, rawPath] using hx2
          simp only [List.mem_append, List.mem_singleton] at hmem_p11a_and_b
          rcases hmem_p11a_and_b.1 with hx1' | hxv
          · exact hp11_disj x hx1' hmem_p11a_and_b.2
          · exact hne_v hxv
  }⟩

def CrossedOn {V : Type} {G : SimpleGraph V} (H : K33Subdivision G) (i j : Fin 3) (x y : V) : Prop :=
  x ∈ H.path i j ∧ y ∈ H.path i j ∧ x ≠ H.a i ∧ y ≠ H.b j ∧
  ∃ p₁ p₂ : List V, H.path i j = p₁ ++ x :: p₂ ∧ y ∈ x :: p₂

lemma path_split_not_crossed {V : Type} {G : SimpleGraph V} {p : List V} {a b : V}
    (hp : IsSimplePath G p a b) (hab : a ≠ b) (x y : V)
    (hxa : x ∈ p → x ≠ a) (hyb : y ∈ p → y ≠ b)
    (hnc : ¬ (x ∈ p ∧ y ∈ p ∧ ∃ p₁ p₂ : List V, p = p₁ ++ x :: p₂ ∧ y ∈ x :: p₂)) :
    ∃ L R : Set V,
      L ⊆ {z | z ∈ p} ∧ R ⊆ {z | z ∈ p} ∧
      a ∈ L ∧ b ∈ R ∧
      (G.induce L).Connected ∧ (G.induce R).Connected ∧
      Disjoint L R ∧ (∃ u ∈ L, ∃ v ∈ R, G.Adj u v) ∧
      (y ∈ p → y ∈ L) ∧ (x ∈ p → x ∈ R) := by
  by_cases hyp : y ∈ p
  · obtain ⟨p₁, p₂, w, heq, hp1, hyw, hp2, hdisj⟩ := hp.split_strict_suffix hyp (hyb hyp)
    refine ⟨{z | z ∈ p₁ ++ [y]}, {z | z ∈ p₂}, ?_, ?_, hp1.head_mem, hp2.last_mem,
      hp1.connected, hp2.connected, Set.disjoint_left.2 (fun z h1 h2 => hdisj z h1 h2),
      ⟨y, hp1.last_mem, w, hp2.head_mem, hyw⟩, fun _ => hp1.last_mem, ?_⟩
    · intro z hz
      rw [heq]; simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with h | rfl; exact List.mem_append_left _ h; exact List.mem_append_right _ List.mem_cons_self
    · intro z hz; rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem y hz)
    · intro hxp
      have hxp' : x ∈ p₁ ++ y :: p₂ := heq ▸ hxp
      simp only [List.mem_append, List.mem_cons] at hxp'
      rcases hxp' with hxp1 | rfl | hxp2
      · exfalso
        obtain ⟨q₁, q₂, hqeq⟩ := List.append_of_mem hxp1
        apply hnc
        refine ⟨hxp, hyp, q₁, q₂ ++ y :: p₂, ?_, ?_⟩
        · rw [heq, hqeq]; simp [List.append_assoc]
        · exact List.mem_cons_of_mem x (List.mem_append_right _ List.mem_cons_self)
      · exfalso
        exact hnc ⟨hxp, hyp, p₁, p₂, heq, List.mem_cons_self⟩
      · exact hxp2
  · obtain ⟨p₁, p₂, w, heq, hp1, haw, hp2, hdisj⟩ := hp.split_strict_suffix hp.head_mem hab
    have hp1_eq : p₁ = [] := by
      cases p₁ with
      | nil => rfl
      | cons c t =>
        have hh := hp1.2.2.1
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
        subst c
        have hnd := List.nodup_append.1 hp1.1
        exact absurd rfl (hnd.2.2 a List.mem_cons_self a (List.mem_singleton_self a))
    subst hp1_eq
    simp only [List.nil_append] at heq hdisj
    refine ⟨{a}, {z | z ∈ p₂}, ?_, ?_, Set.mem_singleton a, hp2.last_mem,
      connected_induce_singleton G a, hp2.connected,
      Set.disjoint_left.2 (fun z h1 h2 => hdisj z (List.mem_singleton.2 (Set.mem_singleton_iff.1 h1)) h2),
      ⟨a, Set.mem_singleton a, w, hp2.head_mem, haw⟩, fun h => absurd h hyp, ?_⟩
    · intro z hz; rw [Set.mem_singleton_iff.1 hz]; exact hp.head_mem
    · intro z hz; rw [heq]; exact List.mem_cons_of_mem a hz
    · intro hxp
      rw [heq] at hxp
      rcases List.mem_cons.1 hxp with rfl | hxp2
      · exact absurd rfl (hxa (by rw [heq]; exact List.mem_cons_self))
      · exact hxp2

lemma tk33_crossed_00_gives_k5 {V : Type} {G : SimpleGraph V} (H : K33Subdivision G)
    (hnov8 : ¬ Nonempty (V8Subdivision G))
    (x₁ x₂ y₁ y₂ : V)
    (hx₂ : x₂ ∈ H.starB 1) (hy₂ : y₂ ∈ H.starA 1)
    (hcross : CrossedOn H 0 0 x₁ y₁)
    (QB : List V) (hQB : IsSimplePath G QB x₁ x₂) (hQBint : ∀ z ∈ QB, z ≠ x₁ → z ≠ x₂ → z ∉ H.verts)
    (QA : List V) (hQA : IsSimplePath G QA y₁ y₂) (hQAint : ∀ z ∈ QA, z ≠ y₁ → z ≠ y₂ → z ∉ H.verts) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
  obtain ⟨hx1_00, hy1_00, hx1_na0, hy1_nb0, p₁, r, hp00_eq, hy1_xr⟩ := hcross
  have hx1_nb0 : x₁ ≠ H.b 0 := by
    intro rfl
    have hnd := (H.path_valid 0 0).1
    rw [hp00_eq, List.nodup_append] at hnd
    have hr_nil : r = [] := by
      cases r with
      | nil => rfl
      | cons c t =>
        have hlast := (H.path_valid 0 0).2.2.2
        rw [hp00_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
        have hb_in : H.b 0 ∈ c :: t := by
          have : (c :: t).getLast? = some (H.b 0) := by simpa using hlast
          exact List.mem_of_getLast? this
        exact absurd hb_in (List.nodup_cons.1 hnd.2.1).1
    subst hr_nil
    simp only [List.mem_singleton] at hy1_xr
    exact hy1_nb0 hy1_xr
  have hy1_na0 : y₁ ≠ H.a 0 := by
    intro rfl
    have hhead := (H.path_valid 0 0).2.2.1
    rw [hp00_eq] at hhead
    cases p₁ with
    | nil => simp at hhead; exact hx1_na0 hhead
    | cons c t =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead
      subst c
      have hnd := (H.path_valid 0 0).1
      rw [hp00_eq, List.nodup_append] at hnd
      exact hnd.2.2 (H.a 0) List.mem_cons_self (H.a 0) hy1_xr rfl
  -- By No-V8, x2 must lie on H.path 0 1 \ {a 0}, and y2 must lie on H.path 1 0 \ {b 0}!
  have hx2_01 : x₂ ∈ H.path 0 1 ∧ x₂ ≠ H.a 0 := by
    obtain ⟨i, hx2_i1, hx2_nai⟩ := hx₂
    by_cases hx2_b1 : x₂ = H.b 1
    · subst hx2_b1
      exact ⟨(H.path_valid 0 1).last_mem, (H.ab_disj 0 1).symm⟩
    · by_cases hi0 : i = 0
      · subst hi0; exact ⟨hx2_i1, hx2_nai⟩
      · exfalso
        exact hnov8 (tk33_cross_path_gives_v8 H 0 i 0 1 (Ne.symm hi0) (by decide)
          x₁ x₂ hx1_00 hx1_na0 hx1_nb0 hx2_i1 hx2_nai hx2_b1 QB hQB hQBint)
  have hy2_10 : y₂ ∈ H.path 1 0 ∧ y₂ ≠ H.b 0 := by
    obtain ⟨j, hy2_1j, hy2_nbj⟩ := hy₂
    by_cases hy2_a1 : y₂ = H.a 1
    · subst hy2_a1
      exact ⟨(H.path_valid 1 0).head_mem, H.ab_disj 1 0⟩
    · by_cases hj0 : j = 0
      · subst hj0; exact ⟨hy2_1j, hy2_nbj⟩
      · exfalso
        exact hnov8 (tk33_cross_path_gives_v8 H 0 1 0 j (by decide) (Ne.symm hj0)
          y₁ y₂ hy1_00 hy1_na0 hy1_nb0 hy2_1j hy2_a1 hy2_nbj QA hQA hQAint)
  -- Split H.path 0 0 at x1 (strict prefix p1, last w1 adj x1), then split x1 :: r at y1 (strict suffix p3, head w2 adj y1)
  obtain ⟨p₁', r', w1, hp00_eq1, hp1_sp, hw1x1, hxr_sp, hp1_disj⟩ :=
    (H.path_valid 0 0).split_strict_prefix hx1_00 hx1_na0
  have hy1_in_xr' : y₁ ∈ x₁ :: r' := by
    have h1 : y₁ ∈ H.path 0 0 := hy1_00
    rw [hp00_eq1] at h1
    rcases List.mem_append.1 h1 with hy1p1 | hy1xr'
    · exfalso
      -- p1' = p1 because x1 appears once in H.path 0 0!
      have hnd := (H.path_valid 0 0).1
      rw [hp00_eq] at hp00_eq1
      -- Actually, simpler: both decompositions split at x1, so p1' = p1 and r' = r!
      have hp1_eq_p1' : p₁ = p₁' := by
        have hx1_not_p1 : x₁ ∉ p₁ := fun h =>
          (List.nodup_append.1 (hp00_eq ▸ hnd)).2.2 x₁ h x₁ List.mem_cons_self rfl
        have hx1_not_p1' : x₁ ∉ p₁' := fun h => hp1_disj x₁ h List.mem_cons_self
        have hlen : p₁.length = p₁'.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (p₁ ++ x₁ :: r)[p₁.length]? = some x₁ := by simp
            rw [hp00_eq1] at this
            have hmem : x₁ ∈ p₁' := by
              rw [List.getElem?_append_left hlt] at this
              exact List.mem_of_getElem? this
            exact hx1_not_p1' hmem
          · have : (p₁' ++ x₁ :: r')[p₁'.length]? = some x₁ := by simp
            rw [← hp00_eq1] at this
            have hmem : x₁ ∈ p₁ := by
              rw [List.getElem?_append_left hgt] at this
              exact List.mem_of_getElem? this
            exact hx1_not_p1 hmem
        exact (List.append_inj hp00_eq1 hlen).1
      subst hp1_eq_p1'
      have hr_eq : r = r' := List.cons.inj (List.append_cancel_left hp00_eq1) |>.2
      subst hr_eq
      exact hp1_disj y₁ hy1p1 hy1_xr
    · exact hy1xr'
  obtain ⟨qMid, p₃, w2, hxr_eq, hmid_sp, hy1w2, hp3_sp, hmid_disj⟩ :=
    hxr_sp.split_strict_suffix hy1_in_xr' hy1_nb0
  -- Split H.path 0 1 at x2 (strict prefix before x2, suffix from x2)
  obtain ⟨q01_L, q01_R, w01, h01_eq, hq01L, hw01x2, hq01R, hq01_disj⟩ :=
    (H.path_valid 0 1).split_strict_prefix hx2_01.1 hx2_01.2
  -- Split H.path 1 0 at y2 (prefix through y2, strict suffix after y2)
  obtain ⟨q10_L, q10_R, w10, h10_eq, hq10L, hy2w10, hq10R, hq10_disj⟩ :=
    (H.path_valid 1 0).split_strict_suffix hy2_10.1 hy2_10.2
  -- Split remaining 4 paths: P22, P12, P21, P11
  obtain ⟨q22_L, q22_R, w22, h22_eq, hq22L, ha2w22, hq22R, hq22_disj⟩ :=
    (H.path_valid 2 2).split_strict_suffix (H.path_valid 2 2).head_mem (H.ab_disj 2 2)
  obtain ⟨q12_L, q12_R, w12, h12_eq, hq12L, ha1w12, hq12R, hq12_disj⟩ :=
    (H.path_valid 1 2).split_strict_suffix (H.path_valid 1 2).head_mem (H.ab_disj 1 2)
  obtain ⟨q21_L, q21_R, w21, h21_eq, hq21L, hw21b1, hq21R, hq21_disj⟩ :=
    (H.path_valid 2 1).split_strict_prefix (H.path_valid 2 1).last_mem (H.ab_disj 2 1).symm
  obtain ⟨q11_L, q11_R, w11, h11_eq, hq11L, hw11b1, hq11R, hq11_disj⟩ :=
    (H.path_valid 1 1).split_strict_prefix (H.path_valid 1 1).last_mem (H.ab_disj 1 1).symm
  -- Define the 5 bags!
  let QAint : Set V := {z | z ∈ QA ∧ z ≠ y₁ ∧ z ≠ y₂}
  let QBint : Set V := {z | z ∈ QB ∧ z ≠ x₁ ∧ z ≠ x₂}
  let B0 : Set V := {z | z ∈ qMid ++ [y₁]} ∪ QAint ∪ QBint
  let B1 : Set V := {z | z ∈ p₁'} ∪ {z | z ∈ H.path 0 2} ∪ {z | z ∈ q22_R} ∪ {z | z ∈ q12_R} ∪ {z | z ∈ q01_L}
  let B2 : Set V := {z | z ∈ p₃} ∪ {z | z ∈ H.path 2 0} ∪ {z | z ∈ q21_L} ∪ {z | z ∈ q10_R}
  let B3 : Set V := {z | z ∈ q10_L ++ [y₂]} ∪ {z | z ∈ q11_L}
  let B4 : Set V := {z | z ∈ x₂ :: q01_R}
  -- First check x1 ≠ x2 and y1 ≠ y2
  have hx12 : x₁ ≠ x₂ := fun h => by
    have := H.intern_disj_path 0 0 0 1 x₁ hx1_00 (h ▸ hx2_01.1)
      (fun k hk => hx1_na0 (by rw [hk, H.intern_disj_a 0 0 k (hk ▸ hx1_00)]))
      (fun k hk => hx1_nb0 (by rw [hk, H.intern_disj_b 0 0 k (hk ▸ hx1_00)]))
    exact absurd this.2 (by decide)
  have hy12 : y₁ ≠ y₂ := fun h => by
    have := H.intern_disj_path 0 0 1 0 y₁ hy1_00 (h ▸ hy2_10.1)
      (fun k hk => hy1_na0 (by rw [hk, H.intern_disj_a 0 0 k (hk ▸ hy1_00)]))
      (fun k hk => hy1_nb0 (by rw [hk, H.intern_disj_b 0 0 k (hk ▸ hy1_00)]))
    exact absurd this.1 (by decide)
  -- Membership helpers in H.verts
  have hmid_sub00 : ∀ z ∈ qMid ++ [y₁], z ∈ H.path 0 0 := fun z hz => by
    rw [hp00_eq1]; apply List.mem_append_right; rw [hxr_eq]
    simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h | rfl; exact List.mem_append_left _ h; exact List.mem_append_right _ List.mem_cons_self
  have hp1'_sub00 : ∀ z ∈ p₁', z ∈ H.path 0 0 := fun z hz => by rw [hp00_eq1]; exact List.mem_append_left _ hz
  have hp3_sub00 : ∀ z ∈ p₃, z ∈ H.path 0 0 := fun z hz => by
    rw [hp00_eq1]; apply List.mem_append_right; rw [hxr_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem y₁ hz)
  have hq01L_sub : ∀ z ∈ q01_L, z ∈ H.path 0 1 := fun z hz => by rw [h01_eq]; exact List.mem_append_left _ hz
  have hq01R_sub : ∀ z ∈ x₂ :: q01_R, z ∈ H.path 0 1 := fun z hz => by rw [h01_eq]; exact List.mem_append_right _ hz
  have hq10L_sub : ∀ z ∈ q10_L ++ [y₂], z ∈ H.path 1 0 := fun z hz => by
    rw [h10_eq]; simp only [List.mem_append, List.mem_singleton] at hz
    rcases hz with h | rfl; exact List.mem_append_left _ h; exact List.mem_append_right _ List.mem_cons_self
  have hq10R_sub : ∀ z ∈ q10_R, z ∈ H.path 1 0 := fun z hz => by rw [h10_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem y₂ hz)
  have hq22R_sub : ∀ z ∈ q22_R, z ∈ H.path 2 2 := fun z hz => by rw [h22_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem (H.a 2) hz)
  have hq12R_sub : ∀ z ∈ q12_R, z ∈ H.path 1 2 := fun z hz => by rw [h12_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem (H.a 1) hz)
  have hq21L_sub : ∀ z ∈ q21_L, z ∈ H.path 2 1 := fun z hz => by rw [h21_eq]; exact List.mem_append_left _ hz
  have hq11L_sub : ∀ z ∈ q11_L, z ∈ H.path 1 1 := fun z hz => by rw [h11_eq]; exact List.mem_append_left _ hz
  -- Helper: which vertices of H.verts belong to which bag!
  -- Actually, assign each piece to its bag and check pairwise disjointness cleanly via H.intern_disj_a/b/path!
  have hnot_ab_mid : ∀ z ∈ qMid ++ [y₁], (∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) := by
    intro z hz
    constructor
    · intro k rfl
      have hk0 := H.intern_disj_a 0 0 k (hmid_sub00 (H.a k) hz)
      subst hk0
      have h1 : H.a 0 ∈ x₁ :: r' := by
        rw [hxr_eq]
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with h | h
        · exact List.mem_append_left _ h
        · rw [h]; exact List.mem_append_right _ List.mem_cons_self
      exact hp1_disj (H.a 0) hp1_sp.head_mem h1
    · intro k rfl
      have hk0 := H.intern_disj_b 0 0 k (hmid_sub00 (H.b k) hz)
      subst hk0
      exact hmid_disj (H.b 0) hz hp3_sp.last_mem
  have hB0_conn : (G.induce B0).Connected := by
    have hc1 : (G.induce ({z | z ∈ qMid ++ [y₁]} ∪ QAint)).Connected := by
      rcases hQA.interior_props hy12 with ⟨hemp, _⟩ | ⟨q, q1, _, hq, hy1q1, _, hqeq⟩
      · rw [show QAint = ∅ from hemp, Set.union_empty]; exact hmid_sp.connected
      · rw [show QAint = {z | z ∈ q} from hqeq]
        exact connected_induce_union_of_adj hmid_sp.connected hq.connected hmid_sp.last_mem hq.head_mem hy1q1
    rcases hQB.interior_props hx12 with ⟨hemp, _⟩ | ⟨q, q1, _, hq, hx1q1, _, hqeq⟩
    · rw [show B0 = ({z | z ∈ qMid ++ [y₁]} ∪ QAint) ∪ ∅ from by dsimp only [B0, QBint]; rw [hemp], Set.union_empty]
      exact hc1
    · rw [show B0 = ({z | z ∈ qMid ++ [y₁]} ∪ QAint) ∪ {z | z ∈ q} from by dsimp only [B0, QBint]; rw [hqeq]]
      exact connected_induce_union_of_adj hc1 hq.connected (Or.inl hmid_sp.head_mem) hq.head_mem hx1q1
  have hB1_conn : (G.induce B1).Connected := by
    have hc1 : (G.induce ({z | z ∈ p₁'} ∪ {z | z ∈ H.path 0 2})).Connected :=
      connected_induce_union_of_inter hp1_sp.connected (H.path_valid 0 2).connected
        hp1_sp.head_mem (H.path_valid 0 2).head_mem
    have hc2 : (G.induce ({z | z ∈ p₁'} ∪ {z | z ∈ H.path 0 2} ∪ {z | z ∈ q22_R})).Connected :=
      connected_induce_union_of_inter hc1 hq22R.connected
        (Or.inr (H.path_valid 0 2).last_mem) hq22R.last_mem
    have hc3 : (G.induce ({z | z ∈ p₁'} ∪ {z | z ∈ H.path 0 2} ∪ {z | z ∈ q22_R} ∪ {z | z ∈ q12_R})).Connected :=
      connected_induce_union_of_inter hc2 hq12R.connected
        (Or.inl (Or.inr (H.path_valid 0 2).last_mem)) hq12R.last_mem
    exact connected_induce_union_of_inter hc3 hq01L.connected
      (Or.inl (Or.inl (Or.inl hp1_sp.head_mem))) hq01L.head_mem
  have hB2_conn : (G.induce B2).Connected := by
    have hc1 : (G.induce ({z | z ∈ p₃} ∪ {z | z ∈ H.path 2 0})).Connected :=
      connected_induce_union_of_inter hp3_sp.connected (H.path_valid 2 0).connected
        hp3_sp.last_mem (H.path_valid 2 0).last_mem
    have hc2 : (G.induce ({z | z ∈ p₃} ∪ {z | z ∈ H.path 2 0} ∪ {z | z ∈ q21_L})).Connected :=
      connected_induce_union_of_inter hc1 hq21L.connected
        (Or.inr (H.path_valid 2 0).head_mem) hq21L.head_mem
    exact connected_induce_union_of_inter hc2 hq10R.connected
      (Or.inl (Or.inl hp3_sp.last_mem)) hq10R.last_mem
  have hB3_conn : (G.induce B3).Connected :=
    connected_induce_union_of_inter hq10L.connected hq11L.connected hq10L.head_mem hq11L.head_mem
  have hB4_conn : (G.induce B4).Connected := hq01R.connected
  -- Clean disjointness via a labeling map `bagOf : V → Fin 5`!
  -- Wait: if we prove EVERY z ∈ B k satisfies `z ∈ B0 → ...`? Even easier: direct pairwise disjointness lemma!
  have hB1_subV : B1 ⊆ H.verts := by
    intro z hz
    rcases hz with (((h | h) | h) | h) | h
    · exact ⟨0, 0, hp1'_sub00 z h⟩
    · exact ⟨0, 2, h⟩
    · exact ⟨2, 2, hq22R_sub z h⟩
    · exact ⟨1, 2, hq12R_sub z h⟩
    · exact ⟨0, 1, hq01L_sub z h⟩
  have hB2_subV : B2 ⊆ H.verts := by
    intro z hz
    rcases hz with ((h | h) | h) | h
    · exact ⟨0, 0, hp3_sub00 z h⟩
    · exact ⟨2, 0, h⟩
    · exact ⟨2, 1, hq21L_sub z h⟩
    · exact ⟨1, 0, hq10R_sub z h⟩
  have hB3_subV : B3 ⊆ H.verts := by
    intro z hz
    rcases hz with h | h
    · exact ⟨1, 0, hq10L_sub z h⟩
    · exact ⟨1, 1, hq11L_sub z h⟩
  have hB4_subV : B4 ⊆ H.verts := fun z hz => ⟨0, 1, hq01R_sub z hz⟩
  -- For any z ∈ H.verts, classify which (B0..B4) can contain z!
  have hB0_not_other : ∀ z ∈ B0, z ∉ B1 ∧ z ∉ B2 ∧ z ∉ B3 ∧ z ∉ B4 := by
    intro z hz0
    rcases hz0 with (hzmid | hzQA) | hzQB
    · obtain ⟨hna, hnb⟩ := hnot_ab_mid z hzmid
      have h00 := hmid_sub00 z hzmid
      have hnot_other_path : ∀ i j, (i, j) ≠ (0, 0) → z ∉ H.path i j := fun i j hne hz =>
        hne (Prod.ext (H.intern_disj_path 0 0 i j z h00 hz hna hnb).1.symm
          (H.intern_disj_path 0 0 i j z h00 hz hna hnb).2.symm)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ((((h | h) | h) | h) | h)
        · exact hp1_disj z h (by
            rw [hxr_eq]; simp only [List.mem_append, List.mem_singleton] at hzmid
            rcases hzmid with h1 | rfl; exact List.mem_append_left _ h1; exact List.mem_append_right _ List.mem_cons_self)
        · exact hnot_other_path 0 2 (by decide) h
        · exact hnot_other_path 2 2 (by decide) (hq22R_sub z h)
        · exact hnot_other_path 1 2 (by decide) (hq12R_sub z h)
        · exact hnot_other_path 0 1 (by decide) (hq01L_sub z h)
      · rintro (((h | h) | h) | h)
        · exact hmid_disj z hzmid h
        · exact hnot_other_path 2 0 (by decide) h
        · exact hnot_other_path 2 1 (by decide) (hq21L_sub z h)
        · exact hnot_other_path 1 0 (by decide) (hq10R_sub z h)
      · rintro (h | h)
        · exact hnot_other_path 1 0 (by decide) (hq10L_sub z h)
        · exact hnot_other_path 1 1 (by decide) (hq11L_sub z h)
      · intro h; exact hnot_other_path 0 1 (by decide) (hq01R_sub z h)
    · have hnv := hQAint z hzQA.1 hzQA.2.1 hzQA.2.2
      exact ⟨fun h => hnv (hB1_subV h), fun h => hnv (hB2_subV h), fun h => hnv (hB3_subV h), fun h => hnv (hB4_subV h)⟩
    · have hnv := hQBint z hzQB.1 hzQB.2.1 hzQB.2.2
      exact ⟨fun h => hnv (hB1_subV h), fun h => hnv (hB2_subV h), fun h => hnv (hB3_subV h), fun h => hnv (hB4_subV h)⟩
  -- For B1..B4, classify every vertex in each bag by its (a/b/path) membership!
  have hB1_tag : ∀ z ∈ B1, z = H.a 0 ∨ z = H.b 2 ∨
      ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧
        (z ∈ p₁' ∨ z ∈ H.path 0 2 ∨ z ∈ H.path 2 2 ∨ z ∈ H.path 1 2 ∨ z ∈ q01_L)) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha
      rcases hz with ((((h | h) | h) | h) | h)
      · exact Or.inl (congrArg H.a (H.intern_disj_a 0 0 k (hp1'_sub00 _ h)))
      · exact Or.inl (congrArg H.a (H.intern_disj_a 0 2 k h))
      · have hk2 := H.intern_disj_a 2 2 k (hq22R_sub _ h); subst hk2
        exact absurd h (hq22_disj (H.a 2) (by simp))
      · have hk1 := H.intern_disj_a 1 2 k (hq12R_sub _ h); subst hk1
        exact absurd h (hq12_disj (H.a 1) (by simp))
      · exact Or.inl (congrArg H.a (H.intern_disj_a 0 1 k (hq01L_sub _ h)))
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb
        rcases hz with ((((h | h) | h) | h) | h)
        · have hk0 := H.intern_disj_b 0 0 k (hp1'_sub00 _ h); subst hk0
          exact absurd hxr_sp.last_mem (hp1_disj (H.b 0) h)
        · exact Or.inr (Or.inl (congrArg H.b (H.intern_disj_b 0 2 k h)))
        · exact Or.inr (Or.inl (congrArg H.b (H.intern_disj_b 2 2 k (hq22R_sub _ h))))
        · exact Or.inr (Or.inl (congrArg H.b (H.intern_disj_b 1 2 k (hq12R_sub _ h))))
        · have hk1 := H.intern_disj_b 0 1 k (hq01L_sub _ h); subst hk1
          exact absurd hq01R.last_mem (hq01_disj (H.b 1) h)
      · push Not at ha hb
        refine Or.inr (Or.inr ⟨ha, hb, ?_⟩)
        rcases hz with ((((h | h) | h) | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (hq22R_sub z h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hq12R_sub z h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hB2_tag : ∀ z ∈ B2, z = H.b 0 ∨ z = H.a 2 ∨
      ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧
        (z ∈ p₃ ∨ z ∈ H.path 2 0 ∨ z ∈ H.path 2 1 ∨ z ∈ q10_R)) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha
      rcases hz with (((h | h) | h) | h)
      · have hk0 := H.intern_disj_a 0 0 k (hp3_sub00 _ h); subst hk0
        exact absurd (by rw [hxr_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem y₁ h))
          (hp1_disj (H.a 0) hp1_sp.head_mem)
      · exact Or.inr (Or.inl (congrArg H.a (H.intern_disj_a 2 0 k h)))
      · exact Or.inr (Or.inl (congrArg H.a (H.intern_disj_a 2 1 k (hq21L_sub _ h))))
      · have hk1 := H.intern_disj_a 1 0 k (hq10R_sub _ h); subst hk1
        exact absurd h (hq10_disj (H.a 1) hq10L.head_mem)
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb
        rcases hz with (((h | h) | h) | h)
        · exact Or.inl (congrArg H.b (H.intern_disj_b 0 0 k (hp3_sub00 _ h)))
        · exact Or.inl (congrArg H.b (H.intern_disj_b 2 0 k h))
        · have hk1 := H.intern_disj_b 2 1 k (hq21L_sub _ h); subst hk1
          exact absurd hq21R.last_mem (hq21_disj (H.b 1) h)
        · exact Or.inl (congrArg H.b (H.intern_disj_b 1 0 k (hq10R_sub _ h)))
      · push Not at ha hb
        refine Or.inr (Or.inr ⟨ha, hb, ?_⟩)
        rcases hz with (((h | h) | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (hq21L_sub z h)))
        · exact Or.inr (Or.inr (Or.inr h))
  have hB3_tag : ∀ z ∈ B3, z = H.a 1 ∨
      ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧ (z ∈ q10_L ++ [y₂] ∨ z ∈ H.path 1 1)) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha
      rcases hz with h | h
      · exact Or.inl (congrArg H.a (H.intern_disj_a 1 0 k (hq10L_sub _ h)))
      · exact Or.inl (congrArg H.a (H.intern_disj_a 1 1 k (hq11L_sub _ h)))
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb
        rcases hz with h | h
        · have hk0 := H.intern_disj_b 1 0 k (hq10L_sub _ h); subst hk0
          exact absurd hq10R.last_mem (hq10_disj (H.b 0) h)
        · have hk1 := H.intern_disj_b 1 1 k (hq11L_sub _ h); subst hk1
          exact absurd hq11R.last_mem (hq11_disj (H.b 1) h)
      · push Not at ha hb
        refine Or.inr ⟨ha, hb, ?_⟩
        rcases hz with h | h
        · exact Or.inl h
        · exact Or.inr (hq11L_sub z h)
  have hB4_tag : ∀ z ∈ B4, z = H.b 1 ∨
      ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧ z ∈ x₂ :: q01_R) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha
      have hk0 := H.intern_disj_a 0 1 k (hq01R_sub _ hz); subst hk0
      exact absurd hz (hq01_disj (H.a 0) hq01L.head_mem)
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb
        exact Or.inl (congrArg H.b (H.intern_disj_b 0 1 k (hq01R_sub _ hz)))
      · push Not at ha hb
        exact Or.inr ⟨ha, hb, hz⟩
  -- Pairwise disjointness among B1, B2, B3, B4
  have hdisj12 : Disjoint B1 B2 := Set.disjoint_left.2 (fun z hz1 hz2 => by
    have t1 := hB1_tag z hz1; have t2 := hB2_tag z hz2
    rcases t1 with rfl | rfl | ⟨hna, hnb, h1⟩ <;>
    rcases t2 with h2 | h2 | ⟨hna2, hnb2, h2⟩
    · exact H.ab_disj 0 0 h2
    · exact absurd (H.a_inj h2) (by decide)
    · exact hna2 0 rfl
    · exact absurd (H.b_inj h2) (by decide)
    · exact H.ab_disj 2 2 h2.symm
    · exact hnb2 2 rfl
    · exact hnb 0 h2
    · exact hna 2 h2
    · rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2
      · exact hp1_disj z h1 (by rw [hxr_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem y₁ h2))
      · exact absurd (H.intern_disj_path 0 0 2 0 z (hp1'_sub00 z h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 0 2 1 z (hp1'_sub00 z h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 0 1 0 z (hp1'_sub00 z h1) (hq10R_sub z h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 0 0 z h1 (hp3_sub00 z h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 2 2 0 z h1 h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 2 1 z h1 h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 1 0 z h1 (hq10R_sub z h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 2 0 0 z h1 (hp3_sub00 z h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 2 2 0 z h1 h2 hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 2 2 2 1 z h1 h2 hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 2 2 1 0 z h1 (hq10R_sub z h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 0 0 z h1 (hp3_sub00 z h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 2 0 z h1 h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 2 1 z h1 h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 1 0 z h1 (hq10R_sub z h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 1 0 0 z (hq01L_sub z h1) (hp3_sub00 z h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 1 2 0 z (hq01L_sub z h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 2 1 z (hq01L_sub z h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 1 0 z (hq01L_sub z h1) (hq10R_sub z h2) hna hnb).1 (by decide))
  have hdisj13 : Disjoint B1 B3 := Set.disjoint_left.2 (fun z hz1 hz3 => by
    have t1 := hB1_tag z hz1; have t3 := hB3_tag z hz3
    rcases t1 with rfl | rfl | ⟨hna, hnb, h1⟩ <;>
    rcases t3 with h3 | ⟨hna3, hnb3, h3⟩
    · exact absurd (H.a_inj h3) (by decide)
    · exact hna3 0 rfl
    · exact H.ab_disj 1 2 h3.symm
    · exact hnb3 2 rfl
    · exact hna 1 h3
    · rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h3 with h3 | h3
      · exact absurd (H.intern_disj_path 0 0 1 0 z (hp1'_sub00 z h1) (hq10L_sub z h3) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 0 1 1 z (hp1'_sub00 z h1) h3 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 1 0 z h1 (hq10L_sub z h3) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 1 1 z h1 h3 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 2 1 0 z h1 (hq10L_sub z h3) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 2 1 1 z h1 h3 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 1 0 z h1 (hq10L_sub z h3) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 1 2 1 1 z h1 h3 hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 1 1 0 z (hq01L_sub z h1) (hq10L_sub z h3) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 1 1 z (hq01L_sub z h1) h3 hna hnb).1 (by decide))
  have hdisj14 : Disjoint B1 B4 := Set.disjoint_left.2 (fun z hz1 hz4 => by
    have t1 := hB1_tag z hz1; have t4 := hB4_tag z hz4
    rcases t1 with rfl | rfl | ⟨hna, hnb, h1⟩ <;>
    rcases t4 with h4 | ⟨hna4, hnb4, h4⟩
    · exact H.ab_disj 0 1 h4
    · exact hna4 0 rfl
    · exact absurd (H.b_inj h4) (by decide)
    · exact hnb4 2 rfl
    · exact hnb 1 h4
    · rcases h1 with h1 | h1 | h1 | h1 | h1
      · exact absurd (H.intern_disj_path 0 0 0 1 z (hp1'_sub00 z h1) (hq01R_sub z h4) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 2 0 1 z h1 (hq01R_sub z h4) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 2 2 0 1 z h1 (hq01R_sub z h4) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 0 1 z h1 (hq01R_sub z h4) hna hnb).1 (by decide)
      · exact hq01_disj z h1 h4)
  have hdisj23 : Disjoint B2 B3 := Set.disjoint_left.2 (fun z hz2 hz3 => by
    have t2 := hB2_tag z hz2; have t3 := hB3_tag z hz3
    rcases t2 with rfl | rfl | ⟨hna, hnb, h2⟩ <;>
    rcases t3 with h3 | ⟨hna3, hnb3, h3⟩
    · exact H.ab_disj 1 0 h3.symm
    · exact hnb3 0 rfl
    · exact absurd (H.a_inj h3) (by decide)
    · exact hna3 2 rfl
    · exact hna 1 h3
    · rcases h2 with h2 | h2 | h2 | h2 <;> rcases h3 with h3 | h3
      · exact absurd (H.intern_disj_path 0 0 1 0 z (hp3_sub00 z h2) (hq10L_sub z h3) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 0 1 1 z (hp3_sub00 z h2) h3 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 0 1 0 z h2 (hq10L_sub z h3) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 0 1 1 z h2 h3 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 1 1 0 z h2 (hq10L_sub z h3) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 1 1 1 z h2 h3 hna hnb).1 (by decide)
      · exact hq10_disj z h3 h2
      · exact absurd (H.intern_disj_path 1 0 1 1 z (hq10R_sub z h2) h3 hna hnb).2 (by decide))
  have hdisj24 : Disjoint B2 B4 := Set.disjoint_left.2 (fun z hz2 hz4 => by
    have t2 := hB2_tag z hz2; have t4 := hB4_tag z hz4
    rcases t2 with rfl | rfl | ⟨hna, hnb, h2⟩ <;>
    rcases t4 with h4 | ⟨hna4, hnb4, h4⟩
    · exact absurd (H.b_inj h4) (by decide)
    · exact hnb4 0 rfl
    · exact H.ab_disj 2 1 h4
    · exact hna4 2 rfl
    · exact hnb 1 h4
    · rcases h2 with h2 | h2 | h2 | h2
      · exact absurd (H.intern_disj_path 0 0 0 1 z (hp3_sub00 z h2) (hq01R_sub z h4) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 2 0 0 1 z h2 (hq01R_sub z h4) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 1 0 1 z h2 (hq01R_sub z h4) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 0 0 1 z (hq10R_sub z h2) (hq01R_sub z h4) hna hnb).1 (by decide))
  have hdisj34 : Disjoint B3 B4 := Set.disjoint_left.2 (fun z hz3 hz4 => by
    have t3 := hB3_tag z hz3; have t4 := hB4_tag z hz4
    rcases t3 with rfl | ⟨hna, hnb, h3⟩ <;>
    rcases t4 with h4 | ⟨hna4, hnb4, h4⟩
    · exact H.ab_disj 1 1 h4
    · exact hna4 1 rfl
    · exact hnb 1 h4
    · rcases h3 with h3 | h3
      · exact absurd (H.intern_disj_path 1 0 0 1 z (hq10L_sub z h3) (hq01R_sub z h4) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 1 0 1 z h3 (hq01R_sub z h4) hna hnb).1 (by decide))
  -- Edges between B0..B4!
  have he01 : ∃ u ∈ B0, ∃ v ∈ B1, G.Adj u v :=
    ⟨x₁, Or.inl (Or.inl hmid_sp.head_mem), w1, Or.inl (Or.inl (Or.inl (Or.inl hp1_sp.last_mem))), hw1x1.symm⟩
  have he02 : ∃ u ∈ B0, ∃ v ∈ B2, G.Adj u v :=
    ⟨y₁, Or.inl (Or.inl hmid_sp.last_mem), w2, Or.inl (Or.inl (Or.inl hp3_sp.head_mem)), hy1w2⟩
  have he03 : ∃ u ∈ B0, ∃ v ∈ B3, G.Adj u v := by
    rcases hQA.interior_props hy12 with ⟨_, hy12_adj⟩ | ⟨q, _, q2, hq, _, hq2y2, hqeq⟩
    · exact ⟨y₁, Or.inl (Or.inl hmid_sp.last_mem), y₂, Or.inl hq10L.last_mem, hy12_adj⟩
    · have hq2A : q2 ∈ QAint := by show q2 ∈ {z | z ∈ QA ∧ z ≠ y₁ ∧ z ≠ y₂}; rw [hqeq]; exact hq.last_mem
      exact ⟨q2, Or.inl (Or.inr hq2A), y₂, Or.inl hq10L.last_mem, hq2y2⟩
  have he04 : ∃ u ∈ B0, ∃ v ∈ B4, G.Adj u v := by
    rcases hQB.interior_props hx12 with ⟨_, hx12_adj⟩ | ⟨q, _, q2, hq, _, hq2x2, hqeq⟩
    · exact ⟨x₁, Or.inl (Or.inl hmid_sp.head_mem), x₂, hq01R.head_mem, hx12_adj⟩
    · have hq2B : q2 ∈ QBint := by show q2 ∈ {z | z ∈ QB ∧ z ≠ x₁ ∧ z ≠ x₂}; rw [hqeq]; exact hq.last_mem
      exact ⟨q2, Or.inr hq2B, x₂, hq01R.head_mem, hq2x2⟩
  have he12 : ∃ u ∈ B1, ∃ v ∈ B2, G.Adj u v :=
    ⟨w22, Or.inl (Or.inl (Or.inr hq22R.head_mem)), H.a 2, Or.inl (Or.inl (Or.inr (H.path_valid 2 0).head_mem)), ha2w22.symm⟩
  have he13 : ∃ u ∈ B1, ∃ v ∈ B3, G.Adj u v :=
    ⟨w12, Or.inl (Or.inr hq12R.head_mem), H.a 1, Or.inl hq10L.head_mem, ha1w12.symm⟩
  have he14 : ∃ u ∈ B1, ∃ v ∈ B4, G.Adj u v :=
    ⟨w01, Or.inr hq01L.last_mem, x₂, hq01R.head_mem, hw01x2⟩
  have he23 : ∃ u ∈ B2, ∃ v ∈ B3, G.Adj u v :=
    ⟨w10, Or.inr hq10R.head_mem, y₂, Or.inl hq10L.last_mem, hy2w10.symm⟩
  have he24 : ∃ u ∈ B2, ∃ v ∈ B4, G.Adj u v :=
    ⟨w21, Or.inl (Or.inr hq21L.last_mem), H.b 1, hq01R.last_mem, hw21b1⟩
  have he34 : ∃ u ∈ B3, ∃ v ∈ B4, G.Adj u v :=
    ⟨w11, Or.inr hq11L.last_mem, H.b 1, hq01R.last_mem, hw11b1⟩
  let B : Fin 5 → Set V := fun k =>
    match k with
    | ⟨0, _⟩ => B0
    | ⟨1, _⟩ => B1
    | ⟨2, _⟩ => B2
    | ⟨3, _⟩ => B3
    | ⟨4, _⟩ => B4
  have hsym : ∀ {S T : Set V}, (∃ u ∈ S, ∃ v ∈ T, G.Adj u v) → ∃ u ∈ T, ∃ v ∈ S, G.Adj u v :=
    fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h.symm⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨⟨x₁, Or.inl (Or.inl hmid_sp.head_mem)⟩, hB0_conn⟩
    · exact ⟨⟨H.a 0, Or.inl (Or.inl (Or.inl (Or.inl hp1_sp.head_mem)))⟩, hB1_conn⟩
    · exact ⟨⟨H.b 0, Or.inl (Or.inl (Or.inl hp3_sp.last_mem))⟩, hB2_conn⟩
    · exact ⟨⟨H.a 1, Or.inl hq10L.head_mem⟩, hB3_conn⟩
    · exact ⟨⟨H.b 1, hq01R.last_mem⟩, hB4_conn⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [B]
    all_goals first
      | exact absurd rfl hij
      | exact Set.disjoint_left.2 (fun z h0 h => (hB0_not_other z h0).1 h)
      | exact Set.disjoint_left.2 (fun z h0 h => (hB0_not_other z h0).2.1 h)
      | exact Set.disjoint_left.2 (fun z h0 h => (hB0_not_other z h0).2.2.1 h)
      | exact Set.disjoint_left.2 (fun z h0 h => (hB0_not_other z h0).2.2.2 h)
      | exact Set.disjoint_right.2 (fun z h0 h => (hB0_not_other z h0).1 h)
      | exact Set.disjoint_right.2 (fun z h0 h => (hB0_not_other z h0).2.1 h)
      | exact Set.disjoint_right.2 (fun z h0 h => (hB0_not_other z h0).2.2.1 h)
      | exact Set.disjoint_right.2 (fun z h0 h => (hB0_not_other z h0).2.2.2 h)
      | exact hdisj12 | exact hdisj12.symm
      | exact hdisj13 | exact hdisj13.symm
      | exact hdisj14 | exact hdisj14.symm
      | exact hdisj23 | exact hdisj23.symm
      | exact hdisj24 | exact hdisj24.symm
      | exact hdisj34 | exact hdisj34.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [B]
    all_goals first
      | exact absurd rfl hij
      | exact he01 | exact hsym he01
      | exact he02 | exact hsym he02
      | exact he03 | exact hsym he03
      | exact he04 | exact hsym he04
      | exact he12 | exact hsym he12
      | exact he13 | exact hsym he13
      | exact he14 | exact hsym he14
      | exact he23 | exact hsym he23
      | exact he24 | exact hsym he24
      | exact he34 | exact hsym he34

lemma tk33_not_crossed_gives_k5 {V : Type} {G : SimpleGraph V} (H : K33Subdivision G)
    (x₁ x₂ y₁ y₂ : V)
    (hx₁ : x₁ ∈ H.starB 0) (hx₂ : x₂ ∈ H.starB 1)
    (hy₁ : y₁ ∈ H.starA 0) (hy₂ : y₂ ∈ H.starA 1)
    (hnc00 : ¬ CrossedOn H 0 0 x₁ y₁) (hnc01 : ¬ CrossedOn H 0 1 x₂ y₁)
    (hnc10 : ¬ CrossedOn H 1 0 x₁ y₂) (hnc11 : ¬ CrossedOn H 1 1 x₂ y₂)
    (QB : List V) (hQB : IsSimplePath G QB x₁ x₂) (hQBint : ∀ z ∈ QB, z ≠ x₁ → z ≠ x₂ → z ∉ H.verts)
    (QA : List V) (hQA : IsSimplePath G QA y₁ y₂) (hQAint : ∀ z ∈ QA, z ≠ y₁ → z ≠ y₂ → z ∉ H.verts) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 := by
  -- Helper: x1 ≠ a i if x1 ∈ H.path i 0, etc.
  have hx_na : ∀ (j : Fin 3) (x : V), x ∈ H.starB j → ∀ i, x ∈ H.path i j → x ≠ H.a i := by
    intro j x ⟨i', hx', hna'⟩ i hxi rfl
    have := H.intern_disj_a i' j i hx'
    subst this
    exact hna' rfl
  have hy_nb : ∀ (i : Fin 3) (y : V), y ∈ H.starA i → ∀ j, y ∈ H.path i j → y ≠ H.b j := by
    intro i y ⟨j', hy', hnb'⟩ j hyj rfl
    have := H.intern_disj_b i j' j hy'
    subst this
    exact hnb' rfl
  have hnc_unfold : ∀ i j x y, (x ∈ H.path i j → x ≠ H.a i) → (y ∈ H.path i j → y ≠ H.b j) →
      ¬ CrossedOn H i j x y →
      ¬ (x ∈ H.path i j ∧ y ∈ H.path i j ∧ ∃ p₁ p₂ : List V, H.path i j = p₁ ++ x :: p₂ ∧ y ∈ x :: p₂) := by
    intro i j x y hxa hyb hnc ⟨h1, h2, h3⟩
    exact hnc ⟨h1, h2, hxa h1, hyb h2, h3⟩
  obtain ⟨L00, R00, hL00s, hR00s, ha0L00, hb0R00, hcL00, hcR00, hd00, hLR00, hy1L00, hx1R00⟩ :=
    path_split_not_crossed (H.path_valid 0 0) (H.ab_disj 0 0) x₁ y₁
      (hx_na 0 x₁ hx₁ 0) (hy_nb 0 y₁ hy₁ 0) (hnc_unfold 0 0 x₁ y₁ (hx_na 0 x₁ hx₁ 0) (hy_nb 0 y₁ hy₁ 0) hnc00)
  obtain ⟨L01, R01, hL01s, hR01s, ha0L01, hb1R01, hcL01, hcR01, hd01, hLR01, hy1L01, hx2R01⟩ :=
    path_split_not_crossed (H.path_valid 0 1) (H.ab_disj 0 1) x₂ y₁
      (hx_na 1 x₂ hx₂ 0) (hy_nb 0 y₁ hy₁ 1) (hnc_unfold 0 1 x₂ y₁ (hx_na 1 x₂ hx₂ 0) (hy_nb 0 y₁ hy₁ 1) hnc01)
  obtain ⟨L10, R10, hL10s, hR10s, ha1L10, hb0R10, hcL10, hcR10, hd10, hLR10, hy2L10, hx1R10⟩ :=
    path_split_not_crossed (H.path_valid 1 0) (H.ab_disj 1 0) x₁ y₂
      (hx_na 0 x₁ hx₁ 1) (hy_nb 1 y₂ hy₂ 0) (hnc_unfold 1 0 x₁ y₂ (hx_na 0 x₁ hx₁ 1) (hy_nb 1 y₂ hy₂ 0) hnc10)
  obtain ⟨L11, R11, hL11s, hR11s, ha1L11, hb1R11, hcL11, hcR11, hd11, hLR11, hy2L11, hx2R11⟩ :=
    path_split_not_crossed (H.path_valid 1 1) (H.ab_disj 1 1) x₂ y₂
      (hx_na 1 x₂ hx₂ 1) (hy_nb 1 y₂ hy₂ 1) (hnc_unfold 1 1 x₂ y₂ (hx_na 1 x₂ hx₂ 1) (hy_nb 1 y₂ hy₂ 1) hnc11)
  -- Split the 4 boundary paths P02, P12, P20, P21 and the middle path P22
  obtain ⟨q02_L, q02_R, w02, h02_eq, hq02L, hw02b2, hq02R, hq02_disj⟩ :=
    (H.path_valid 0 2).split_strict_prefix (H.path_valid 0 2).last_mem (H.ab_disj 0 2).symm
  obtain ⟨q12_L, q12_R, w12, h12_eq, hq12L, hw12b2, hq12R, hq12_disj⟩ :=
    (H.path_valid 1 2).split_strict_prefix (H.path_valid 1 2).last_mem (H.ab_disj 1 2).symm
  obtain ⟨q20_L, q20_R, w20, h20_eq, hq20L, ha2w20, hq20R, hq20_disj⟩ :=
    (H.path_valid 2 0).split_strict_suffix (H.path_valid 2 0).head_mem (H.ab_disj 2 0)
  obtain ⟨q21_L, q21_R, w21, h21_eq, hq21L, ha2w21, hq21R, hq21_disj⟩ :=
    (H.path_valid 2 1).split_strict_suffix (H.path_valid 2 1).head_mem (H.ab_disj 2 1)
  obtain ⟨q22_L, q22_R, w22, h22_eq, hq22L, ha2w22, hq22R, hq22_disj⟩ :=
    (H.path_valid 2 2).split_strict_suffix (H.path_valid 2 2).head_mem (H.ab_disj 2 2)
  have hq02L_sub : ∀ z ∈ q02_L, z ∈ H.path 0 2 := fun z hz => by rw [h02_eq]; exact List.mem_append_left _ hz
  have hq12L_sub : ∀ z ∈ q12_L, z ∈ H.path 1 2 := fun z hz => by rw [h12_eq]; exact List.mem_append_left _ hz
  have hq20R_sub : ∀ z ∈ q20_R, z ∈ H.path 2 0 := fun z hz => by rw [h20_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem (H.a 2) hz)
  have hq21R_sub : ∀ z ∈ q21_R, z ∈ H.path 2 1 := fun z hz => by rw [h21_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem (H.a 2) hz)
  have hq22R_sub : ∀ z ∈ q22_R, z ∈ H.path 2 2 := fun z hz => by rw [h22_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem (H.a 2) hz)
  -- Helper: q02_L contains all of H.path 0 2 \ {b 2}, etc.
  have hq02L_all : ∀ z ∈ H.path 0 2, z ≠ H.b 2 → z ∈ q02_L := by
    intro z hz hzb
    rw [h02_eq] at hz
    rcases List.mem_append.1 hz with h | h
    · exact h
    · exfalso
      cases q02_R with
      | nil => simp only [List.mem_singleton] at h; exact hzb h
      | cons c t =>
        have hlast := hq02R.2.2.2
        have hb_in : H.b 2 ∈ c :: t := by
          have : (c :: t).getLast? = some (H.b 2) := by simpa using hlast
          exact List.mem_of_getLast? this
        exact (List.nodup_cons.1 hq02R.1).1 hb_in
  have hq12L_all : ∀ z ∈ H.path 1 2, z ≠ H.b 2 → z ∈ q12_L := by
    intro z hz hzb
    rw [h12_eq] at hz
    rcases List.mem_append.1 hz with h | h
    · exact h
    · exfalso
      cases q12_R with
      | nil => simp only [List.mem_singleton] at h; exact hzb h
      | cons c t =>
        have hlast := hq12R.2.2.2
        have hb_in : H.b 2 ∈ c :: t := by
          have : (c :: t).getLast? = some (H.b 2) := by simpa using hlast
          exact List.mem_of_getLast? this
        exact (List.nodup_cons.1 hq12R.1).1 hb_in
  have hq20R_all : ∀ z ∈ H.path 2 0, z ≠ H.a 2 → z ∈ q20_R := by
    intro z hz hza
    rw [h20_eq] at hz
    cases q20_L with
    | nil =>
      simp only [List.nil_append, List.mem_cons] at hz
      exact hz.resolve_left hza
    | cons c t =>
      have hh := hq20L.2.2.1
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
      subst c
      have hnd := List.nodup_append.1 hq20L.1
      exact absurd rfl (hnd.2.2 (H.a 2) List.mem_cons_self (H.a 2) (List.mem_singleton_self (H.a 2)))
  have hq21R_all : ∀ z ∈ H.path 2 1, z ≠ H.a 2 → z ∈ q21_R := by
    intro z hz hza
    rw [h21_eq] at hz
    cases q21_L with
    | nil =>
      simp only [List.nil_append, List.mem_cons] at hz
      exact hz.resolve_left hza
    | cons c t =>
      have hh := hq21L.2.2.1
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
      subst c
      have hnd := List.nodup_append.1 hq21L.1
      exact absurd rfl (hnd.2.2 (H.a 2) List.mem_cons_self (H.a 2) (List.mem_singleton_self (H.a 2)))
  -- The 5 core bags inside H.verts!
  let UA0 : Set V := L00 ∪ L01 ∪ {z | z ∈ q02_L}
  let UA1 : Set V := L10 ∪ L11 ∪ {z | z ∈ q12_L}
  let UB0 : Set V := R00 ∪ R10 ∪ {z | z ∈ q20_R}
  let UB1 : Set V := R01 ∪ R11 ∪ {z | z ∈ q21_R}
  let UM : Set V := {z | z ∈ H.path 2 2}
  have hy1_UA0 : y₁ ∈ UA0 := by
    obtain ⟨j, hyj, hyn⟩ := hy₁
    fin_cases j
    · exact Or.inl (Or.inl (hy1L00 hyj))
    · exact Or.inl (Or.inr (hy1L01 hyj))
    · exact Or.inr (hq02L_all y₁ hyj hyn)
  have hy2_UA1 : y₂ ∈ UA1 := by
    obtain ⟨j, hyj, hyn⟩ := hy₂
    fin_cases j
    · exact Or.inl (Or.inl (hy2L10 hyj))
    · exact Or.inl (Or.inr (hy2L11 hyj))
    · exact Or.inr (hq12L_all y₂ hyj hyn)
  have hx1_UB0 : x₁ ∈ UB0 := by
    obtain ⟨i, hxi, hxn⟩ := hx₁
    fin_cases i
    · exact Or.inl (Or.inl (hx1R00 hxi))
    · exact Or.inl (Or.inr (hx1R10 hxi))
    · exact Or.inr (hq20R_all x₁ hxi hxn)
  have hx2_UB1 : x₂ ∈ UB1 := by
    obtain ⟨i, hxi, hxn⟩ := hx₂
    fin_cases i
    · exact Or.inl (Or.inl (hx2R01 hxi))
    · exact Or.inl (Or.inr (hx2R11 hxi))
    · exact Or.inr (hq21R_all x₂ hxi hxn)
  -- Connectedness of UA0, UA1, UB0, UB1, UM
  have hcUA0 : (G.induce UA0).Connected :=
    connected_induce_union_of_inter (connected_induce_union_of_inter hcL00 hcL01 ha0L00 ha0L01)
      hq02L.connected (Or.inl ha0L00) hq02L.head_mem
  have hcUA1 : (G.induce UA1).Connected :=
    connected_induce_union_of_inter (connected_induce_union_of_inter hcL10 hcL11 ha1L10 ha1L11)
      hq12L.connected (Or.inl ha1L10) hq12L.head_mem
  have hcUB0 : (G.induce UB0).Connected :=
    connected_induce_union_of_inter (connected_induce_union_of_inter hcR00 hcR10 hb0R00 hb0R10)
      hq20R.connected (Or.inl hb0R00) hq20R.last_mem
  have hcUB1 : (G.induce UB1).Connected :=
    connected_induce_union_of_inter (connected_induce_union_of_inter hcR01 hcR11 hb1R01 hb1R11)
      hq21R.connected (Or.inl hb1R01) hq21R.last_mem
  have hcUM : (G.induce UM).Connected := (H.path_valid 2 2).connected
  -- Subset of H.verts
  have hUA0_V : UA0 ⊆ H.verts := fun z hz => by
    rcases hz with (h | h) | h
    · exact ⟨0, 0, hL00s h⟩
    · exact ⟨0, 1, hL01s h⟩
    · exact ⟨0, 2, hq02L_sub z h⟩
  have hUA1_V : UA1 ⊆ H.verts := fun z hz => by
    rcases hz with (h | h) | h
    · exact ⟨1, 0, hL10s h⟩
    · exact ⟨1, 1, hL11s h⟩
    · exact ⟨1, 2, hq12L_sub z h⟩
  have hUB0_V : UB0 ⊆ H.verts := fun z hz => by
    rcases hz with (h | h) | h
    · exact ⟨0, 0, hR00s h⟩
    · exact ⟨1, 0, hR10s h⟩
    · exact ⟨2, 0, hq20R_sub z h⟩
  have hUB1_V : UB1 ⊆ H.verts := fun z hz => by
    rcases hz with (h | h) | h
    · exact ⟨0, 1, hR01s h⟩
    · exact ⟨1, 1, hR11s h⟩
    · exact ⟨2, 1, hq21R_sub z h⟩
  have hUM_V : UM ⊆ H.verts := fun z hz => ⟨2, 2, hz⟩
  -- Tag lemmas for UA0, UA1, UB0, UB1, UM
  have hUA0_tag : ∀ z ∈ UA0, z = H.a 0 ∨ ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧ (z ∈ L00 ∨ z ∈ L01 ∨ z ∈ H.path 0 2)) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha
      rcases hz with (h | h) | h
      · exact Or.inl (congrArg H.a (H.intern_disj_a 0 0 k (hL00s h)))
      · exact Or.inl (congrArg H.a (H.intern_disj_a 0 1 k (hL01s h)))
      · exact Or.inl (congrArg H.a (H.intern_disj_a 0 2 k (hq02L_sub _ h)))
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb
        rcases hz with (h | h) | h
        · have hk0 := H.intern_disj_b 0 0 k (hL00s h); subst hk0; exact absurd hb0R00 (Set.disjoint_left.1 hd00 h)
        · have hk1 := H.intern_disj_b 0 1 k (hL01s h); subst hk1; exact absurd hb1R01 (Set.disjoint_left.1 hd01 h)
        · have hk2 := H.intern_disj_b 0 2 k (hq02L_sub _ h); subst hk2; exact absurd hq02R.last_mem (hq02_disj _ h)
      · push Not at ha hb
        refine Or.inr ⟨ha, hb, ?_⟩
        rcases hz with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hq02L_sub z h))
  have hUA1_tag : ∀ z ∈ UA1, z = H.a 1 ∨ ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧ (z ∈ L10 ∨ z ∈ L11 ∨ z ∈ H.path 1 2)) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha
      rcases hz with (h | h) | h
      · exact Or.inl (congrArg H.a (H.intern_disj_a 1 0 k (hL10s h)))
      · exact Or.inl (congrArg H.a (H.intern_disj_a 1 1 k (hL11s h)))
      · exact Or.inl (congrArg H.a (H.intern_disj_a 1 2 k (hq12L_sub _ h)))
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb
        rcases hz with (h | h) | h
        · have hk0 := H.intern_disj_b 1 0 k (hL10s h); subst hk0; exact absurd hb0R10 (Set.disjoint_left.1 hd10 h)
        · have hk1 := H.intern_disj_b 1 1 k (hL11s h); subst hk1; exact absurd hb1R11 (Set.disjoint_left.1 hd11 h)
        · have hk2 := H.intern_disj_b 1 2 k (hq12L_sub _ h); subst hk2; exact absurd hq12R.last_mem (hq12_disj _ h)
      · push Not at ha hb
        refine Or.inr ⟨ha, hb, ?_⟩
        rcases hz with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hq12L_sub z h))
  have hUB0_tag : ∀ z ∈ UB0, z = H.b 0 ∨ ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧ (z ∈ R00 ∨ z ∈ R10 ∨ z ∈ H.path 2 0)) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha
      rcases hz with (h | h) | h
      · have hk0 := H.intern_disj_a 0 0 k (hR00s h); subst hk0; exact absurd ha0L00 (Set.disjoint_right.1 hd00 h)
      · have hk1 := H.intern_disj_a 1 0 k (hR10s h); subst hk1; exact absurd ha1L10 (Set.disjoint_right.1 hd10 h)
      · have hk2 := H.intern_disj_a 2 0 k (hq20R_sub _ h); subst hk2; exact absurd h (hq20_disj _ hq20L.head_mem)
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb
        rcases hz with (h | h) | h
        · exact Or.inl (congrArg H.b (H.intern_disj_b 0 0 k (hR00s h)))
        · exact Or.inl (congrArg H.b (H.intern_disj_b 1 0 k (hR10s h)))
        · exact Or.inl (congrArg H.b (H.intern_disj_b 2 0 k (hq20R_sub _ h)))
      · push Not at ha hb
        refine Or.inr ⟨ha, hb, ?_⟩
        rcases hz with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hq20R_sub z h))
  have hUB1_tag : ∀ z ∈ UB1, z = H.b 1 ∨ ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧ (z ∈ R01 ∨ z ∈ R11 ∨ z ∈ H.path 2 1)) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha
      rcases hz with (h | h) | h
      · have hk0 := H.intern_disj_a 0 1 k (hR01s h); subst hk0; exact absurd ha0L01 (Set.disjoint_right.1 hd01 h)
      · have hk1 := H.intern_disj_a 1 1 k (hR11s h); subst hk1; exact absurd ha1L11 (Set.disjoint_right.1 hd11 h)
      · have hk2 := H.intern_disj_a 2 1 k (hq21R_sub _ h); subst hk2; exact absurd h (hq21_disj _ hq21L.head_mem)
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb
        rcases hz with (h | h) | h
        · exact Or.inl (congrArg H.b (H.intern_disj_b 0 1 k (hR01s h)))
        · exact Or.inl (congrArg H.b (H.intern_disj_b 1 1 k (hR11s h)))
        · exact Or.inl (congrArg H.b (H.intern_disj_b 2 1 k (hq21R_sub _ h)))
      · push Not at ha hb
        refine Or.inr ⟨ha, hb, ?_⟩
        rcases hz with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hq21R_sub z h))
  have hUM_tag : ∀ z ∈ UM, z = H.a 2 ∨ z = H.b 2 ∨ ((∀ k, z ≠ H.a k) ∧ (∀ k, z ≠ H.b k) ∧ z ∈ H.path 2 2) := by
    intro z hz
    by_cases ha : ∃ k, z = H.a k
    · obtain ⟨k, rfl⟩ := ha; exact Or.inl (congrArg H.a (H.intern_disj_a 2 2 k hz))
    · by_cases hb : ∃ k, z = H.b k
      · obtain ⟨k, rfl⟩ := hb; exact Or.inr (Or.inl (congrArg H.b (H.intern_disj_b 2 2 k hz)))
      · push Not at ha hb; exact Or.inr (Or.inr ⟨ha, hb, hz⟩)
  -- Pairwise disjointness among UA0, UA1, UB0, UB1, UM (10 pairs)
  have hd_A0A1 : Disjoint UA0 UA1 := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUA0_tag z h1; have t2 := hUA1_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | ⟨hna2, hnb2, h2⟩
    · exact absurd (H.a_inj h2) (by decide)
    · exact hna2 0 rfl
    · exact hna 1 h2
    · rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact absurd (H.intern_disj_path 0 0 1 0 z (hL00s h1) (hL10s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 0 1 1 z (hL00s h1) (hL11s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 0 1 2 z (hL00s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 1 0 z (hL01s h1) (hL10s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 1 1 z (hL01s h1) (hL11s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 1 2 z (hL01s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 1 0 z h1 (hL10s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 1 1 z h1 (hL11s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 1 2 z h1 h2 hna hnb).1 (by decide))
  have hd_B0B1 : Disjoint UB0 UB1 := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUB0_tag z h1; have t2 := hUB1_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | ⟨hna2, hnb2, h2⟩
    · exact absurd (H.b_inj h2) (by decide)
    · exact hnb2 0 rfl
    · exact hnb 1 h2
    · rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact absurd (H.intern_disj_path 0 0 0 1 z (hR00s h1) (hR01s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 0 1 1 z (hR00s h1) (hR11s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 0 2 1 z (hR00s h1) h2 hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 1 0 0 1 z (hR10s h1) (hR01s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 1 0 1 1 z (hR10s h1) (hR11s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 1 0 2 1 z (hR10s h1) h2 hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 2 0 0 1 z h1 (hR01s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 2 0 1 1 z h1 (hR11s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 2 0 2 1 z h1 h2 hna hnb).2 (by decide))
  have hd_A0B0 : Disjoint UA0 UB0 := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUA0_tag z h1; have t2 := hUB0_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | ⟨hna2, hnb2, h2⟩
    · exact H.ab_disj 0 0 h2
    · exact hna2 0 rfl
    · exact hnb 0 h2
    · rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact Set.disjoint_left.1 hd00 h1 h2
      · exact absurd (H.intern_disj_path 0 0 1 0 z (hL00s h1) (hR10s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 0 2 0 z (hL00s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 0 0 z (hL01s h1) (hR00s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 1 1 0 z (hL01s h1) (hR10s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 2 0 z (hL01s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 0 0 z h1 (hR00s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 2 1 0 z h1 (hR10s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 2 0 z h1 h2 hna hnb).1 (by decide))
  have hd_A0B1 : Disjoint UA0 UB1 := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUA0_tag z h1; have t2 := hUB1_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | ⟨hna2, hnb2, h2⟩
    · exact H.ab_disj 0 1 h2
    · exact hna2 0 rfl
    · exact hnb 1 h2
    · rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact absurd (H.intern_disj_path 0 0 0 1 z (hL00s h1) (hR01s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 0 1 1 z (hL00s h1) (hR11s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 0 2 1 z (hL00s h1) h2 hna hnb).1 (by decide)
      · exact Set.disjoint_left.1 hd01 h1 h2
      · exact absurd (H.intern_disj_path 0 1 1 1 z (hL01s h1) (hR11s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 2 1 z (hL01s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 0 1 z h1 (hR01s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 0 2 1 1 z h1 (hR11s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 2 1 z h1 h2 hna hnb).1 (by decide))
  have hd_A1B0 : Disjoint UA1 UB0 := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUA1_tag z h1; have t2 := hUB0_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | ⟨hna2, hnb2, h2⟩
    · exact H.ab_disj 1 0 h2
    · exact hna2 1 rfl
    · exact hnb 0 h2
    · rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact absurd (H.intern_disj_path 1 0 0 0 z (hL10s h1) (hR00s h2) hna hnb).1 (by decide)
      · exact Set.disjoint_left.1 hd10 h1 h2
      · exact absurd (H.intern_disj_path 1 0 2 0 z (hL10s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 1 0 0 z (hL11s h1) (hR00s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 1 1 0 z (hL11s h1) (hR10s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 1 1 2 0 z (hL11s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 0 0 z h1 (hR00s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 1 0 z h1 (hR10s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 1 2 2 0 z h1 h2 hna hnb).1 (by decide))
  have hd_A1B1 : Disjoint UA1 UB1 := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUA1_tag z h1; have t2 := hUB1_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | ⟨hna2, hnb2, h2⟩
    · exact H.ab_disj 1 1 h2
    · exact hna2 1 rfl
    · exact hnb 1 h2
    · rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact absurd (H.intern_disj_path 1 0 0 1 z (hL10s h1) (hR01s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 0 1 1 z (hL10s h1) (hR11s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 1 0 2 1 z (hL10s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 1 0 1 z (hL11s h1) (hR01s h2) hna hnb).1 (by decide)
      · exact Set.disjoint_left.1 hd11 h1 h2
      · exact absurd (H.intern_disj_path 1 1 2 1 z (hL11s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 0 1 z h1 (hR01s h2) hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 1 1 z h1 (hR11s h2) hna hnb).2 (by decide)
      · exact absurd (H.intern_disj_path 1 2 2 1 z h1 h2 hna hnb).1 (by decide))
  have hd_A0M : Disjoint UA0 UM := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUA0_tag z h1; have t2 := hUM_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | h2 | ⟨hna2, hnb2, h2⟩
    · exact absurd (H.a_inj h2) (by decide)
    · exact H.ab_disj 0 2 h2
    · exact hna2 0 rfl
    · exact hna 2 h2
    · exact hnb 2 h2
    · rcases h1 with h1 | h1 | h1
      · exact absurd (H.intern_disj_path 0 0 2 2 z (hL00s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 1 2 2 z (hL01s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 0 2 2 2 z h1 h2 hna hnb).1 (by decide))
  have hd_A1M : Disjoint UA1 UM := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUA1_tag z h1; have t2 := hUM_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | h2 | ⟨hna2, hnb2, h2⟩
    · exact absurd (H.a_inj h2) (by decide)
    · exact H.ab_disj 1 2 h2
    · exact hna2 1 rfl
    · exact hna 2 h2
    · exact hnb 2 h2
    · rcases h1 with h1 | h1 | h1
      · exact absurd (H.intern_disj_path 1 0 2 2 z (hL10s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 1 2 2 z (hL11s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 2 2 2 z h1 h2 hna hnb).1 (by decide))
  have hd_B0M : Disjoint UB0 UM := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUB0_tag z h1; have t2 := hUM_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | h2 | ⟨hna2, hnb2, h2⟩
    · exact H.ab_disj 2 0 h2.symm
    · exact absurd (H.b_inj h2) (by decide)
    · exact hnb2 0 rfl
    · exact hna 2 h2
    · exact hnb 2 h2
    · rcases h1 with h1 | h1 | h1
      · exact absurd (H.intern_disj_path 0 0 2 2 z (hR00s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 0 2 2 z (hR10s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 0 2 2 z h1 h2 hna hnb).2 (by decide))
  have hd_B1M : Disjoint UB1 UM := Set.disjoint_left.2 (fun z h1 h2 => by
    have t1 := hUB1_tag z h1; have t2 := hUM_tag z h2
    rcases t1 with rfl | ⟨hna, hnb, h1⟩ <;> rcases t2 with h2 | h2 | ⟨hna2, hnb2, h2⟩
    · exact H.ab_disj 2 1 h2.symm
    · exact absurd (H.b_inj h2) (by decide)
    · exact hnb2 1 rfl
    · exact hna 2 h2
    · exact hnb 2 h2
    · rcases h1 with h1 | h1 | h1
      · exact absurd (H.intern_disj_path 0 1 2 2 z (hR01s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 1 1 2 2 z (hR11s h1) h2 hna hnb).1 (by decide)
      · exact absurd (H.intern_disj_path 2 1 2 2 z h1 h2 hna hnb).2 (by decide))
  have hy12 : y₁ ≠ y₂ := fun h => Set.disjoint_left.1 hd_A0A1 hy1_UA0 (h ▸ hy2_UA1)
  have hx12 : x₁ ≠ x₂ := fun h => Set.disjoint_left.1 hd_B0B1 hx1_UB0 (h ▸ hx2_UB1)
  let QAint : Set V := {z | z ∈ QA ∧ z ≠ y₁ ∧ z ≠ y₂}
  let QBint : Set V := {z | z ∈ QB ∧ z ≠ x₁ ∧ z ≠ x₂}
  have hQA_disjV : Disjoint QAint H.verts := Set.disjoint_left.2 (fun z hQ hV => hQAint z hQ.1 hQ.2.1 hQ.2.2 hV)
  have hQB_disjV : Disjoint QBint H.verts := Set.disjoint_left.2 (fun z hQ hV => hQBint z hQ.1 hQ.2.1 hQ.2.2 hV)
  have hsym : ∀ {S T : Set V}, (∃ u ∈ S, ∃ v ∈ T, G.Adj u v) → ∃ u ∈ T, ∃ v ∈ S, G.Adj u v :=
    fun ⟨u, hu, v, hv, h⟩ => ⟨v, hv, u, hu, h.symm⟩
  -- Split on whether QAint and QBint are disjoint or intersect!
  by_cases hQdisj : Disjoint QAint QBint
  · -- Subcase 2a: QAint and QBint are disjoint!
    let B0 : Set V := UA0 ∪ QAint
    let B1 : Set V := UA1
    let B2 : Set V := UB0 ∪ QBint
    let B3 : Set V := UB1
    let B4 : Set V := UM
    have hcB0 : (G.induce B0).Connected := by
      rcases hQA.interior_props hy12 with ⟨hemp, _⟩ | ⟨q, q1, _, hq, hy1q1, _, hqeq⟩
      · rw [show B0 = UA0 ∪ ∅ from by dsimp only [B0, QAint]; rw [hemp], Set.union_empty]; exact hcUA0
      · rw [show B0 = UA0 ∪ {z | z ∈ q} from by dsimp only [B0, QAint]; rw [hqeq]]
        exact connected_induce_union_of_adj hcUA0 hq.connected hy1_UA0 hq.head_mem hy1q1
    have hcB2 : (G.induce B2).Connected := by
      rcases hQB.interior_props hx12 with ⟨hemp, _⟩ | ⟨q, q1, _, hq, hx1q1, _, hqeq⟩
      · rw [show B2 = UB0 ∪ ∅ from by dsimp only [B2, QBint]; rw [hemp], Set.union_empty]; exact hcUB0
      · rw [show B2 = UB0 ∪ {z | z ∈ q} from by dsimp only [B2, QBint]; rw [hqeq]]
        exact connected_induce_union_of_adj hcUB0 hq.connected hx1_UB0 hq.head_mem hx1q1
    have he01 : ∃ u ∈ B0, ∃ v ∈ B1, G.Adj u v := by
      rcases hQA.interior_props hy12 with ⟨_, hy12a⟩ | ⟨q, _, q2, hq, _, hq2y2, hqeq⟩
      · exact ⟨y₁, Or.inl hy1_UA0, y₂, hy2_UA1, hy12a⟩
      · have hq2A : q2 ∈ QAint := by show q2 ∈ {z | z ∈ QA ∧ z ≠ y₁ ∧ z ≠ y₂}; rw [hqeq]; exact hq.last_mem
        exact ⟨q2, Or.inr hq2A, y₂, hy2_UA1, hq2y2⟩
    have he23 : ∃ u ∈ B2, ∃ v ∈ B3, G.Adj u v := by
      rcases hQB.interior_props hx12 with ⟨_, hx12a⟩ | ⟨q, _, q2, hq, _, hq2x2, hqeq⟩
      · exact ⟨x₁, Or.inl hx1_UB0, x₂, hx2_UB1, hx12a⟩
      · have hq2B : q2 ∈ QBint := by show q2 ∈ {z | z ∈ QB ∧ z ≠ x₁ ∧ z ≠ x₂}; rw [hqeq]; exact hq.last_mem
        exact ⟨q2, Or.inr hq2B, x₂, hx2_UB1, hq2x2⟩
    have he02 : ∃ u ∈ B0, ∃ v ∈ B2, G.Adj u v := by
      obtain ⟨u, hu, v, hv, huv⟩ := hLR00; exact ⟨u, Or.inl (Or.inl (Or.inl hu)), v, Or.inl (Or.inl (Or.inl hv)), huv⟩
    have he03 : ∃ u ∈ B0, ∃ v ∈ B3, G.Adj u v := by
      obtain ⟨u, hu, v, hv, huv⟩ := hLR01; exact ⟨u, Or.inl (Or.inl (Or.inr hu)), v, Or.inl (Or.inl hv), huv⟩
    have he04 : ∃ u ∈ B0, ∃ v ∈ B4, G.Adj u v :=
      ⟨w02, Or.inl (Or.inr hq02L.last_mem), H.b 2, (H.path_valid 2 2).last_mem, hw02b2⟩
    have he12 : ∃ u ∈ B1, ∃ v ∈ B2, G.Adj u v := by
      obtain ⟨u, hu, v, hv, huv⟩ := hLR10; exact ⟨u, Or.inl (Or.inl hu), v, Or.inl (Or.inl (Or.inr hv)), huv⟩
    have he13 : ∃ u ∈ B1, ∃ v ∈ B3, G.Adj u v := by
      obtain ⟨u, hu, v, hv, huv⟩ := hLR11; exact ⟨u, Or.inl (Or.inr hu), v, Or.inl (Or.inr hv), huv⟩
    have he14 : ∃ u ∈ B1, ∃ v ∈ B4, G.Adj u v :=
      ⟨w12, Or.inr hq12L.last_mem, H.b 2, (H.path_valid 2 2).last_mem, hw12b2⟩
    have he24 : ∃ u ∈ B2, ∃ v ∈ B4, G.Adj u v :=
      ⟨w20, Or.inl (Or.inr hq20R.head_mem), H.a 2, (H.path_valid 2 2).head_mem, ha2w20.symm⟩
    have he34 : ∃ u ∈ B3, ∃ v ∈ B4, G.Adj u v :=
      ⟨w21, Or.inr hq21R.head_mem, H.a 2, (H.path_valid 2 2).head_mem, ha2w21.symm⟩
    let B : Fin 5 → Set V := fun k =>
      match k with | ⟨0, _⟩ => B0 | ⟨1, _⟩ => B1 | ⟨2, _⟩ => B2 | ⟨3, _⟩ => B3 | ⟨4, _⟩ => B4
    refine ⟨B, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨⟨H.a 0, Or.inl (Or.inl (Or.inl ha0L00))⟩, hcB0⟩
      · exact ⟨⟨H.a 1, Or.inl (Or.inl ha1L10)⟩, hcUA1⟩
      · exact ⟨⟨H.b 0, Or.inl (Or.inl (Or.inl hb0R00))⟩, hcB2⟩
      · exact ⟨⟨H.b 1, Or.inl (Or.inl hb1R01)⟩, hcUB1⟩
      · exact ⟨⟨H.a 2, (H.path_valid 2 2).head_mem⟩, hcUM⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [B, B0, B1, B2, B3, B4, Set.disjoint_union_left, Set.disjoint_union_right]
      all_goals first
        | exact absurd rfl hij
        | exact ⟨hd_A0A1, hQA_disjV.mono_right hUA1_V⟩
        | exact ⟨hd_A0A1.symm, (hQA_disjV.mono_right hUA1_V).symm⟩
        | exact ⟨⟨hd_A0B0, hQA_disjV.mono_right hUB0_V⟩, ⟨(hQB_disjV.mono_right hUA0_V).symm, hQdisj⟩⟩
        | exact ⟨⟨hd_A0B0.symm, hQB_disjV.mono_right hUA0_V⟩, ⟨(hQA_disjV.mono_right hUB0_V).symm, hQdisj.symm⟩⟩
        | exact ⟨hd_A0B1, hQA_disjV.mono_right hUB1_V⟩
        | exact ⟨hd_A0B1.symm, (hQA_disjV.mono_right hUB1_V).symm⟩
        | exact ⟨hd_A0M, hQA_disjV.mono_right hUM_V⟩
        | exact ⟨hd_A0M.symm, (hQA_disjV.mono_right hUM_V).symm⟩
        | exact ⟨hd_A1B0, (hQB_disjV.mono_right hUA1_V).symm⟩
        | exact ⟨hd_A1B0.symm, hQB_disjV.mono_right hUA1_V⟩
        | exact hd_A1B1 | exact hd_A1B1.symm
        | exact hd_A1M | exact hd_A1M.symm
        | exact ⟨hd_B0B1, hQB_disjV.mono_right hUB1_V⟩
        | exact ⟨hd_B0B1.symm, (hQB_disjV.mono_right hUB1_V).symm⟩
        | exact ⟨hd_B0M, hQB_disjV.mono_right hUM_V⟩
        | exact ⟨hd_B0M.symm, (hQB_disjV.mono_right hUM_V).symm⟩
        | exact hd_B1M | exact hd_B1M.symm
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [B]
      all_goals first
        | exact absurd rfl hij
        | exact he01 | exact hsym he01
        | exact he02 | exact hsym he02
        | exact he03 | exact hsym he03
        | exact he04 | exact hsym he04
        | exact he12 | exact hsym he12
        | exact he13 | exact hsym he13
        | exact he14 | exact hsym he14
        | exact he23 | exact hsym he23
        | exact he24 | exact hsym he24
        | exact he34 | exact hsym he34
  · -- Subcase 2b: QAint and QBint intersect at some w!
    rw [Set.not_disjoint_iff] at hQdisj
    obtain ⟨w, hwA, hwB⟩ := hQdisj
    -- Both QAint and QBint are nonempty, so interior_props gives the right branch for both!
    have hQA_r : ∃ (qA : List V) (a1 a2 : V), IsSimplePath G qA a1 a2 ∧ G.Adj y₁ a1 ∧ G.Adj a2 y₂ ∧ QAint = {z | z ∈ qA} := by
      rcases hQA.interior_props hy12 with ⟨hemp, _⟩ | h
      · exact absurd (show w ∈ (∅ : Set V) by rw [← hemp]; exact hwA) (Set.notMem_empty w)
      · exact h
    have hQB_r : ∃ (qB : List V) (b1 b2 : V), IsSimplePath G qB b1 b2 ∧ G.Adj x₁ b1 ∧ G.Adj b2 x₂ ∧ QBint = {z | z ∈ qB} := by
      rcases hQB.interior_props hx12 with ⟨hemp, _⟩ | h
      · exact absurd (show w ∈ (∅ : Set V) by rw [← hemp]; exact hwB) (Set.notMem_empty w)
      · exact h
    obtain ⟨qA, a1, a2, hqA, hy1a1, ha2y2, hqAeq⟩ := hQA_r
    obtain ⟨qB, b1, b2, hqB, hx1b1, hb2x2, hqBeq⟩ := hQB_r
    let B0 : Set V := QAint ∪ QBint
    let B1 : Set V := UA0 ∪ {z | z ∈ q22_R}
    let B2 : Set V := UB0 ∪ {H.a 2}
    let B3 : Set V := UA1
    let B4 : Set V := UB1
    have hcB0 : (G.induce B0).Connected := by
      rw [show B0 = {z | z ∈ qA} ∪ {z | z ∈ qB} from by simp [B0, hqAeq, hqBeq]]
      exact connected_induce_union_of_inter hqA.connected hqB.connected
        (hqAeq ▸ hwA) (hqBeq ▸ hwB)
    have hcB1 : (G.induce B1).Connected :=
      connected_induce_union_of_adj hcUA0 hq22R.connected (Or.inr hq02L.last_mem) hq22R.last_mem hw02b2
    have hcB2 : (G.induce B2).Connected :=
      connected_induce_union_of_adj hcUB0 (connected_induce_singleton G (H.a 2))
        (Or.inr hq20R.head_mem) (Set.mem_singleton (H.a 2)) ha2w20.symm
    have hq22R_subM : {z | z ∈ q22_R} ⊆ UM := fun z hz => hq22R_sub z hz
    have ha2_subM : ({H.a 2} : Set V) ⊆ UM := fun z hz => by
      rw [Set.mem_singleton_iff.1 hz]; exact (H.path_valid 2 2).head_mem
    have hq22R_disj_a2 : Disjoint {z | z ∈ q22_R} ({H.a 2} : Set V) :=
      Set.disjoint_left.2 (fun z hz1 hz2 => by
        rw [Set.mem_singleton_iff.1 hz2] at hz1
        exact hq22_disj (H.a 2) (by simp) hz1)
    have hB0_disjV : Disjoint B0 H.verts := Set.disjoint_union_left.2 ⟨hQA_disjV, hQB_disjV⟩
    have hB1_V : B1 ⊆ H.verts := Set.union_subset hUA0_V (hq22R_subM.trans hUM_V)
    have hB2_V : B2 ⊆ H.verts := Set.union_subset hUB0_V (ha2_subM.trans hUM_V)
    have he01 : ∃ u ∈ B0, ∃ v ∈ B1, G.Adj u v :=
      ⟨a1, Or.inl (hqAeq ▸ hqA.head_mem), y₁, Or.inl hy1_UA0, hy1a1.symm⟩
    have he02 : ∃ u ∈ B0, ∃ v ∈ B2, G.Adj u v :=
      ⟨b1, Or.inr (hqBeq ▸ hqB.head_mem), x₁, Or.inl hx1_UB0, hx1b1.symm⟩
    have he03 : ∃ u ∈ B0, ∃ v ∈ B3, G.Adj u v :=
      ⟨a2, Or.inl (hqAeq ▸ hqA.last_mem), y₂, hy2_UA1, ha2y2⟩
    have he04 : ∃ u ∈ B0, ∃ v ∈ B4, G.Adj u v :=
      ⟨b2, Or.inr (hqBeq ▸ hqB.last_mem), x₂, hx2_UB1, hb2x2⟩
    have he12 : ∃ u ∈ B1, ∃ v ∈ B2, G.Adj u v :=
      ⟨w22, Or.inr hq22R.head_mem, H.a 2, Or.inr (Set.mem_singleton _), ha2w22.symm⟩
    have he13 : ∃ u ∈ B1, ∃ v ∈ B3, G.Adj u v :=
      ⟨H.b 2, Or.inr hq22R.last_mem, w12, Or.inr hq12L.last_mem, hw12b2.symm⟩
    have he14 : ∃ u ∈ B1, ∃ v ∈ B4, G.Adj u v := by
      obtain ⟨u, hu, v, hv, huv⟩ := hLR01; exact ⟨u, Or.inl (Or.inl (Or.inr hu)), v, Or.inl (Or.inl hv), huv⟩
    have he23 : ∃ u ∈ B2, ∃ v ∈ B3, G.Adj u v := by
      obtain ⟨u, hu, v, hv, huv⟩ := hLR10; exact ⟨v, Or.inl (Or.inl (Or.inr hv)), u, Or.inl (Or.inl hu), huv.symm⟩
    have he24 : ∃ u ∈ B2, ∃ v ∈ B4, G.Adj u v :=
      ⟨H.a 2, Or.inr (Set.mem_singleton _), w21, Or.inr hq21R.head_mem, ha2w21⟩
    have he34 : ∃ u ∈ B3, ∃ v ∈ B4, G.Adj u v := by
      obtain ⟨u, hu, v, hv, huv⟩ := hLR11; exact ⟨u, Or.inl (Or.inr hu), v, Or.inl (Or.inr hv), huv⟩
    let B : Fin 5 → Set V := fun k =>
      match k with | ⟨0, _⟩ => B0 | ⟨1, _⟩ => B1 | ⟨2, _⟩ => B2 | ⟨3, _⟩ => B3 | ⟨4, _⟩ => B4
    refine ⟨B, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · exact ⟨⟨w, Or.inl hwA⟩, hcB0⟩
      · exact ⟨⟨H.a 0, Or.inl (Or.inl (Or.inl ha0L00))⟩, hcB1⟩
      · exact ⟨⟨H.b 0, Or.inl (Or.inl (Or.inl hb0R00))⟩, hcB2⟩
      · exact ⟨⟨H.a 1, Or.inl (Or.inl ha1L10)⟩, hcUA1⟩
      · exact ⟨⟨H.b 1, Or.inl (Or.inl hb1R01)⟩, hcUB1⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [B]
      all_goals first
        | exact absurd rfl hij
        | exact hB0_disjV.mono_right hB1_V
        | exact (hB0_disjV.mono_right hB1_V).symm
        | exact hB0_disjV.mono_right hB2_V
        | exact (hB0_disjV.mono_right hB2_V).symm
        | exact hB0_disjV.mono_right hUA1_V
        | exact (hB0_disjV.mono_right hUA1_V).symm
        | exact hB0_disjV.mono_right hUB1_V
        | exact (hB0_disjV.mono_right hUB1_V).symm
        | exact Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨hd_A0B0, hd_A0M.mono_right ha2_subM⟩,
            Set.disjoint_union_right.2 ⟨(hd_B0M.mono_right hq22R_subM).symm, hq22R_disj_a2⟩⟩
        | exact (Set.disjoint_union_left.2 ⟨Set.disjoint_union_right.2 ⟨hd_A0B0, hd_A0M.mono_right ha2_subM⟩,
            Set.disjoint_union_right.2 ⟨(hd_B0M.mono_right hq22R_subM).symm, hq22R_disj_a2⟩⟩).symm
        | exact Set.disjoint_union_left.2 ⟨hd_A0A1, (hd_A1M.mono_right hq22R_subM).symm⟩
        | exact (Set.disjoint_union_left.2 ⟨hd_A0A1, (hd_A1M.mono_right hq22R_subM).symm⟩).symm
        | exact Set.disjoint_union_left.2 ⟨hd_A0B1, (hd_B1M.mono_right hq22R_subM).symm⟩
        | exact (Set.disjoint_union_left.2 ⟨hd_A0B1, (hd_B1M.mono_right hq22R_subM).symm⟩).symm
        | exact Set.disjoint_union_left.2 ⟨hd_A1B0.symm, (hd_A1M.mono_right ha2_subM).symm⟩
        | exact (Set.disjoint_union_left.2 ⟨hd_A1B0.symm, (hd_A1M.mono_right ha2_subM).symm⟩).symm
        | exact Set.disjoint_union_left.2 ⟨hd_B0B1, (hd_B1M.mono_right ha2_subM).symm⟩
        | exact (Set.disjoint_union_left.2 ⟨hd_B0B1, (hd_B1M.mono_right ha2_subM).symm⟩).symm
        | exact hd_A1B1 | exact hd_A1B1.symm
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [B]
      all_goals first
        | exact absurd rfl hij
        | exact he01 | exact hsym he01
        | exact he02 | exact hsym he02
        | exact he03 | exact hsym he03
        | exact he04 | exact hsym he04
        | exact he12 | exact hsym he12
        | exact he13 | exact hsym he13
        | exact he14 | exact hsym he14
        | exact he23 | exact hsym he23
        | exact he24 | exact hsym he24
        | exact he34 | exact hsym he34

lemma tk33_gives_3cut_3comp {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : K33Subdivision G)
    (hno5 : ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5)
    (hnov8 : ¬ Nonempty (V8Subdivision G)) :
    ∃ (S : Finset V), S.card = 3 ∧
      ∃ (c₀ c₁ c₂ : V) (hc₀ : c₀ ∉ (S : Set V)) (hc₁ : c₁ ∉ (S : Set V)) (hc₂ : c₂ ∉ (S : Set V)),
        ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨c₀, hc₀⟩ ⟨c₁, hc₁⟩ ∧
        ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨c₀, hc₀⟩ ⟨c₂, hc₂⟩ ∧
        ¬ (G.induce (S : Set V)ᶜ).Reachable ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ := by
  classical
  let SA : Finset V := {H.a 0, H.a 1, H.a 2}
  let SB : Finset V := {H.b 0, H.b 1, H.b 2}
  have hSA_card : SA.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [H.a_inj.ne (by decide : (0 : Fin 3) ≠ 1), H.a_inj.ne (by decide : (0 : Fin 3) ≠ 2),
        H.a_inj.ne (by decide : (1 : Fin 3) ≠ 2)]
  have hSB_card : SB.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [H.b_inj.ne (by decide : (0 : Fin 3) ≠ 1), H.b_inj.ne (by decide : (0 : Fin 3) ≠ 2),
        H.b_inj.ne (by decide : (1 : Fin 3) ≠ 2)]
  have hb_not_SA : ∀ j : Fin 3, H.b j ∉ (SA : Set V) := fun j h => by
    simp only [SA, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h
    · exact H.ab_disj 0 j h.symm
    · exact H.ab_disj 1 j h.symm
    · exact H.ab_disj 2 j h.symm
  have ha_not_SB : ∀ i : Fin 3, H.a i ∉ (SB : Set V) := fun i h => by
    simp only [SB, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h
    · exact H.ab_disj i 0 h
    · exact H.ab_disj i 1 h
    · exact H.ab_disj i 2 h
  by_cases hAsep :
      ¬ (G.induce (SA : Set V)ᶜ).Reachable ⟨H.b 0, hb_not_SA 0⟩ ⟨H.b 1, hb_not_SA 1⟩ ∧
      ¬ (G.induce (SA : Set V)ᶜ).Reachable ⟨H.b 0, hb_not_SA 0⟩ ⟨H.b 2, hb_not_SA 2⟩ ∧
      ¬ (G.induce (SA : Set V)ᶜ).Reachable ⟨H.b 1, hb_not_SA 1⟩ ⟨H.b 2, hb_not_SA 2⟩
  · exact ⟨SA, hSA_card, H.b 0, H.b 1, H.b 2, hb_not_SA 0, hb_not_SA 1, hb_not_SA 2, hAsep.1, hAsep.2.1, hAsep.2.2⟩
  · by_cases hBsep :
        ¬ (G.induce (SB : Set V)ᶜ).Reachable ⟨H.a 0, ha_not_SB 0⟩ ⟨H.a 1, ha_not_SB 1⟩ ∧
        ¬ (G.induce (SB : Set V)ᶜ).Reachable ⟨H.a 0, ha_not_SB 0⟩ ⟨H.a 2, ha_not_SB 2⟩ ∧
        ¬ (G.induce (SB : Set V)ᶜ).Reachable ⟨H.a 1, ha_not_SB 1⟩ ⟨H.a 2, ha_not_SB 2⟩
    · exact ⟨SB, hSB_card, H.a 0, H.a 1, H.a 2, ha_not_SB 0, ha_not_SB 1, ha_not_SB 2, hBsep.1, hBsep.2.1, hBsep.2.2⟩
    · -- Both fail! Extract shortest H-paths QB (between distinct starB's) and QA (between distinct starA's)!
      exfalso
      have hex_B : ∃ n : ℕ, ∃ (j₁ j₂ : Fin 3) (x₁ x₂ : V) (q : List V),
          q.length = n ∧ j₁ ≠ j₂ ∧ x₁ ∈ H.starB j₁ ∧ x₂ ∈ H.starB j₂ ∧
          IsSimplePath G q x₁ x₂ ∧ (∀ z ∈ q, z ∉ (SA : Set V)) := by
        have hreachB : ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧
            (G.induce (SA : Set V)ᶜ).Reachable ⟨H.b j₁, hb_not_SA j₁⟩ ⟨H.b j₂, hb_not_SA j₂⟩ := by
          by_contra hno
          push Not at hno
          exact hAsep ⟨hno 0 1 (by decide), hno 0 2 (by decide), hno 1 2 (by decide)⟩
        obtain ⟨j₁, j₂, hj12, hr⟩ := hreachB
        obtain ⟨q, hq, hqnot⟩ := exists_simplePath_induce (hb_not_SA j₁) (hb_not_SA j₂) hr
        exact ⟨q.length, j₁, j₂, H.b j₁, H.b j₂, q, rfl, hj12,
          ⟨0, (H.path_valid 0 j₁).last_mem, (H.ab_disj 0 j₁).symm⟩,
          ⟨0, (H.path_valid 0 j₂).last_mem, (H.ab_disj 0 j₂).symm⟩, hq, hqnot⟩
      have hex_A : ∃ n : ℕ, ∃ (i₁ i₂ : Fin 3) (y₁ y₂ : V) (q : List V),
          q.length = n ∧ i₁ ≠ i₂ ∧ y₁ ∈ H.starA i₁ ∧ y₂ ∈ H.starA i₂ ∧
          IsSimplePath G q y₁ y₂ ∧ (∀ z ∈ q, z ∉ (SB : Set V)) := by
        have hreachA : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
            (G.induce (SB : Set V)ᶜ).Reachable ⟨H.a i₁, ha_not_SB i₁⟩ ⟨H.a i₂, ha_not_SB i₂⟩ := by
          by_contra hno
          push Not at hno
          exact hBsep ⟨hno 0 1 (by decide), hno 0 2 (by decide), hno 1 2 (by decide)⟩
        obtain ⟨i₁, i₂, hi12, hr⟩ := hreachA
        obtain ⟨q, hq, hqnot⟩ := exists_simplePath_induce (ha_not_SB i₁) (ha_not_SB i₂) hr
        exact ⟨q.length, i₁, i₂, H.a i₁, H.a i₂, q, rfl, hi12,
          ⟨0, (H.path_valid i₁ 0).head_mem, H.ab_disj i₁ 0⟩,
          ⟨0, (H.path_valid i₂ 0).head_mem, H.ab_disj i₂ 0⟩, hq, hqnot⟩
      obtain ⟨j₁, j₂, x₁, x₂, QB, hQBlen, hj12, hx₁, hx₂, hQB, hQBnotSA⟩ := Nat.find_spec hex_B
      obtain ⟨i₁, i₂, y₁, y₂, QA, hQAlen, hi12, hy₁, hy₂, hQA, hQAnotSB⟩ := Nat.find_spec hex_A
      have hQBint : ∀ z ∈ QB, z ≠ x₁ → z ≠ x₂ → z ∉ H.verts := by
        intro z hzQ hzx1 hzx2 ⟨i, j, hzij⟩
        have hz_not_ai : z ≠ H.a i := fun h => hQBnotSA z hzQ (by
          rw [h]; fin_cases i <;> simp [SA])
        have hz_starB : z ∈ H.starB j := ⟨i, hzij, hz_not_ai⟩
        by_cases hj : j = j₁
        · subst hj
          obtain ⟨q₁, q₂, _, heq, _, _, hq2, _⟩ := hQB.split_strict_prefix hzQ hzx1
          have hlt : (z :: q₂).length < Nat.find hex_B := by
            rw [← hQBlen, heq]; simp only [List.length_append, List.length_cons]
            have hne : q₁ ≠ [] := by
              intro hnil; subst hnil; have := hQB.2.2.1; rw [heq] at this; simp at this; exact hzx1 this
            have : 0 < q₁.length := List.length_pos_of_ne_nil hne; omega
          exact Nat.find_min hex_B hlt ⟨j, j₂, z, x₂, z :: q₂, rfl, hj12, hz_starB, hx₂, hq2,
            fun w hw => hQBnotSA w (by rw [heq]; exact List.mem_append_right _ hw)⟩
        · obtain ⟨q₁, q₂, _, heq, hq1, _, _, _⟩ := hQB.split_strict_suffix hzQ hzx2
          have hlt : (q₁ ++ [z]).length < Nat.find hex_B := by
            rw [← hQBlen, heq]; simp only [List.length_append, List.length_cons, List.length_nil]
            have hne : q₂ ≠ [] := by
              intro hnil; subst hnil; have := hQB.2.2.2; rw [heq] at this
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z []),
                List.getLast?_singleton, Option.some.injEq] at this; exact hzx2 this
            have : 0 < q₂.length := List.length_pos_of_ne_nil hne; omega
          exact Nat.find_min hex_B hlt ⟨j₁, j, x₁, z, q₁ ++ [z], rfl, Ne.symm hj, hx₁, hz_starB, hq1,
            fun w hw => hQBnotSA w (by
              rw [heq]; simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with h | rfl; exact List.mem_append_left _ h; exact List.mem_append_right _ List.mem_cons_self)⟩
      have hQAint : ∀ z ∈ QA, z ≠ y₁ → z ≠ y₂ → z ∉ H.verts := by
        intro z hzQ hzy1 hzy2 ⟨i, j, hzij⟩
        have hz_not_bj : z ≠ H.b j := fun h => hQAnotSB z hzQ (by
          rw [h]; fin_cases j <;> simp [SB])
        have hz_starA : z ∈ H.starA i := ⟨j, hzij, hz_not_bj⟩
        by_cases hi : i = i₁
        · subst hi
          obtain ⟨q₁, q₂, _, heq, _, _, hq2, _⟩ := hQA.split_strict_prefix hzQ hzy1
          have hlt : (z :: q₂).length < Nat.find hex_A := by
            rw [← hQAlen, heq]; simp only [List.length_append, List.length_cons]
            have hne : q₁ ≠ [] := by
              intro hnil; subst hnil; have := hQA.2.2.1; rw [heq] at this; simp at this; exact hzy1 this
            have : 0 < q₁.length := List.length_pos_of_ne_nil hne; omega
          exact Nat.find_min hex_A hlt ⟨i, i₂, z, y₂, z :: q₂, rfl, hi12, hz_starA, hy₂, hq2,
            fun w hw => hQAnotSB w (by rw [heq]; exact List.mem_append_right _ hw)⟩
        · obtain ⟨q₁, q₂, _, heq, hq1, _, _, _⟩ := hQA.split_strict_suffix hzQ hzy2
          have hlt : (q₁ ++ [z]).length < Nat.find hex_A := by
            rw [← hQAlen, heq]; simp only [List.length_append, List.length_cons, List.length_nil]
            have hne : q₂ ≠ [] := by
              intro hnil; subst hnil; have := hQA.2.2.2; rw [heq] at this
              simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z []),
                List.getLast?_singleton, Option.some.injEq] at this; exact hzy2 this
            have : 0 < q₂.length := List.length_pos_of_ne_nil hne; omega
          exact Nat.find_min hex_A hlt ⟨i₁, i, y₁, z, q₁ ++ [z], rfl, Ne.symm hi, hy₁, hz_starA, hq1,
            fun w hw => hQAnotSB w (by
              rw [heq]; simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with h | rfl; exact List.mem_append_left _ h; exact List.mem_append_right _ List.mem_cons_self)⟩
      -- Reindex H so i1 = 0, i2 = 1, j1 = 0, j2 = 1!
      obtain ⟨σA, hσA0, hσA1⟩ := exists_perm_fin3 i₁ i₂ hi12
      obtain ⟨σB, hσB0, hσB1⟩ := exists_perm_fin3 j₁ j₂ hj12
      let H' := H.reindex σA σB
      have hstarB_re : ∀ k x, x ∈ H.starB (σB k) → x ∈ H'.starB k := by
        intro k x ⟨i, hi, hna⟩
        exact ⟨σA.symm i, by simpa [H', K33Subdivision.reindex] using hi, by simpa [H', K33Subdivision.reindex] using hna⟩
      have hstarA_re : ∀ k y, y ∈ H.starA (σA k) → y ∈ H'.starA k := by
        intro k y ⟨j, hj, hnb⟩
        exact ⟨σB.symm j, by simpa [H', K33Subdivision.reindex] using hj, by simpa [H', K33Subdivision.reindex] using hnb⟩
      have hx₁' : x₁ ∈ H'.starB 0 := hstarB_re 0 x₁ (hσB0.symm ▸ hx₁)
      have hx₂' : x₂ ∈ H'.starB 1 := hstarB_re 1 x₂ (hσB1.symm ▸ hx₂)
      have hy₁' : y₁ ∈ H'.starA 0 := hstarA_re 0 y₁ (hσA0.symm ▸ hy₁)
      have hy₂' : y₂ ∈ H'.starA 1 := hstarA_re 1 y₂ (hσA1.symm ▸ hy₂)
      have hQBint' : ∀ z ∈ QB, z ≠ x₁ → z ≠ x₂ → z ∉ H'.verts := by rw [H.reindex_verts]; exact hQBint
      have hQAint' : ∀ z ∈ QA, z ≠ y₁ → z ≠ y₂ → z ∉ H'.verts := by rw [H.reindex_verts]; exact hQAint
      -- Now split on whether any of the 4 paths (0,0), (0,1), (1,0), (1,1) is crossed!
      by_cases hc00 : CrossedOn H' 0 0 x₁ y₁
      · exact hno5 (tk33_crossed_00_gives_k5 H' hnov8 x₁ x₂ y₁ y₂ hx₂' hy₂' hc00 QB hQB hQBint' QA hQA hQAint')
      · by_cases hc01 : CrossedOn H' 0 1 x₂ y₁
        · let H1 := H'.reindex (Equiv.refl _) (Equiv.swap 0 1)
          have hQBint1 : ∀ z ∈ QB.reverse, z ≠ x₂ → z ≠ x₁ → z ∉ H1.verts := by
            rw [H'.reindex_verts]; exact fun z hz h2 h1 => hQBint' z (List.mem_reverse.1 hz) h1 h2
          have hQAint1 : ∀ z ∈ QA, z ≠ y₁ → z ≠ y₂ → z ∉ H1.verts := by
            rw [H'.reindex_verts]; exact hQAint'
          have hx1_1 : x₁ ∈ H1.starB 1 := by
            obtain ⟨i, hi, hna⟩ := hx₁'
            exact ⟨i, by simpa [H1, K33Subdivision.reindex] using hi, by simpa [H1, K33Subdivision.reindex] using hna⟩
          have hy2_1 : y₂ ∈ H1.starA 1 := by
            obtain ⟨j, hj, hnb⟩ := hy₂'
            exact ⟨(Equiv.swap 0 1) j, by simpa [H1, K33Subdivision.reindex] using hj, by simpa [H1, K33Subdivision.reindex] using hnb⟩
          have hc : CrossedOn H1 0 0 x₂ y₁ := by simpa [H1, CrossedOn, K33Subdivision.reindex] using hc01
          exact hno5 (tk33_crossed_00_gives_k5 H1 hnov8 x₂ x₁ y₁ y₂ hx1_1 hy2_1 hc QB.reverse hQB.reverse hQBint1 QA hQA hQAint1)
        · by_cases hc10 : CrossedOn H' 1 0 x₁ y₂
          · let H1 := H'.reindex (Equiv.swap 0 1) (Equiv.refl _)
            have hQBint1 : ∀ z ∈ QB, z ≠ x₁ → z ≠ x₂ → z ∉ H1.verts := by
              rw [H'.reindex_verts]; exact hQBint'
            have hQAint1 : ∀ z ∈ QA.reverse, z ≠ y₂ → z ≠ y₁ → z ∉ H1.verts := by
              rw [H'.reindex_verts]; exact fun z hz h2 h1 => hQAint' z (List.mem_reverse.1 hz) h1 h2
            have hx2_1 : x₂ ∈ H1.starB 1 := by
              obtain ⟨i, hi, hna⟩ := hx₂'
              exact ⟨(Equiv.swap 0 1) i, by simpa [H1, K33Subdivision.reindex] using hi, by simpa [H1, K33Subdivision.reindex] using hna⟩
            have hy1_1 : y₁ ∈ H1.starA 1 := by
              obtain ⟨j, hj, hnb⟩ := hy₁'
              exact ⟨j, by simpa [H1, K33Subdivision.reindex] using hj, by simpa [H1, K33Subdivision.reindex] using hnb⟩
            have hc : CrossedOn H1 0 0 x₁ y₂ := by simpa [H1, CrossedOn, K33Subdivision.reindex] using hc10
            exact hno5 (tk33_crossed_00_gives_k5 H1 hnov8 x₁ x₂ y₂ y₁ hx2_1 hy1_1 hc QB hQB hQBint1 QA.reverse hQA.reverse hQAint1)
          · by_cases hc11 : CrossedOn H' 1 1 x₂ y₂
            · let H1 := H'.reindex (Equiv.swap 0 1) (Equiv.swap 0 1)
              have hQBint1 : ∀ z ∈ QB.reverse, z ≠ x₂ → z ≠ x₁ → z ∉ H1.verts := by
                rw [H'.reindex_verts]; exact fun z hz h2 h1 => hQBint' z (List.mem_reverse.1 hz) h1 h2
              have hQAint1 : ∀ z ∈ QA.reverse, z ≠ y₂ → z ≠ y₁ → z ∉ H1.verts := by
                rw [H'.reindex_verts]; exact fun z hz h2 h1 => hQAint' z (List.mem_reverse.1 hz) h1 h2
              have hx1_1 : x₁ ∈ H1.starB 1 := by
                obtain ⟨i, hi, hna⟩ := hx₁'
                exact ⟨(Equiv.swap 0 1) i, by simpa [H1, K33Subdivision.reindex] using hi, by simpa [H1, K33Subdivision.reindex] using hna⟩
              have hy1_1 : y₁ ∈ H1.starA 1 := by
                obtain ⟨j, hj, hnb⟩ := hy₁'
                exact ⟨(Equiv.swap 0 1) j, by simpa [H1, K33Subdivision.reindex] using hj, by simpa [H1, K33Subdivision.reindex] using hnb⟩
              have hc : CrossedOn H1 0 0 x₂ y₂ := by simpa [H1, CrossedOn, K33Subdivision.reindex] using hc11
              exact hno5 (tk33_crossed_00_gives_k5 H1 hnov8 x₂ x₁ y₂ y₁ hx1_1 hy1_1 hc QB.reverse hQB.reverse hQBint1 QA.reverse hQA.reverse hQAint1)
            · exact hno5 (tk33_not_crossed_gives_k5 H' x₁ x₂ y₁ y₂ hx₁' hx₂' hy₁' hy₂' hc00 hc01 hc10 hc11 QB hQB hQBint' QA hQA hQAint')

end OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ hno5 hmax _ hdeg h3conn hnocc ⟨A, B, hA, hB, hAA, hBB, hAB, hadj⟩
  obtain ⟨H⟩ := OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H1.k33_minor_to_subdivision A B hA hB hAA hBB hAB hadj
  have hnov8 := OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H1.no_v8_subdivision hno5 hdeg h3conn
  obtain ⟨S, hScard, c₀, c₁, c₂, hc₀, hc₁, hc₂, h01, h02, h12⟩ :=
    OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H1.tk33_gives_3cut_3comp H hno5 hnov8
  exact OMA.P_arxiv_1809_05975_R1_H2_R1_H2_R1_H1.three_comp_cutset_contradiction
    hno5 hmax h3conn hnocc S hScard c₀ c₁ c₂ hc₀ hc₁ hc₂ h01 h02 h12
