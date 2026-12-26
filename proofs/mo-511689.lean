import OMAStatements.S_mo_511689

namespace OMA.P_mo_511689

open OMA.S_mo_511689

variable {g : ℕ → ℕ → ℕ}

lemma le_le {n s t : ℕ} (h : le g n s t) : s ≤ t := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

lemma le_refl' (n s : ℕ) : le g n s s := by
  induction n with
  | zero => exact Nat.le_refl s
  | succ n ih =>
    refine ⟨ih, fun u h1 h2 h3 => ?_⟩
    exact absurd (Nat.le_antisymm (le_le h2) (le_le h1)) h3

lemma chain_club (n : ℕ) : (∀ r s t, le g n r t → le g n s t → r ≤ s → le g n r s) ∧
    (∀ r s t, le g n r s → le g n s t → le g n r t) := by
  induction n with
  | zero => exact ⟨fun r s t _ _ h => h, fun r s t h1 h2 => Nat.le_trans h1 h2⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro r s t hr hs hrs
      have hrs' := h1 r s t hr.1 hs.1 hrs
      exact ⟨hrs', fun u a b c => hr.2 u a (h2 _ _ _ b hs.1) c⟩
    · intro r s t hr hs
      refine ⟨h2 _ _ _ hr.1 hs.1, fun u a b c => ?_⟩
      rcases Nat.le_total u s with h | h
      · exact hr.2 u a (h1 u s t b hs.1 h) c
      · by_cases hu : u = s
        · subst hu; exact hr.2 u a (le_refl' _ _) c
        · have h3 := hs.2 u (h1 s u t hs.1 b h) b hu
          by_cases hsr : s = r
          · rw [← hsr]; exact h3
          · exact (hr.2 s hr.1 (le_refl' _ _) hsr).trans h3

lemma true_path (hg : ∀ n s t, le g n s t → s ≠ t → g n s ≠ g n t) (n : ℕ) :
    (TrueStage g n).Infinite ∧ (∀ s ∈ TrueStage g n, ∀ t ∈ TrueStage g n, s ≤ t → le g n s t) ∧
      (∀ s, ∀ t ∈ TrueStage g n, le g n s t → s ∈ TrueStage g n) ∧
      (∀ H : Set ℕ, H.Infinite → (∀ s ∈ H, ∀ t ∈ H, s ≤ t → le g n s t) → H ⊆ TrueStage g n) := by
  induction n with
  | zero => exact ⟨Set.infinite_univ, fun _ _ _ _ h => h, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.infinite_iff_exists_gt]
      intro N
      classical
      have hex : ∃ x, ∃ u ∈ TrueStage g n, N < u ∧ g n u = x := by
        obtain ⟨u, hu, hN⟩ := h1.exists_gt N
        exact ⟨_, u, hu, hN, rfl⟩
      obtain ⟨u, hu, hN, hx⟩ := Nat.find_spec hex
      refine ⟨u, ⟨hu, fun v hv huv => ?_⟩, hN⟩
      have h5 : g n u ≤ g n v := by
        rw [hx]; exact Nat.find_min' hex ⟨v, hv, hN.trans huv, rfl⟩
      exact lt_of_le_of_ne h5 (hg n u v (h2 u hu v hv huv.le) huv.ne)
    · intro s hs t ht hst
      refine ⟨h2 s hs.1 t ht.1 hst, fun u a b c => ?_⟩
      exact hs.2 u (h3 u t ht.1 b) (lt_of_le_of_ne (le_le a) (Ne.symm c))
    · intro s t ht hst
      have hs := h3 s t ht.1 hst.1
      refine ⟨hs, fun v hv hsv => ?_⟩
      rcases le_or_gt v t with h | h
      · exact hst.2 v (h2 s hs v hv hsv.le) (h2 v hv t ht.1 h) hsv.ne'
      · have h5 := ht.2 v hv h
        by_cases hts : t = s
        · rw [← hts]; exact h5
        · exact (hst.2 t hst.1 (le_refl' _ _) hts).trans h5
    · intro H hH hc s hs
      have h5 := h4 H hH (fun a ha b hb hab => (hc a ha b hb hab).1)
      refine ⟨h5 hs, fun u hu hsu => ?_⟩
      obtain ⟨t, ht, hut⟩ := hH.exists_gt u
      exact (hc s hs t ht (hsu.trans hut).le).2 u (h2 s (h5 hs) u hu hsu.le) (h2 u hu t (h5 ht) hut.le) hsu.ne'

lemma prim (h : ∀ k, Primrec (g k)) (n : ℕ) : PrimrecRel (le g n) := by
  induction n with
  | zero => exact Primrec.nat_le
  | succ n ih =>
    have h1 : PrimrecRel fun (u : ℕ) (p : ℕ × ℕ) => ¬ (le g n p.1 u ∧ le g n u p.2 ∧ u ≠ p.1) ∨ g n p.1 < g n u := by
      refine PrimrecPred.or (PrimrecPred.not (PrimrecPred.and ?_ (PrimrecPred.and ?_ (PrimrecPred.not ?_)))) ?_
      · exact ih.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
      · exact ih.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
      · exact Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
      · exact Primrec.nat_lt.comp ((h n).comp (Primrec.fst.comp Primrec.snd)) ((h n).comp Primrec.fst)
    have h2 : PrimrecPred fun p : ℕ × ℕ =>
        ∀ u ∈ List.range (p.2 + 1), ¬ (le g n p.1 u ∧ le g n u p.2 ∧ u ≠ p.1) ∨ g n p.1 < g n u :=
      h1.forall_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.id
    refine (PrimrecPred.and ih h2).of_eq fun p => ?_
    show _ ↔ le g n p.1 p.2 ∧ ∀ u, le g n p.1 u → le g n u p.2 → u ≠ p.1 → g n p.1 < g n u
    refine and_congr_right fun _ => ⟨fun h3 u a b c => ?_, fun h3 u _ => ?_⟩
    · exact (h3 u (List.mem_range.2 (Nat.lt_succ_of_le (le_le b)))).resolve_left fun h4 => h4 ⟨a, b, c⟩
    · by_cases h4 : le g n p.1 u ∧ le g n u p.2 ∧ u ≠ p.1
      · exact Or.inr (h3 u h4.1 h4.2.1 h4.2.2)
      · exact Or.inl h4

theorem OMA_main : type_of% @OMA.S_mo_511689.main := by
  intro g hg n
  obtain ⟨h1, h2, h3, h4⟩ := true_path hg n
  refine ⟨⟨le_refl' n, (chain_club n).2, fun _ _ => le_le, fun _ _ h => h.1, ?_⟩, ?_, ⟨h1, h2, h3, h4⟩, ?_, fun h => prim h n⟩
  · intro r s t hr hs ht
    exact ⟨hr, fun u a b c => ht.2 u a ((chain_club n).2 _ _ _ b hs) c⟩
  · intro r s t hr hs
    rcases Nat.le_total r s with h | h
    · exact Or.inl ((chain_club n).1 r s t hr hs h)
    · exact Or.inr ((chain_club n).1 s r t hs hr h)
  · intro s hs x hx
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, h2 u hu s hs.1 (not_lt.1 fun h => ?_), rfl⟩
      exact absurd (hs.2 u hu h) (not_lt.2 hx)
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, h3 u s hs.1 hu, rfl⟩

end OMA.P_mo_511689

theorem OMA.solution : type_of% @OMA.S_mo_511689.main := OMA.P_mo_511689.OMA_main
