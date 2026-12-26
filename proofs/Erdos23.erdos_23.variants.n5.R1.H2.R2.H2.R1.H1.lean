import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1

open SimpleGraph Finset OMA.R_Erdos23_erdos_23_variants_n5_R1

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1.H1 := by
  classical
  intro G _ A T ind dis
  let N := G.neighborFinset
  let S := T ∪ A.filter (fun x => (N x ∩ T).card ≤ (N x \ T).card)
  have out (x) (hx : x ∉ A) : x ∈ S ↔ x ∈ T := by simp [S, hx]
  have dt := Finset.disjoint_left.mp dis
  refine ⟨S, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ A
    · simp [hx, dt hx]
    · simp [hx, out x hx]
  let F := fun x => if x ∈ A then
      (if x ∈ S then N x \ T else N x ∩ T) else N x \ (A ∪ T)
  let D := (A ∪ T).sigma F
  have orient (x y : Fin 25) : (⟨x,y⟩ : Σ _ : Fin 25, Fin 25) ∈ D ↔
      G.Adj x y ∧ ¬ (x ∈ S ↔ y ∈ S) ∧ y ∉ A ∧ (x ∈ A ∨ x ∈ T) := by
    simp only [D, mem_sigma, F, N, mem_union]
    by_cases hx : x ∈ A
    · rw [if_pos hx]
      by_cases hy : y ∈ A
      · split <;> simp [mem_sdiff, ind x hx y hy, hy]
      · rw [out y hy]
        split <;> simp_all only [mem_sdiff, mem_inter, mem_neighborFinset] <;> tauto
    · rw [if_neg hx, out x hx]
      by_cases hy : y ∈ A
      · simp [mem_sdiff, hy]
      · rw [out y hy]
        simp only [mem_sdiff, mem_union, mem_neighborFinset]
        tauto
  let P := fun e : Sym2 (Fin 25) => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)
  have count : D.card = (G.edgeFinset.filter (fun e => ¬ P e)).card := by
    apply card_bij (fun p _ => s(p.1,p.2))
    · rintro ⟨x,y⟩ h
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet, P, same_mk]
      exact ⟨(orient x y |>.mp h).1, (orient x y |>.mp h).2.1⟩
    · rintro ⟨x,y⟩ h ⟨u,v⟩ k eq
      change s(x,y) = s(u,v) at eq
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      rw [orient] at h k
      exact False.elim (h.2.1 ((out _ k.2.2.1).trans
        (iff_of_true (h.2.2.2.resolve_left k.2.2.1)
          (k.2.2.2.resolve_left h.2.2.1) |>.trans (out _ h.2.2.1).symm)))
    · intro e he
      induction e using Sym2.ind with
      | h x y =>
        simp only [mem_filter, mem_edgeFinset, mem_edgeSet, P, same_mk] at he
        by_cases hx : x ∈ A
        · exact ⟨⟨x,y⟩, (orient x y).mpr ⟨he.1, he.2, fun hy => ind x hx y hy he.1,
            Or.inl hx⟩, rfl⟩
        by_cases hy : y ∈ A ∨ y ∈ T
        · exact ⟨⟨y,x⟩, (orient y x).mpr ⟨he.1.symm, fun h => he.2 h.symm, hx, hy⟩,
            Sym2.eq_swap⟩
        have ny : y ∉ A := fun h => hy (.inl h)
        have tx : x ∈ T := by
          rw [out x hx, out y ny] at he
          tauto
        exact ⟨⟨x,y⟩, (orient x y).mpr ⟨he.1, he.2, ny, .inr tx⟩, rfl⟩
  have gain : (∑ x ∈ A, (F x).card) +
      (∑ x ∈ A, min (N x ∩ T).card (N x \ T).card) = ∑ x ∈ A, G.degree x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have part := card_sdiff_add_card_inter (N x) T
    rw [← card_neighborFinset_eq_degree]
    change _ = (N x).card
    simp only [F, hx, if_true, S, mem_union, mem_filter, dt hx, false_or, true_and]
    by_cases h : (N x ∩ T).card ≤ (N x \ T).card
    · rw [if_pos h, min_eq_left h]
      exact part
    · rw [if_neg h, min_eq_right (le_of_not_ge h), add_comm]
      exact part
  have rest : (∑ x ∈ T, (F x).card) = ∑ x ∈ T, (N x \ (A ∪ T)).card := by
    refine sum_congr rfl fun x hx => ?_
    simp [F, show x ∉ A from fun ha => dt ha hx]
  rw [show D = (A ∪ T).sigma F from rfl, card_sigma, sum_union dis, rest] at count
  have total := card_filter_add_card_filter_not (s := G.edgeFinset) P
  unfold N at gain count
  unfold P at total count
  omega
