import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R1

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H1_R1.H1 := by
  classical
  intro G _ W A T dis sub proper
  have count (p : Sym2 (Fin 25) → Prop) [DecidablePred p] :
      (G.edgeFinset.filter p).card = ∑ e ∈ G.edgeFinset, if p e then 1 else 0 := by
    simp
  simp only [count, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have adj : G.Adj x y := by simpa using he
    have inside (z : Fin 25) (hz : z ∈ W) := Finset.disjoint_left.mp dis hz
    have outside (z : Fin 25) (hz : z ∉ W) : z ∉ T := fun h => hz (sub h)
    simp only [Sym2.forall_mem_pair, Finset.mem_union, Finset.mem_sdiff]
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
    · by_cases tx : x ∈ T <;> by_cases ty : y ∈ T <;>
        simp [hx, hy, inside x hx, inside y hy, tx, ty]
    · by_cases tx : x ∈ T <;> by_cases ay : y ∈ A <;>
        simp [hx, hy, inside x hx, outside y hy, tx, ay]
    · by_cases ax : x ∈ A <;> by_cases ty : y ∈ T <;>
        simp [hx, hy, outside x hx, inside y hy, ax, ty]
    · simp [hx, hy, outside x hx, outside y hy, proper x y adj hx hy]
