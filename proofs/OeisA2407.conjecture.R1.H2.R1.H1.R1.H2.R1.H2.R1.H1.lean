import OMAReductions.R_OeisA2407_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `OeisA2407.conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`

For `1010 < M ≤ 1011`, we take `B = 1012 > M` and `k = 1024 ∈ [1012, 2024)`.
Then `3 * k * (k + 1) + 1 = 3148801`, which is prime.
-/

theorem OMA.solution : OMA.R_OeisA2407_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro M _ hM
  refine ⟨1012, by omega, ⟨1024, ?_⟩⟩
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨by omega, Or.inl ?_⟩
  norm_num
