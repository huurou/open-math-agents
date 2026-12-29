import OMAReductions.R_oeis_a358074_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a358074_R1_H2_R1_H2_R1.H2 := by
  intro a b hgt hor
  rcases hor with rfl | rfl | rfl <;> omega
