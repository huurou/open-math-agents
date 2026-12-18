import OMAReductions.R_oeis_a401614_R1_H2_R1

-- Step oeis-a401614.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a401614.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ (k : ℕ), 9 ≤ k → k ≤ 60 →     ∃ h : Fin k → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * k - 14

open OMA.S_oeis_a401614 OMA.R_oeis_a401614_R1_H2_R1

namespace A401614FiniteSkylines

private def listSkyline (l : List ℕ) (i : Fin l.length) : ℕ := l[i.val]

-- 各長さの具体的な高さを指定し、視認本数と合計高さを検証する。

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline9 : ∃ h : Fin 9 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 9 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 4, 2, 4, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline10 : ∃ h : Fin 10 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 10 - 14 := by
  refine ⟨listSkyline [1, 3, 3, 2, 4, 4, 2, 3, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline11 : ∃ h : Fin 11 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 11 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline12 : ∃ h : Fin 12 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 12 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 5, 2, 4, 2, 2], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline13 : ∃ h : Fin 13 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 13 - 14 := by
  refine ⟨listSkyline [1, 3, 3, 2, 6, 2, 4, 2, 6, 2, 3, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline14 : ∃ h : Fin 14 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 14 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 4, 2, 5, 2, 2], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline15 : ∃ h : Fin 15 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 15 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline16 : ∃ h : Fin 16 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 16 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 4, 4, 3, 3, 5, 5, 3, 3, 4, 4, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline17 : ∃ h : Fin 17 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 17 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 3, 3, 6, 2, 4, 2, 6, 3, 3, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline18 : ∃ h : Fin 18 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 18 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 3, 3, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline19 : ∃ h : Fin 19 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 19 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 4, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline20 : ∃ h : Fin 20 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 20 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 4, 4, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline21 : ∃ h : Fin 21 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 21 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 5, 2, 5, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline22 : ∃ h : Fin 22 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 22 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 6, 2, 4, 4, 2, 6, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline23 : ∃ h : Fin 23 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 23 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 6, 2, 5, 2, 5, 2, 6, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline24 : ∃ h : Fin 24 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 24 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 7, 2, 4, 4, 2, 7, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline25 : ∃ h : Fin 25 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 25 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 4, 4, 2, 8, 2, 4, 4, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline26 : ∃ h : Fin 26 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 26 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 3, 3, 6, 2, 4, 2, 7, 2, 4, 4, 2, 7, 2, 4, 2, 6, 3, 3, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline27 : ∃ h : Fin 27 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 27 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 5, 2, 5, 2, 8, 2, 5, 2, 5, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline28 : ∃ h : Fin 28 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 28 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 3, 3, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline29 : ∃ h : Fin 29 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 29 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 4, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline30 : ∃ h : Fin 30 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 30 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 3, 3, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline31 : ∃ h : Fin 31 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 31 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 2, 4, 2, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline32 : ∃ h : Fin 32 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 32 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 4, 4, 2, 8, 2, 6, 3, 3, 6, 2, 8, 2, 4, 4, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline33 : ∃ h : Fin 33 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 33 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 5, 2, 5, 2, 7, 2, 7, 2, 5, 2, 5, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline34 : ∃ h : Fin 34 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 34 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 4, 2, 6, 3, 3, 8, 2, 4, 4, 2, 8, 3, 3, 6, 2, 4, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline35 : ∃ h : Fin 35 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 35 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 4, 2, 6, 3, 3, 8, 2, 5, 2, 5, 2, 8, 3, 3, 6, 2, 4, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline36 : ∃ h : Fin 36 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 36 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 7, 2, 4, 2, 5, 5, 2, 4, 2, 7, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline37 : ∃ h : Fin 37 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 37 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 7, 2, 4, 2, 6, 2, 6, 2, 4, 2, 7, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline38 : ∃ h : Fin 38 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 38 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 7, 2, 4, 2, 5, 5, 2, 4, 2, 7, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline39 : ∃ h : Fin 39 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 39 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 7, 2, 4, 2, 6, 2, 6, 2, 4, 2, 7, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline40 : ∃ h : Fin 40 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 40 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 6, 3, 3, 8, 3, 3, 8, 3, 3, 6, 2, 4, 2, 7, 2, 4, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline41 : ∃ h : Fin 41 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 41 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 6, 3, 4, 4, 2, 8, 2, 8, 2, 4, 4, 3, 6, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline42 : ∃ h : Fin 42 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 42 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 6, 2, 4, 4, 2, 8, 3, 3, 8, 2, 4, 4, 2, 6, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline43 : ∃ h : Fin 43 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 43 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 2, 6, 3, 4, 4, 2, 8, 2, 8, 2, 4, 4, 3, 6, 2, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline44 : ∃ h : Fin 44 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 44 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 2, 6, 2, 4, 4, 2, 8, 3, 3, 8, 2, 4, 4, 2, 6, 2, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline45 : ∃ h : Fin 45 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 45 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 7, 2, 4, 4, 2, 8, 2, 5, 2, 5, 2, 9, 2, 4, 3, 6, 3, 4, 2, 9, 2, 5, 2, 5, 2, 8, 2, 4, 4, 2, 7, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline46 : ∃ h : Fin 46 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 46 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 5, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 6, 2, 5, 3, 3, 8, 8, 3, 3, 5, 2, 6, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 5, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline47 : ∃ h : Fin 47 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 47 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 7, 2, 4, 3, 6, 3, 4, 2, 8, 2, 8, 2, 4, 3, 6, 3, 4, 2, 7, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline48 : ∃ h : Fin 48 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 48 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 6, 3, 4, 2, 8, 8, 2, 4, 3, 6, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline49 : ∃ h : Fin 49 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 49 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 3, 3, 8, 2, 8, 3, 3, 6, 2, 6, 2, 4, 2, 7, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline50 : ∃ h : Fin 50 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 50 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 3, 4, 2, 8, 8, 2, 4, 3, 6, 2, 6, 2, 4, 2, 7, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline51 : ∃ h : Fin 51 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 51 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 3, 4, 2, 9, 2, 9, 2, 4, 3, 6, 2, 6, 2, 4, 2, 7, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline52 : ∃ h : Fin 52 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 52 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 2, 5, 3, 3, 8, 8, 3, 3, 5, 2, 6, 2, 6, 2, 4, 2, 7, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline53 : ∃ h : Fin 53 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 53 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 2, 5, 3, 3, 9, 2, 9, 3, 3, 5, 2, 6, 2, 6, 2, 4, 2, 7, 2, 7, 3, 3, 5, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline54 : ∃ h : Fin 54 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 54 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 2, 5, 3, 3, 8, 8, 3, 3, 5, 2, 6, 2, 6, 2, 4, 2, 7, 2, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline55 : ∃ h : Fin 55 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 55 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 2, 5, 3, 3, 9, 2, 9, 3, 3, 5, 2, 6, 2, 6, 2, 4, 2, 7, 2, 7, 3, 4, 2, 6, 2, 6, 2, 4, 2, 5, 2, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline56 : ∃ h : Fin 56 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 56 - 14 := by
  refine ⟨listSkyline [1, 3, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 6, 2, 5, 3, 3, 8, 8, 3, 3, 5, 2, 6, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline57 : ∃ h : Fin 57 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 57 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 6, 2, 4, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 2, 5, 3, 3, 8, 8, 2, 4, 4, 2, 6, 2, 7, 2, 6, 2, 4, 4, 2, 7, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline58 : ∃ h : Fin 58 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 58 - 14 := by
  refine ⟨listSkyline [1, 3, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 2, 7, 2, 4, 2, 6, 2, 6, 2, 5, 3, 3, 8, 8, 2, 4, 4, 2, 6, 2, 7, 2, 6, 2, 4, 4, 2, 7, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline59 : ∃ h : Fin 59 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 59 - 14 := by
  refine ⟨listSkyline [1, 3, 2, 5, 2, 4, 2, 6, 2, 5, 3, 3, 7, 2, 7, 2, 4, 2, 6, 2, 6, 3, 4, 2, 9, 2, 9, 2, 4, 3, 6, 2, 4, 2, 7, 2, 6, 2, 4, 4, 2, 8, 2, 8, 3, 3, 5, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem skyline60 : ∃ h : Fin 60 → ℕ, Valid h ∧ (∑ i, h i) ≤ 4 * 60 - 14 := by
  refine ⟨listSkyline [1, 3, 3, 2, 5, 2, 6, 2, 4, 2, 6, 2, 4, 2, 7, 7, 2, 4, 4, 2, 6, 2, 7, 2, 6, 2, 4, 4, 2, 8, 8, 2, 4, 4, 2, 6, 2, 7, 2, 6, 2, 4, 4, 2, 7, 7, 2, 4, 2, 6, 2, 4, 2, 6, 2, 5, 2, 3, 3, 1], ?_, ?_⟩
  · intro i
    rw [← degreeBool_eq_card]
    fin_cases i <;> decide +kernel
  · decide +kernel

end A401614FiniteSkylines

theorem OMA.solution : OMA.R_oeis_a401614_R1_H2_R1.H1 := by
  intro k hlo hhi
  interval_cases k
  · exact A401614FiniteSkylines.skyline9
  · exact A401614FiniteSkylines.skyline10
  · exact A401614FiniteSkylines.skyline11
  · exact A401614FiniteSkylines.skyline12
  · exact A401614FiniteSkylines.skyline13
  · exact A401614FiniteSkylines.skyline14
  · exact A401614FiniteSkylines.skyline15
  · exact A401614FiniteSkylines.skyline16
  · exact A401614FiniteSkylines.skyline17
  · exact A401614FiniteSkylines.skyline18
  · exact A401614FiniteSkylines.skyline19
  · exact A401614FiniteSkylines.skyline20
  · exact A401614FiniteSkylines.skyline21
  · exact A401614FiniteSkylines.skyline22
  · exact A401614FiniteSkylines.skyline23
  · exact A401614FiniteSkylines.skyline24
  · exact A401614FiniteSkylines.skyline25
  · exact A401614FiniteSkylines.skyline26
  · exact A401614FiniteSkylines.skyline27
  · exact A401614FiniteSkylines.skyline28
  · exact A401614FiniteSkylines.skyline29
  · exact A401614FiniteSkylines.skyline30
  · exact A401614FiniteSkylines.skyline31
  · exact A401614FiniteSkylines.skyline32
  · exact A401614FiniteSkylines.skyline33
  · exact A401614FiniteSkylines.skyline34
  · exact A401614FiniteSkylines.skyline35
  · exact A401614FiniteSkylines.skyline36
  · exact A401614FiniteSkylines.skyline37
  · exact A401614FiniteSkylines.skyline38
  · exact A401614FiniteSkylines.skyline39
  · exact A401614FiniteSkylines.skyline40
  · exact A401614FiniteSkylines.skyline41
  · exact A401614FiniteSkylines.skyline42
  · exact A401614FiniteSkylines.skyline43
  · exact A401614FiniteSkylines.skyline44
  · exact A401614FiniteSkylines.skyline45
  · exact A401614FiniteSkylines.skyline46
  · exact A401614FiniteSkylines.skyline47
  · exact A401614FiniteSkylines.skyline48
  · exact A401614FiniteSkylines.skyline49
  · exact A401614FiniteSkylines.skyline50
  · exact A401614FiniteSkylines.skyline51
  · exact A401614FiniteSkylines.skyline52
  · exact A401614FiniteSkylines.skyline53
  · exact A401614FiniteSkylines.skyline54
  · exact A401614FiniteSkylines.skyline55
  · exact A401614FiniteSkylines.skyline56
  · exact A401614FiniteSkylines.skyline57
  · exact A401614FiniteSkylines.skyline58
  · exact A401614FiniteSkylines.skyline59
  · exact A401614FiniteSkylines.skyline60
