import OMAReductions.R_oeis_a350400_R1_H3_R1
import Mathlib

open OMA.S_oeis_a350400

theorem OMA.solution : OMA.R_oeis_a350400_R1_H3_R1.H1 := by
  intro k _ hk h
  -- The filter only removes candidates from the range 0, …, k.
  have bound : b k ≤ k + 1 := by
    calc
      b k ≤ (Finset.range (k + 1)).card := Finset.card_filter_le _ _
      _ = k + 1 := Finset.card_range _
  omega
