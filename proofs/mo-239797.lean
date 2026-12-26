import OMAStatements.S_mo_239797
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239797.main := by
  intro g n h
  dsimp only
  refine ⟨h, by omega, by omega, by omega, fun hg hn ↦ by subst hg; subst hn; norm_num, fun hn ↦ by subst hn; omega⟩
