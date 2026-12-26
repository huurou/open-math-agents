import OMAStatements.S_mo_272722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272722.main := by
  intro R _ _ _
  dsimp only
  let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  let s : PrimeSpectrum R := ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
  have hne : η ≠ s := fun h ↦ by
    have heq : (⊥ : Ideal R) = IsLocalRing.maximalIdeal R := congrArg PrimeSpectrum.asIdeal h
    exact IsDiscreteValuationRing.not_a_field R heq.symm
  have htwo : ∀ p : PrimeSpectrum R, p = η ∨ p = s := fun p ↦ by
    by_cases hbot : p.asIdeal = ⊥
    · exact Or.inl (PrimeSpectrum.ext hbot)
    · exact Or.inr (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hbot)))
  have hclosed_s : IsClosed ({s} : Set (PrimeSpectrum R)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr (IsLocalRing.maximalIdeal.isMaximal R)
  have hcompl : ({s} : Set (PrimeSpectrum R))ᶜ = {η} := by
    ext p; constructor
    · intro hp; exact (htwo p).resolve_right hp
    · rintro rfl; exact hne
  have hopen_η : IsOpen ({η} : Set (PrimeSpectrum R)) := by
    rw [← hcompl]; exact hclosed_s.isOpen_compl
  have hdense : closure ({η} : Set (PrimeSpectrum R)) = Set.univ := by
    rw [PrimeSpectrum.closure_singleton η]
    ext p; simp [η, PrimeSpectrum.mem_zeroLocus]
  exact ⟨hne, htwo, hclosed_s, hopen_η, hdense⟩
