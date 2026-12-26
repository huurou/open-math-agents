import OMAReductions.R_mo_486532_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_486532_R1_H3_R1_H2

open OMA.S_mo_486532

private lemma ofReal_det_lt_criticalDeterminant {n : ℕ} (K : StarBody n) (c : ℝ)
    (hc : 0 < c)
    (hlb : ∀ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 → |B.det| < c →
      ∃ z : Fin n → ℤ, z ≠ 0 ∧ K.gauge (B.mulVec (fun i => (z i : ℝ))) < 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (hAlt : |A.det| < c) :
    ENNReal.ofReal |A.det| < criticalDeterminant K := by
  have hlt_c : ENNReal.ofReal |A.det| < ENNReal.ofReal c :=
    (ENNReal.ofReal_lt_ofReal_iff hc).2 hAlt
  have hsub : {x | K.gauge x < 1} ⊆ interior K.points := by
    refine interior_maximal ?_ (isOpen_lt K.continuous continuous_const)
    intro x hx
    change K.gauge x ≤ 1
    exact le_of_lt (show K.gauge x < 1 from hx)
  have hle_cd : ENNReal.ofReal c ≤ criticalDeterminant K := by
    refine le_sInf ?_
    rintro d ⟨B, ⟨hBdet, hBadm⟩, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    obtain ⟨z, hz, hgz⟩ := hlb B hBdet (lt_of_not_ge hlt)
    exact hBadm z hz (hsub (show B.mulVec (fun i => (z i : ℝ)) ∈ {x | K.gauge x < 1} from hgz))
  exact lt_of_lt_of_le hlt_c hle_cd

end OMA.P_mo_486532_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_486532_R1_H3_R1.H2 := by
  intro n K c hc hlb A hAlt
  exact OMA.P_mo_486532_R1_H3_R1_H2.ofReal_det_lt_criticalDeterminant K c hc hlb A hAlt
