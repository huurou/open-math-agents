import OMAReductions.R_mo_486532_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_486532_R1_H3_R1_H1

open OMA.S_mo_486532

private lemma interior_points_eq {n : ℕ} (K : StarBody n) :
    interior K.points = {x | K.gauge x < 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    change K.gauge x < 1
    rw [mem_interior_iff_mem_nhds] at hx
    have hcont : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    have hlim : Filter.Tendsto (fun t : ℝ => t • x) (nhds (1 : ℝ)) (nhds x) := by
      simpa using hcont.tendsto (1 : ℝ)
    have hpre : {t : ℝ | t • x ∈ K.points} ∈ nhds (1 : ℝ) := hlim hx
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨ε, hε, hball⟩ := hpre
    let t : ℝ := 1 + ε / 2
    have ht_mem : t ∈ Metric.ball (1 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp [t]
      rw [show 1 + ε / 2 - 1 = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
    have htx : K.gauge (t • x) ≤ 1 := hball ht_mem
    have ht_pos : 0 < t := by
      dsimp [t]
      linarith
    have ht_gt : 1 < t := by
      dsimp [t]
      linarith
    rw [K.homogeneous, abs_of_pos ht_pos] at htx
    have hnn : 0 ≤ K.gauge x := K.nonnegative x
    nlinarith
  · refine interior_maximal ?_ ?_
    · intro x hx
      change K.gauge x ≤ 1
      exact le_of_lt (show K.gauge x < 1 from hx)
    · exact isOpen_lt K.continuous continuous_const

end OMA.P_mo_486532_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_486532_R1_H3_R1.H1 := by
  intro n K
  exact OMA.P_mo_486532_R1_H3_R1_H1.interior_points_eq K
