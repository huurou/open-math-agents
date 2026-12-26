import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R3_H1_R1

/-! Credit: @bigdegenenergy for the smooth shifted prime reduction. -/

open Filter

theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R3_H1_R1.H2 := by
  intro F C A hF hC hdyadic
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hdyadic
  filter_upwards [eventually_ge_atTop (2 ^ max J 1 : ℕ)] with x hx
  let j := Nat.log 2 x
  have hj : max J 1 ≤ j := by
    simpa [j] using (Nat.log_mono_right (b := 2) hx)
  have hjJ : J ≤ j := (le_max_left _ _).trans hj
  have hj1 : 1 ≤ j := (le_max_right _ _).trans hj
  have htwo : 2 ≤ (2 : ℕ) ^ j := by
    simpa using pow_le_pow_right' (show 1 ≤ (2 : ℕ) by decide) hj1
  have hx0 : x ≠ 0 := by
    have hh : 0 < (2 : ℕ) ^ max J 1 := by positivity
    exact (hh.trans_le hx).ne'
  have hle : (2 : ℕ) ^ j ≤ x := Nat.pow_log_le_self 2 hx0
  have hlt : x < (2 : ℕ) ^ j * 2 := by
    simpa only [j, pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have htwoR : (2 : ℝ) ≤ 2 ^ j := by exact_mod_cast htwo
  have hleR : (2 : ℝ) ^ j ≤ (x : ℝ) := by exact_mod_cast hle
  have hltR : (x : ℝ) < (2 : ℝ) ^ j * 2 := by exact_mod_cast hlt
  have hlog : 0 < Real.log ((2 : ℝ) ^ j) := Real.log_pos (by linarith)
  have hlogle : Real.log ((2 : ℝ) ^ j) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by positivity) hleR
  have hnum : C / 2 * (x : ℝ) ≤ C * (2 : ℝ) ^ j := by
    have hh := mul_le_mul_of_nonneg_left hltR.le (show 0 ≤ C / 2 by positivity)
    linarith only [hh]
  calc
    (C / 2) * (x : ℝ) / Real.log (x : ℝ) ^ A
      ≤ (C * (2 : ℝ) ^ j) / Real.log (x : ℝ) ^ A :=
        div_le_div_of_nonneg_right hnum (pow_nonneg (hlog.le.trans hlogle) _)
    _ ≤ (C * (2 : ℝ) ^ j) / Real.log ((2 : ℝ) ^ j) ^ A :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hlog _) (pow_le_pow_left₀ hlog.le hlogle _)
    _ ≤ F (2 ^ j) := hJ j hjJ
    _ ≤ F x := hF hle
