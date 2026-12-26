import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1

-- Step mse-5038841.R1.H2.R2.H1.R1.H1: hypothesis H1 of reduction mse-5038841.R1.H2.R2.H1.R1
-- Credit: @ordinarybob

namespace MSE5038841H1

open OMA.S_mse_5038841 Relation

private def coreList : List ℕ :=
  [
   27, 31, 47, 71, 127, 159, 191, 231, 239, 319, 359, 447, 479, 511, 539, 639, 671, 679,
   719, 767, 799, 831, 871, 879, 959, 1007, 1019, 1087, 1151, 1179, 1231, 1247, 1279, 1307, 1327, 1351,
   1407, 1439, 1471, 1511, 1519, 1627, 1639, 1647, 1727, 1791, 1819, 1919, 1951, 1959, 2047, 2111, 2151, 2159,
   2207, 2239, 2279, 2287, 2299, 2431, 2459, 2511, 2527, 2559, 2587, 2591, 2607, 2687, 2719, 2791, 2799, 2879,
   2907, 2919, 2927, 3007, 3039, 3071, 3099, 3199, 3227, 3231, 3239, 3279, 3327, 3391, 3431, 3519, 3559, 3567,
   3711, 3739, 3791, 3839, 3867, 3871, 3911, 3967, 3999, 4031, 4079, 4159, 4187, 4199, 4287, 4319, 4351, 4379,
   4479, 4507, 4511, 4559, 4607, 4639, 4711, 4719, 4767, 4799, 4847, 4859, 4927, 4991, 5087, 5119]

private def exclList : List ℕ :=
  [
   47, 71, 191, 231, 879, 1019, 1087, 1231, 1471, 1511, 1639, 1647, 2151, 2207, 2239, 2279, 2459, 2587,
   2591, 2907, 3099, 3227, 3559, 3871, 3911, 3999, 4159, 4479, 4511, 4559, 4639, 4711, 4767, 4927, 4991, 5191,
   5247, 5311, 5799, 5919, 5951, 5999, 6127, 6139, 6299, 6447, 6631, 6639, 6767, 7071, 7327, 7399, 7579, 7707,
   8159, 8219, 8347, 8991, 9151, 9279, 9599, 9627, 9679, 9759, 9839, 9979, 10047, 10111, 10311, 10367, 10431, 10779,
   10919, 11119, 11247, 11259, 11487, 11751, 11759, 11867, 11887, 12447, 12519, 12671, 12699, 12751, 12927, 13167, 13279, 13467,
   13519, 14111, 14271, 14319, 14399, 14527, 14799, 14879, 15039, 15167, 15407, 15431, 15551, 16239, 16379, 16767, 16871, 16987,
   16999, 17007, 17319, 17471, 17511, 17567, 17639, 17819, 18239, 18587, 19231, 19359, 19391, 19519, 19647, 19679, 19871, 19919,
   19999, 20127, 20159, 20287, 20447]

def survList : List ℕ :=
  [
   27, 31, 127, 159, 239, 319, 359, 447, 479, 511, 539, 639, 671, 679, 719, 767, 799, 831,
   871, 959, 1007, 1151, 1179, 1247, 1279, 1307, 1327, 1351, 1407, 1439, 1519, 1627, 1727, 1791, 1819, 1919,
   1951, 1959, 2047, 2111, 2159, 2287, 2299, 2431, 2511, 2527, 2559, 2607, 2687, 2719, 2791, 2799, 2879, 2919,
   2927, 3007, 3039, 3071, 3199, 3231, 3239, 3279, 3327, 3391, 3431, 3519, 3567, 3711, 3739, 3791, 3839, 3867,
   3967, 4031, 4079, 4187, 4199, 4287, 4319, 4351, 4379, 4507, 4607, 4719, 4799, 4847, 4859, 5087, 5119, 5147,
   5151, 5167, 5279, 5351, 5359, 5439, 5479, 5567, 5599, 5631, 5659, 5759, 5791, 5839, 5887, 5991, 6079, 6207,
   6271, 6351, 6367, 6399, 6427, 6471, 6527, 6559, 6591, 6747, 6759, 6847, 6911, 6939, 7039, 7079, 7167, 7231,
   7271, 7279, 7359, 7407, 7419, 7551, 7631, 7647, 7679, 7711, 7727, 7807, 7839, 7911, 7919, 7999, 8027, 8039,
   8047, 8127, 8191, 8319, 8351, 8359, 8399, 8447, 8511, 8551, 8639, 8679, 8687, 8831, 8859, 8911, 8959, 8987,
   9031, 9087, 9119, 9199, 9307, 9319, 9407, 9439, 9471, 9499, 9631, 9727, 9831, 9887, 9919, 9967, 10207, 10239,
   10267, 10271, 10287, 10399, 10471, 10479, 10559, 10599, 10687, 10719, 10751, 10879, 10911, 10959, 11007, 11039, 11071, 11111,
   11199, 11327, 11391, 11419, 11471, 11519, 11547, 11567, 11591, 11647, 11679, 11711, 11879, 11967, 12031, 12059, 12159, 12191,
   12199, 12287, 12351, 12391, 12399, 12479, 12527, 12539, 12767, 12799, 12827, 12831, 12847, 12959, 13031, 13039, 13119, 13147,
   13159, 13247, 13311, 13339, 13439, 13471, 13479, 13567, 13631, 13671, 13759, 13799, 13807, 13951, 13979, 14031, 14079, 14107,
   14151, 14207, 14239, 14427, 14439, 14559, 14591, 14619, 14719, 14747, 14751, 14847, 14951, 14959, 15007, 15087, 15099, 15231,
   15327, 15359, 15387, 15391, 15487, 15519, 15591, 15599, 15679, 15719, 15807, 15839, 15871, 15899, 15999, 16031, 16039, 16079,
   16127, 16159, 16191, 16231, 16319, 16367, 16447, 16511, 16539, 16591, 16607, 16639, 16667, 16687, 16711, 16799, 16831, 16879,
   17087, 17151, 17179, 17279, 17311, 17407, 17519, 17599, 17647, 17659, 17791, 17871, 17887, 17919, 17947, 17951, 17967, 18047,
   18079, 18151, 18159, 18267, 18279, 18287, 18367, 18399, 18431, 18459, 18559, 18591, 18599, 18639, 18687, 18751, 18791, 18879,
   18919, 18927, 19071, 19099, 19151, 19199, 19227, 19271, 19327, 19439, 19547, 19559, 19711, 19739, 19839, 19867, 19967, 20071,
   20079, 20207, 20219, 20351, 20479]

private def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else if x % 5 = 0 then x / 5 else 3 * x + 1

private lemma step_move (x : ℕ) : Move x (step x) := by
  unfold step
  split_ifs with h2 h5
  · exact Or.inl ⟨Nat.even_iff.mpr h2, rfl⟩
  · exact Or.inr (Or.inl ⟨Nat.odd_iff.mpr (by omega), Nat.dvd_of_mod_eq_zero h5, rfl⟩)
  · exact Or.inr (Or.inr ⟨Nat.odd_iff.mpr (by omega), rfl⟩)

def descend (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    let y := step x
    if y < n then decide (0 < y) else descend n fuel y

lemma descend_sound (n : ℕ) : ∀ fuel x, descend n fuel x = true →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move x m
  | 0, _, h => by simp [descend] at h
  | fuel + 1, x, h => by
    unfold descend at h
    dsimp only at h
    split_ifs at h with hlt
    · exact ⟨step x, of_decide_eq_true h, hlt, .single (step_move x)⟩
    · obtain ⟨m, hm0, hmn, hreach⟩ := descend_sound n fuel (step x) h
      exact ⟨m, hm0, hmn, .head (step_move x) hreach⟩

def checkQ (q : ℕ) : Bool :=
  survList.all fun r =>
    let n := 20480 * q + r
    decide (n < 1000) || descend n 160 n

set_option maxRecDepth 20000 in
private lemma surv_cover :
    coreList.all (fun r => (List.range 4).all (fun k =>
      exclList.contains (r + 5120 * k) || survList.contains (r + 5120 * k))) = true := by
  decide +kernel

lemma mem_survList {n : ℕ} (hc : n % 5120 ∈ coreList) (he : n % 20480 ∉ exclList) :
    n % 20480 ∈ survList := by
  have hk : n % 20480 / 5120 < 4 := by omega
  have hdecomp : n % 20480 = n % 5120 + 5120 * (n % 20480 / 5120) := by omega
  have h1 := List.all_eq_true.mp surv_cover (n % 5120) hc
  have h2 := List.all_eq_true.mp h1 (n % 20480 / 5120) (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h2
  rw [← hdecomp] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 he
  · exact h2

set_option maxRecDepth 20000 in
private lemma check_q0 : checkQ 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q1 : checkQ 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q2 : checkQ 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q3 : checkQ 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q4 : checkQ 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q5 : checkQ 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q6 : checkQ 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q7 : checkQ 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q8 : checkQ 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q9 : checkQ 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q10 : checkQ 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q11 : checkQ 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q12 : checkQ 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q13 : checkQ 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q14 : checkQ 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
private lemma check_q15 : checkQ 15 = true := by decide +kernel

lemma checkQ_all (q : ℕ) (hq : q < 16) : checkQ q = true := by
  interval_cases q
  · exact check_q0
  · exact check_q1
  · exact check_q2
  · exact check_q3
  · exact check_q4
  · exact check_q5
  · exact check_q6
  · exact check_q7
  · exact check_q8
  · exact check_q9
  · exact check_q10
  · exact check_q11
  · exact check_q12
  · exact check_q13
  · exact check_q14
  · exact check_q15

end MSE5038841H1

theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1.H1 := by
  intro n hn hlt hc he
  have hr : n % 20480 ∈ MSE5038841H1.survList := MSE5038841H1.mem_survList hc he
  have hq : n / 20480 < 16 := by omega
  have hchk := List.all_eq_true.mp (MSE5038841H1.checkQ_all (n / 20480) hq) (n % 20480) hr
  dsimp only at hchk
  rw [Nat.div_add_mod] at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with hsmall | hdesc
  · omega
  · exact MSE5038841H1.descend_sound n 160 n hdesc
