import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396630 (@huurou, 累積長による上界と数値証明書の検証).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/397042 (@huurou, 展開済みの区間和の検証).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379832 (@para1lel, 区間の安全性判定).
-- Credit: @Pampasgras (weighted union-bound reduction); @walterreade (split at M = 575); @huurou (credited by the distributed stub).
-- Mが576から750までの場合を35組に分け、各組で同じ重み付き区間を使う。
-- 累積長の差を計算し、対象の和に現れる重なりの長さの上界を得る。
-- 証明書の不等式はLeanカーネルで計算する。

namespace RunnerCertificate

private abbrev Pieces := List (Nat × Nat × Nat)

private def total (P : Pieces) : Nat :=
  (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum

-- 周期区間との重なりを、両端点での累積長の差で上から抑える。
private def measureTo (t : Nat) : Nat :=
  5000000 * (t / 47500000) + min (t % 47500000) 5000000

private def piece (x y k : Nat) : Nat :=
  min y (k * 47500000 + 5000000) - max x (k * 47500000)

private theorem bound (x y b n : Nat) :
    ((List.range' b n).map (piece x y)).sum ≤ measureTo y - measureTo (max x (b * 47500000)) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons]
    apply Nat.le_trans (Nat.add_le_add_left (ih (b+1)) _)
    unfold piece measureTo
    omega

private theorem bound' (x y b n : Nat) :
    ((List.range' b n).map (piece x y)).sum ≤ measureTo y - measureTo x := by
  apply Nat.le_trans (bound x y b n)
  unfold measureTo
  omega



-- 余りの不足分を1周期分から引き、累積した長さを求める。
private def upto (t : Nat) : Nat :=
  Nat.sub (Nat.mul 5000000 (Nat.add (Nat.div t 47500000) 1)) (Nat.sub 5000000 (Nat.mod t 47500000))

private def share (w x y h : Nat) : Nat :=
  let a := Nat.mul 19 w
  Nat.mul h (Nat.sub (upto (Nat.add (Nat.mul a y) 2500000)) (upto (Nat.add (Nat.mul a x) 2500000)))

private def partialSum (w : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (x,y,h)::ps => Nat.add (share w x y h) (partialSum w ps)

-- 展開済みの区間和を使い、指定した範囲を順に検査する。
private def testFn (f : Nat → Nat) (z w : Nat) : Nat → Bool
 | 0 => true
 | n+1 => bif Nat.ble (Nat.mul 100000 (f w)) (Nat.mul z w) then testFn f z (Nat.add w 1) n else false

private theorem upto_eq (t : Nat) : upto t = measureTo t := by
  change 5000000 * (t / 47500000 + 1) - (5000000 - t % 47500000) =
    5000000 * (t / 47500000) + min (t % 47500000) 5000000
  omega

private theorem share_eq (w x y h : Nat) :
    share w x y h = h * (measureTo (19*w*y + 2500000) - measureTo (19*w*x + 2500000)) := by
  unfold share
  simp only [upto_eq]
  rfl

private def bad (w : Nat) (P : Pieces) : Nat :=
  (P.map fun p => p.2.2 * ((List.range' (w * p.1 / 2500000)
    (w * p.2.1 / 2500000 + 2 - w * p.1 / 2500000)).map fun k =>
      min (19 * w * p.2.1 + 2500000) ((19 * k + 2) * 2500000) -
        max (19 * w * p.1 + 2500000) (19 * k * 2500000)).sum).sum

private theorem bad_le (w : Nat) (P : Pieces) : bad w P ≤ partialSum w P := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    rcases p with ⟨x, y, h⟩
    unfold bad at *
    rw [List.map_cons, List.sum_cons, partialSum, share_eq]
    have hp : (fun k : Nat =>
        min (19 * w * y + 2500000) ((19 * k + 2) * 2500000) -
          max (19 * w * x + 2500000) (19 * k * 2500000)) =
        piece (19 * w * x + 2500000) (19 * w * y + 2500000) := by
      funext k
      unfold piece
      have hscale : 19 * k * 2500000 = k * 47500000 := by
        rw [Nat.mul_comm 19 k, Nat.mul_assoc]
      simp only [Nat.add_mul, hscale]
    dsimp only [Prod.fst, Prod.snd]
    rw [hp]
    exact Nat.add_le_add (Nat.mul_le_mul_left h (bound' _ _ _ _)) ih

private theorem windowFn (ps : List (Nat × Nat × Nat)) (f : Nat → Nat)
    (z : Nat) (hf : ∀ w, f w = partialSum w ps)
    (start n w : Nat)
    (h : testFn f (19999 * 19 * z) start n = true)
    (hstart : start ≤ w) (hend : w < start + n) :
    100000 * partialSum w ps ≤ 19999 * (19 * w * z) := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    rw [testFn, Bool.cond_eq_ite] at h
    split at h
    · rename_i hfirst
      by_cases hw : w = start
      · subst w
        rw [Nat.ble_eq, hf] at hfirst
        change 100000 * partialSum start ps ≤ 19999 * 19 * z * start at hfirst
        simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hfirst
      · exact ih (start + 1) h (by omega) (by omega)
    · contradiction

private theorem rangeBounds {start len w : Nat} (hw : w ∈ List.range' start len) :
    start ≤ w ∧ w < start + len := by
  rw [List.mem_range'] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  omega

-- 同じ区間に対する安全性判定を、組内で共通の速度範囲にまとめる。
private def checkPieceVs (x y : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | v, n + 1 =>
    let q := v * x / 2500000
    (Nat.ble ((19 * q + 1) * 2500000) (19 * v * x) &&
      Nat.ble (19 * v * y) ((19 * q + 18) * 2500000)) &&
      checkPieceVs x y (v + 1) n

private theorem checkPieceVs_sound (x y : Nat) : ∀ (n start : Nat),
    checkPieceVs x y start n = true → ∀ v, start ≤ v → v < start + n →
    (19 * (v * x / 2500000) + 1) * 2500000 ≤ 19 * v * x ∧
      19 * v * y ≤ (19 * (v * x / 2500000) + 18) * 2500000
  | 0, _, _, _, _, h => by omega
  | n + 1, start, h, v, hlo, hhi => by
    simp only [checkPieceVs, Bool.and_eq_true, Nat.ble_eq] at h
    by_cases hv : v = start
    · subst v
      exact h.1
    · exact checkPieceVs_sound x y n (start + 1) h.2 v (by omega) (by omega)

private def checkPieces (start n : Nat) : Pieces → Bool
  | [] => true
  | p :: ps => (Nat.blt p.1 p.2.1 && checkPieceVs p.1 p.2.1 start n) && checkPieces start n ps

private theorem checkPieces_sound (start n : Nat) : ∀ P : Pieces,
    checkPieces start n P = true → ∀ p ∈ P, p.1 < p.2.1 ∧
    (∀ v, start ≤ v → v < start + n →
      (19 * (v * p.1 / 2500000) + 1) * 2500000 ≤ 19 * v * p.1 ∧
        19 * v * p.2.1 ≤ (19 * (v * p.1 / 2500000) + 18) * 2500000)
  | [], _, _, hp => by simp at hp
  | p :: ps, h, q, hq => by
    simp only [checkPieces, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact ⟨h.1.1, checkPieceVs_sound q.1 q.2.1 n start h.1.2⟩
    · exact checkPieces_sound start n ps h.2 q hq'

private def tail (W : Nat) (P : Pieces) : Nat :=
  (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
      (38 * (W + 1) * (p.2.1 - p.1) + 42 * 2500000)).sum

private def Target (M : Nat) : Prop :=
    ∃ (Q W an ad bn bd : Nat) (P : List (Nat × Nat × Nat)),
        0 < Q ∧ 1023 ≤ W ∧ 0 < ad ∧ 0 < bd ∧ bn * ad ≤ an * bd ∧ 4 * an * bd + bn * ad < ad * bd ∧
        0 < (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum ∧
        (∀ p ∈ P, p.1 < p.2.1 ∧ ∀ v ∈ List.range' (M - 6) 13,
          (19 * (v * p.1 / Q) + 1) * Q ≤ 19 * v * p.1 ∧ 19 * v * p.2.1 ≤ (19 * (v * p.1 / Q) + 18) * Q) ∧
        (∀ w ∈ List.range' 1 W,
          ad * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ an * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        (∀ w ∈ List.range' 1024 (W - 1023),
          bd * (P.map fun p => p.2.2 * ((List.range' (w * p.1 / Q) (w * p.2.1 / Q + 2 - w * p.1 / Q)).map
              fun k => min (19 * w * p.2.1 + Q) ((19 * k + 2) * Q) - max (19 * w * p.1 + Q) (19 * k * Q)).sum).sum
            ≤ bn * (19 * w * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)) ∧
        bd * (P.map fun p => p.2.2 * min (361 * (W + 1) * (p.2.1 - p.1))
            (38 * (W + 1) * (p.2.1 - p.1) + 42 * Q)).sum
          ≤ bn * (361 * (W + 1) * (P.map fun p => p.2.2 * (p.2.1 - p.1)).sum)

private theorem assemble {M W start n : Nat} {P : Pieces}
    (hW : 1023 ≤ W) (hpos : 0 < total P)
    (hp : checkPieces start n P = true)
    (hstart : start ≤ M - 6) (hend : M - 6 + 13 ≤ start + n)
    (hw : ∀ w : Nat, 1 ≤ w → w < 1 + W →
      100000 * partialSum w P ≤ 19999 * (19 * w * total P))
    (htail : 100000 * tail W P ≤ 19999 * (361 * (W + 1) * total P)) :
    Target M := by
  refine ⟨2500000, W, 19999, 100000, 19999, 100000, P, by decide, hW,
    by decide, by decide, by decide, by decide, hpos, ?_, ?_, ?_, htail⟩
  · intro p hm
    obtain ⟨hxy, hv⟩ := checkPieces_sound start n P hp p hm
    refine ⟨hxy, fun v hmem => hv v (by have := rangeBounds hmem; omega)
      (by have := rangeBounds hmem; omega)⟩
  · intro w hmem
    obtain ⟨h1, h2⟩ := rangeBounds hmem
    exact Nat.le_trans (Nat.mul_le_mul_left _ (bad_le w P)) (hw w h1 h2)
  · intro w hmem
    obtain ⟨h1, h2⟩ := rangeBounds hmem
    exact Nat.le_trans (Nat.mul_le_mul_left _ (bad_le w P)) (hw w (by omega) (by omega))

private def ps0 : Pieces :=
  [(807918, 808336, 15539),
  (1216095, 1216932, 29036),
  (1005475, 1005767, 61654),
  (823604, 824330, 19482),
  (83565, 85099, 17755),
  (992495, 992802, 36209),
  (611337, 611658, 34099),
  (109880, 110696, 12042),
  (489917, 490137, 34326),
  (131810, 132028, 99960),
  (625231, 625846, 29896),
  (632865, 633336, 34456),
  (845240, 845928, 22623),
  (614560, 614953, 44863),
  (994252, 994534, 50269),
  (1213901, 1214681, 31328),
  (1220362, 1221310, 18121),
  (816465, 817077, 32604),
  (87951, 89365, 21867),
  (813582, 814130, 21951),
  (836483, 837381, 13392),
  (1209627, 1210295, 21364),
  (1003721, 1004048, 39905),
  (1007236, 1007493, 57870),
  (820738, 821448, 27869),
  (1001972, 1002335, 46162),
  (1207563, 1208175, 32373),
  (92337, 93632, 12729),
  (628502, 629055, 35496),
  (79179, 80833, 9391)]

private def score0 (w : Nat) : Nat :=
  Nat.add (share w 807918 808336 15539) (Nat.add (share w 1216095 1216932 29036) (Nat.add (share w 1005475 1005767 61654) (Nat.add (share w 823604 824330 19482) (Nat.add (share w 83565 85099 17755) (Nat.add (share w 992495 992802 36209) (Nat.add (share w 611337 611658 34099) (Nat.add (share w 109880 110696 12042) (Nat.add (share w 489917 490137 34326) (Nat.add (share w 131810 132028 99960) (Nat.add (share w 625231 625846 29896) (Nat.add (share w 632865 633336 34456) (Nat.add (share w 845240 845928 22623) (Nat.add (share w 614560 614953 44863) (Nat.add (share w 994252 994534 50269) (Nat.add (share w 1213901 1214681 31328) (Nat.add (share w 1220362 1221310 18121) (Nat.add (share w 816465 817077 32604) (Nat.add (share w 87951 89365 21867) (Nat.add (share w 813582 814130 21951) (Nat.add (share w 836483 837381 13392) (Nat.add (share w 1209627 1210295 21364) (Nat.add (share w 1003721 1004048 39905) (Nat.add (share w 1007236 1007493 57870) (Nat.add (share w 820738 821448 27869) (Nat.add (share w 1001972 1002335 46162) (Nat.add (share w 1207563 1208175 32373) (Nat.add (share w 92337 93632 12729) (Nat.add (share w 628502 629055 35496) (Nat.add (share w 79179 80833 9391) (0))))))))))))))))))))))))))))))
private theorem score0_eq (w : Nat) : score0 w = partialSum w ps0 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_0 : testFn score0 (19999 * 19 * total ps0) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_1 : testFn score0 (19999 * 19 * total ps0) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_2 : testFn score0 (19999 * 19 * total ps0) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_3 : testFn score0 (19999 * 19 * total ps0) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_4 : testFn score0 (19999 * 19 * total ps0) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_5 : testFn score0 (19999 * 19 * total ps0) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_6 : testFn score0 (19999 * 19 * total ps0) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_7 : testFn score0 (19999 * 19 * total ps0) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_8 : testFn score0 (19999 * 19 * total ps0) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_9 : testFn score0 (19999 * 19 * total ps0) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_10 : testFn score0 (19999 * 19 * total ps0) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_11 : testFn score0 (19999 * 19 * total ps0) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_12 : testFn score0 (19999 * 19 * total ps0) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_13 : testFn score0 (19999 * 19 * total ps0) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_14 : testFn score0 (19999 * 19 * total ps0) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_15 : testFn score0 (19999 * 19 * total ps0) 5761 162 = true := by
  decide +kernel

private theorem weights0 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5922) :
    100000 * partialSum w ps0 ≤ 19999 * (19 * w * total ps0) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps0 score0 (total ps0) score0_eq 1 384 w ws0_0 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 385 384 w ws0_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps0 score0 (total ps0) score0_eq 769 384 w ws0_2 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 1153 384 w ws0_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps0 score0 (total ps0) score0_eq 1537 384 w ws0_4 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 1921 384 w ws0_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps0 score0 (total ps0) score0_eq 2305 384 w ws0_6 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 2689 384 w ws0_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps0 score0 (total ps0) score0_eq 3073 384 w ws0_8 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 3457 384 w ws0_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps0 score0 (total ps0) score0_eq 3841 384 w ws0_10 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 4225 384 w ws0_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps0 score0 (total ps0) score0_eq 4609 384 w ws0_12 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 4993 384 w ws0_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps0 score0 (total ps0) score0_eq 5377 384 w ws0_14 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 5761 162 w ws0_15 (by omega) (by omega)

private theorem group0 {M : Nat} (hlo : 576 ≤ M) (hhi : M ≤ 580) : Target M := by
  have hpieces : checkPieces 570 17 ps0 = true := by decide +kernel
  refine assemble (W := 5922) (by decide) (by decide +kernel) hpieces ?_ ?_ weights0 ?_
  · omega
  · omega
  · decide +kernel

private def ps1 : Pieces :=
  [(95882, 97070, 30579),
  (1210037, 1210709, 14828),
  (497673, 498038, 29093),
  (999374, 999771, 51276),
  (624163, 624771, 44464),
  (87186, 88609, 10194),
  (632811, 633279, 40301),
  (617820, 618284, 36375),
  (633909, 634295, 27204),
  (415478, 415716, 48718),
  (850923, 851471, 37455),
  (1005428, 1005718, 18411),
  (490003, 490222, 38669),
  (992559, 992864, 44346),
  (1205807, 1206368, 43336),
  (612469, 612814, 29675),
  (818020, 818662, 16828),
  (810920, 811403, 27153),
  (995986, 996305, 30035),
  (823653, 824424, 19626),
  (91534, 92839, 13908),
  (820866, 821510, 18925),
  (1212088, 1212814, 38924),
  (505409, 505728, 51020),
  (74142, 75919, 7790),
  (1007173, 1007429, 61854),
  (1216325, 1217162, 33422),
  (82838, 84379, 11144),
  (845116, 845801, 18256),
  (819409, 820084, 23306),
  (636041, 636448, 35853)]

private def score1 (w : Nat) : Nat :=
  Nat.add (share w 95882 97070 30579) (Nat.add (share w 1210037 1210709 14828) (Nat.add (share w 497673 498038 29093) (Nat.add (share w 999374 999771 51276) (Nat.add (share w 624163 624771 44464) (Nat.add (share w 87186 88609 10194) (Nat.add (share w 632811 633279 40301) (Nat.add (share w 617820 618284 36375) (Nat.add (share w 633909 634295 27204) (Nat.add (share w 415478 415716 48718) (Nat.add (share w 850923 851471 37455) (Nat.add (share w 1005428 1005718 18411) (Nat.add (share w 490003 490222 38669) (Nat.add (share w 992559 992864 44346) (Nat.add (share w 1205807 1206368 43336) (Nat.add (share w 612469 612814 29675) (Nat.add (share w 818020 818662 16828) (Nat.add (share w 810920 811403 27153) (Nat.add (share w 995986 996305 30035) (Nat.add (share w 823653 824424 19626) (Nat.add (share w 91534 92839 13908) (Nat.add (share w 820866 821510 18925) (Nat.add (share w 1212088 1212814 38924) (Nat.add (share w 505409 505728 51020) (Nat.add (share w 74142 75919 7790) (Nat.add (share w 1007173 1007429 61854) (Nat.add (share w 1216325 1217162 33422) (Nat.add (share w 82838 84379 11144) (Nat.add (share w 845116 845801 18256) (Nat.add (share w 819409 820084 23306) (Nat.add (share w 636041 636448 35853) (0)))))))))))))))))))))))))))))))
private theorem score1_eq (w : Nat) : score1 w = partialSum w ps1 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_0 : testFn score1 (19999 * 19 * total ps1) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_1 : testFn score1 (19999 * 19 * total ps1) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_2 : testFn score1 (19999 * 19 * total ps1) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_3 : testFn score1 (19999 * 19 * total ps1) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_4 : testFn score1 (19999 * 19 * total ps1) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_5 : testFn score1 (19999 * 19 * total ps1) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_6 : testFn score1 (19999 * 19 * total ps1) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_7 : testFn score1 (19999 * 19 * total ps1) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_8 : testFn score1 (19999 * 19 * total ps1) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_9 : testFn score1 (19999 * 19 * total ps1) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_10 : testFn score1 (19999 * 19 * total ps1) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_11 : testFn score1 (19999 * 19 * total ps1) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_12 : testFn score1 (19999 * 19 * total ps1) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_13 : testFn score1 (19999 * 19 * total ps1) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_14 : testFn score1 (19999 * 19 * total ps1) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_15 : testFn score1 (19999 * 19 * total ps1) 5761 89 = true := by
  decide +kernel

private theorem weights1 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 5849) :
    100000 * partialSum w ps1 ≤ 19999 * (19 * w * total ps1) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps1 score1 (total ps1) score1_eq 1 384 w ws1_0 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 385 384 w ws1_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps1 score1 (total ps1) score1_eq 769 384 w ws1_2 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 1153 384 w ws1_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps1 score1 (total ps1) score1_eq 1537 384 w ws1_4 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 1921 384 w ws1_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps1 score1 (total ps1) score1_eq 2305 384 w ws1_6 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 2689 384 w ws1_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps1 score1 (total ps1) score1_eq 3073 384 w ws1_8 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 3457 384 w ws1_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps1 score1 (total ps1) score1_eq 3841 384 w ws1_10 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 4225 384 w ws1_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps1 score1 (total ps1) score1_eq 4609 384 w ws1_12 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 4993 384 w ws1_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps1 score1 (total ps1) score1_eq 5377 384 w ws1_14 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 5761 89 w ws1_15 (by omega) (by omega)

private theorem group1 {M : Nat} (hlo : 581 ≤ M) (hhi : M ≤ 585) : Target M := by
  have hpieces : checkPieces 575 17 ps1 = true := by decide +kernel
  refine assemble (W := 5849) (by decide) (by decide +kernel) hpieces ?_ ?_ weights1 ?_
  · omega
  · omega
  · decide +kernel

private def ps2 : Pieces :=
  [(1007945, 1008182, 22713),
  (1204080, 1204592, 28390),
  (829347, 830238, 4888),
  (631670, 632155, 37619),
  (622070, 622626, 41170),
  (629538, 630030, 29785),
  (1210306, 1210980, 26149),
  (510518, 510757, 64889),
  (1218709, 1219600, 9753),
  (840745, 841529, 15985),
  (613667, 614035, 22275),
  (617869, 618330, 29174),
  (845055, 845738, 28973),
  (1212470, 1213198, 25696),
  (816720, 817329, 24853),
  (103676, 104645, 8907),
  (509644, 509896, 27766),
  (1071656, 1071810, 57116),
  (1002809, 1003150, 31645),
  (495188, 495462, 42994),
  (1001938, 1002296, 34857),
  (852206, 852720, 14040),
  (99365, 100450, 13010),
  (1007112, 1007366, 38017),
  (1214507, 1215290, 40917),
  (82124, 83671, 22304),
  (634875, 635300, 32644),
  (77814, 79477, 11347),
  (995163, 995462, 37919),
  (107986, 108839, 27994),
  (846447, 847094, 21585),
  (819549, 820220, 21249),
  (496020, 496350, 48689),
  (818174, 818738, 22603),
  (1208275, 1208895, 13558)]

private def score2 (w : Nat) : Nat :=
  Nat.add (share w 1007945 1008182 22713) (Nat.add (share w 1204080 1204592 28390) (Nat.add (share w 829347 830238 4888) (Nat.add (share w 631670 632155 37619) (Nat.add (share w 622070 622626 41170) (Nat.add (share w 629538 630030 29785) (Nat.add (share w 1210306 1210980 26149) (Nat.add (share w 510518 510757 64889) (Nat.add (share w 1218709 1219600 9753) (Nat.add (share w 840745 841529 15985) (Nat.add (share w 613667 614035 22275) (Nat.add (share w 617869 618330 29174) (Nat.add (share w 845055 845738 28973) (Nat.add (share w 1212470 1213198 25696) (Nat.add (share w 816720 817329 24853) (Nat.add (share w 103676 104645 8907) (Nat.add (share w 509644 509896 27766) (Nat.add (share w 1071656 1071810 57116) (Nat.add (share w 1002809 1003150 31645) (Nat.add (share w 495188 495462 42994) (Nat.add (share w 1001938 1002296 34857) (Nat.add (share w 852206 852720 14040) (Nat.add (share w 99365 100450 13010) (Nat.add (share w 1007112 1007366 38017) (Nat.add (share w 1214507 1215290 40917) (Nat.add (share w 82124 83671 22304) (Nat.add (share w 634875 635300 32644) (Nat.add (share w 77814 79477 11347) (Nat.add (share w 995163 995462 37919) (Nat.add (share w 107986 108839 27994) (Nat.add (share w 846447 847094 21585) (Nat.add (share w 819549 820220 21249) (Nat.add (share w 496020 496350 48689) (Nat.add (share w 818174 818738 22603) (Nat.add (share w 1208275 1208895 13558) (0)))))))))))))))))))))))))))))))))))
private theorem score2_eq (w : Nat) : score2 w = partialSum w ps2 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_0 : testFn score2 (19999 * 19 * total ps2) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_1 : testFn score2 (19999 * 19 * total ps2) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_2 : testFn score2 (19999 * 19 * total ps2) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_3 : testFn score2 (19999 * 19 * total ps2) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_4 : testFn score2 (19999 * 19 * total ps2) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_5 : testFn score2 (19999 * 19 * total ps2) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_6 : testFn score2 (19999 * 19 * total ps2) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_7 : testFn score2 (19999 * 19 * total ps2) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_8 : testFn score2 (19999 * 19 * total ps2) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_9 : testFn score2 (19999 * 19 * total ps2) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_10 : testFn score2 (19999 * 19 * total ps2) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_11 : testFn score2 (19999 * 19 * total ps2) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_12 : testFn score2 (19999 * 19 * total ps2) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_13 : testFn score2 (19999 * 19 * total ps2) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_14 : testFn score2 (19999 * 19 * total ps2) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_15 : testFn score2 (19999 * 19 * total ps2) 5761 265 = true := by
  decide +kernel

private theorem weights2 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6025) :
    100000 * partialSum w ps2 ≤ 19999 * (19 * w * total ps2) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps2 score2 (total ps2) score2_eq 1 384 w ws2_0 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 385 384 w ws2_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps2 score2 (total ps2) score2_eq 769 384 w ws2_2 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 1153 384 w ws2_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps2 score2 (total ps2) score2_eq 1537 384 w ws2_4 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 1921 384 w ws2_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps2 score2 (total ps2) score2_eq 2305 384 w ws2_6 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 2689 384 w ws2_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps2 score2 (total ps2) score2_eq 3073 384 w ws2_8 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 3457 384 w ws2_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps2 score2 (total ps2) score2_eq 3841 384 w ws2_10 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 4225 384 w ws2_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps2 score2 (total ps2) score2_eq 4609 384 w ws2_12 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 4993 384 w ws2_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps2 score2 (total ps2) score2_eq 5377 384 w ws2_14 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 5761 265 w ws2_15 (by omega) (by omega)

private theorem group2 {M : Nat} (hlo : 586 ≤ M) (hhi : M ≤ 590) : Target M := by
  have hpieces : checkPieces 580 17 ps2 = true := by decide +kernel
  refine assemble (W := 6025) (by decide) (by decide +kernel) hpieces ?_ ?_ weights2 ?_
  · omega
  · omega
  · decide +kernel

private def ps3 : Pieces :=
  [(992683, 992985, 38981),
  (510428, 510667, 38083),
  (821053, 821751, 42719),
  (852013, 852526, 28422),
  (418314, 418540, 37063),
  (1208553, 1209176, 50113),
  (499387, 499775, 46998),
  (1219021, 1219911, 16132),
  (132704, 132892, 63792),
  (102790, 103774, 12209),
  (615860, 616272, 16429),
  (89969, 91295, 22086),
  (1007051, 1007305, 38249),
  (637979, 638344, 55384),
  (823847, 824561, 35470),
  (500225, 500615, 20048),
  (494358, 494656, 40613),
  (1212720, 1213450, 34500),
  (843496, 844207, 13966),
  (808553, 808975, 25411),
  (613743, 614109, 44784),
  (94243, 95454, 23414),
  (497712, 498072, 53847),
  (625224, 625823, 21817),
  (1214862, 1215645, 23693),
  (812720, 813234, 18722),
  (111337, 112093, 7014),
  (77148, 78816, 15014),
  (1204386, 1204903, 10099),
  (628431, 628947, 14170),
  (621053, 621581, 20137),
  (633728, 634170, 25464),
  (496053, 496381, 34895)]

private def score3 (w : Nat) : Nat :=
  Nat.add (share w 992683 992985 38981) (Nat.add (share w 510428 510667 38083) (Nat.add (share w 821053 821751 42719) (Nat.add (share w 852013 852526 28422) (Nat.add (share w 418314 418540 37063) (Nat.add (share w 1208553 1209176 50113) (Nat.add (share w 499387 499775 46998) (Nat.add (share w 1219021 1219911 16132) (Nat.add (share w 132704 132892 63792) (Nat.add (share w 102790 103774 12209) (Nat.add (share w 615860 616272 16429) (Nat.add (share w 89969 91295 22086) (Nat.add (share w 1007051 1007305 38249) (Nat.add (share w 637979 638344 55384) (Nat.add (share w 823847 824561 35470) (Nat.add (share w 500225 500615 20048) (Nat.add (share w 494358 494656 40613) (Nat.add (share w 1212720 1213450 34500) (Nat.add (share w 843496 844207 13966) (Nat.add (share w 808553 808975 25411) (Nat.add (share w 613743 614109 44784) (Nat.add (share w 94243 95454 23414) (Nat.add (share w 497712 498072 53847) (Nat.add (share w 625224 625823 21817) (Nat.add (share w 1214862 1215645 23693) (Nat.add (share w 812720 813234 18722) (Nat.add (share w 111337 112093 7014) (Nat.add (share w 77148 78816 15014) (Nat.add (share w 1204386 1204903 10099) (Nat.add (share w 628431 628947 14170) (Nat.add (share w 621053 621581 20137) (Nat.add (share w 633728 634170 25464) (Nat.add (share w 496053 496381 34895) (0)))))))))))))))))))))))))))))))))
private theorem score3_eq (w : Nat) : score3 w = partialSum w ps3 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_0 : testFn score3 (19999 * 19 * total ps3) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_1 : testFn score3 (19999 * 19 * total ps3) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_2 : testFn score3 (19999 * 19 * total ps3) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_3 : testFn score3 (19999 * 19 * total ps3) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_4 : testFn score3 (19999 * 19 * total ps3) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_5 : testFn score3 (19999 * 19 * total ps3) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_6 : testFn score3 (19999 * 19 * total ps3) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_7 : testFn score3 (19999 * 19 * total ps3) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_8 : testFn score3 (19999 * 19 * total ps3) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_9 : testFn score3 (19999 * 19 * total ps3) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_10 : testFn score3 (19999 * 19 * total ps3) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_11 : testFn score3 (19999 * 19 * total ps3) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_12 : testFn score3 (19999 * 19 * total ps3) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_13 : testFn score3 (19999 * 19 * total ps3) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_14 : testFn score3 (19999 * 19 * total ps3) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_15 : testFn score3 (19999 * 19 * total ps3) 5761 316 = true := by
  decide +kernel

private theorem weights3 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6076) :
    100000 * partialSum w ps3 ≤ 19999 * (19 * w * total ps3) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps3 score3 (total ps3) score3_eq 1 384 w ws3_0 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 385 384 w ws3_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps3 score3 (total ps3) score3_eq 769 384 w ws3_2 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 1153 384 w ws3_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps3 score3 (total ps3) score3_eq 1537 384 w ws3_4 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 1921 384 w ws3_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps3 score3 (total ps3) score3_eq 2305 384 w ws3_6 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 2689 384 w ws3_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps3 score3 (total ps3) score3_eq 3073 384 w ws3_8 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 3457 384 w ws3_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps3 score3 (total ps3) score3_eq 3841 384 w ws3_10 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 4225 384 w ws3_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps3 score3 (total ps3) score3_eq 4609 384 w ws3_12 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 4993 384 w ws3_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps3 score3 (total ps3) score3_eq 5377 384 w ws3_14 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 5761 316 w ws3_15 (by omega) (by omega)

private theorem group3 {M : Nat} (hlo : 591 ≤ M) (hhi : M ≤ 595) : Target M := by
  have hpieces : checkPieces 585 17 ps3 = true := by decide +kernel
  refine assemble (W := 6076) (by decide) (by decide +kernel) hpieces ?_ ?_ weights3 ?_
  · omega
  · omega
  · decide +kernel

private def ps4 : Pieces :=
  [(610779, 611076, 11614),
  (499393, 499776, 48067),
  (821175, 821810, 30145),
  (490252, 490471, 35745),
  (504461, 504749, 48006),
  (509481, 509732, 30084),
  (1213089, 1213821, 40219),
  (622109, 622658, 22843),
  (847681, 848292, 31751),
  (84969, 86416, 17693),
  (613817, 614183, 18873),
  (76495, 78165, 11149),
  (849040, 849617, 25089),
  (510340, 510578, 81210),
  (615920, 616331, 40121),
  (131579, 131796, 87253),
  (851918, 852431, 23928),
  (1210962, 1211641, 21287),
  (616940, 617374, 15481),
  (825300, 826048, 20003),
  (1221340, 1222281, 19787),
  (1215094, 1215878, 26978),
  (89207, 90541, 25959),
  (611788, 612108, 40962),
  (1208964, 1209591, 26054),
  (80732, 82291, 13567),
  (1005290, 1005576, 57733),
  (629446, 629964, 42792),
  (837787, 838625, 23562),
  (1002761, 1003098, 49097)]

private def score4 (w : Nat) : Nat :=
  Nat.add (share w 610779 611076 11614) (Nat.add (share w 499393 499776 48067) (Nat.add (share w 821175 821810 30145) (Nat.add (share w 490252 490471 35745) (Nat.add (share w 504461 504749 48006) (Nat.add (share w 509481 509732 30084) (Nat.add (share w 1213089 1213821 40219) (Nat.add (share w 622109 622658 22843) (Nat.add (share w 847681 848292 31751) (Nat.add (share w 84969 86416 17693) (Nat.add (share w 613817 614183 18873) (Nat.add (share w 76495 78165 11149) (Nat.add (share w 849040 849617 25089) (Nat.add (share w 510340 510578 81210) (Nat.add (share w 615920 616331 40121) (Nat.add (share w 131579 131796 87253) (Nat.add (share w 851918 852431 23928) (Nat.add (share w 1210962 1211641 21287) (Nat.add (share w 616940 617374 15481) (Nat.add (share w 825300 826048 20003) (Nat.add (share w 1221340 1222281 19787) (Nat.add (share w 1215094 1215878 26978) (Nat.add (share w 89207 90541 25959) (Nat.add (share w 611788 612108 40962) (Nat.add (share w 1208964 1209591 26054) (Nat.add (share w 80732 82291 13567) (Nat.add (share w 1005290 1005576 57733) (Nat.add (share w 629446 629964 42792) (Nat.add (share w 837787 838625 23562) (Nat.add (share w 1002761 1003098 49097) (0))))))))))))))))))))))))))))))
private theorem score4_eq (w : Nat) : score4 w = partialSum w ps4 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_0 : testFn score4 (19999 * 19 * total ps4) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_1 : testFn score4 (19999 * 19 * total ps4) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_2 : testFn score4 (19999 * 19 * total ps4) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_3 : testFn score4 (19999 * 19 * total ps4) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_4 : testFn score4 (19999 * 19 * total ps4) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_5 : testFn score4 (19999 * 19 * total ps4) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_6 : testFn score4 (19999 * 19 * total ps4) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_7 : testFn score4 (19999 * 19 * total ps4) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_8 : testFn score4 (19999 * 19 * total ps4) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_9 : testFn score4 (19999 * 19 * total ps4) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_10 : testFn score4 (19999 * 19 * total ps4) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_11 : testFn score4 (19999 * 19 * total ps4) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_12 : testFn score4 (19999 * 19 * total ps4) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_13 : testFn score4 (19999 * 19 * total ps4) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_14 : testFn score4 (19999 * 19 * total ps4) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_15 : testFn score4 (19999 * 19 * total ps4) 5761 297 = true := by
  decide +kernel

private theorem weights4 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6057) :
    100000 * partialSum w ps4 ≤ 19999 * (19 * w * total ps4) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps4 score4 (total ps4) score4_eq 1 384 w ws4_0 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 385 384 w ws4_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps4 score4 (total ps4) score4_eq 769 384 w ws4_2 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 1153 384 w ws4_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps4 score4 (total ps4) score4_eq 1537 384 w ws4_4 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 1921 384 w ws4_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps4 score4 (total ps4) score4_eq 2305 384 w ws4_6 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 2689 384 w ws4_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps4 score4 (total ps4) score4_eq 3073 384 w ws4_8 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 3457 384 w ws4_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps4 score4 (total ps4) score4_eq 3841 384 w ws4_10 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 4225 384 w ws4_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps4 score4 (total ps4) score4_eq 4609 384 w ws4_12 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 4993 384 w ws4_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps4 score4 (total ps4) score4_eq 5377 384 w ws4_14 (by omega) (by omega)
        · exact windowFn ps4 score4 (total ps4) score4_eq 5761 297 w ws4_15 (by omega) (by omega)

private theorem group4 {M : Nat} (hlo : 596 ≤ M) (hhi : M ≤ 600) : Target M := by
  have hpieces : checkPieces 590 17 ps4 = true := by decide +kernel
  refine assemble (W := 6057) (by decide) (by decide +kernel) hpieces ?_ ?_ weights4 ?_
  · omega
  · omega
  · decide +kernel

private def ps5 : Pieces :=
  [(510254, 510491, 25306),
  (620085, 620584, 29318),
  (492019, 492267, 39349),
  (1209233, 1209862, 48914),
  (843342, 844046, 13677),
  (1001890, 1002239, 29183),
  (847537, 848144, 40366),
  (1215437, 1216222, 36089),
  (1223620, 1224611, 13103),
  (819888, 820550, 35149),
  (832183, 833112, 11110),
  (848961, 849537, 29801),
  (992804, 993102, 52700),
  (88457, 89801, 25212),
  (506073, 506373, 34683),
  (96860, 97984, 24775),
  (1211345, 1212027, 40936),
  (631491, 631967, 30502),
  (639853, 640178, 41669),
  (622147, 622689, 43353),
  (825340, 826121, 8422),
  (84255, 85709, 17466),
  (500222, 500604, 52419),
  (614970, 615357, 53817),
  (988685, 988928, 44859),
  (134675, 134809, 97121),
  (995283, 995577, 57906),
  (101062, 102075, 12707),
  (813024, 813537, 16640)]

private def score5 (w : Nat) : Nat :=
  Nat.add (share w 510254 510491 25306) (Nat.add (share w 620085 620584 29318) (Nat.add (share w 492019 492267 39349) (Nat.add (share w 1209233 1209862 48914) (Nat.add (share w 843342 844046 13677) (Nat.add (share w 1001890 1002239 29183) (Nat.add (share w 847537 848144 40366) (Nat.add (share w 1215437 1216222 36089) (Nat.add (share w 1223620 1224611 13103) (Nat.add (share w 819888 820550 35149) (Nat.add (share w 832183 833112 11110) (Nat.add (share w 848961 849537 29801) (Nat.add (share w 992804 993102 52700) (Nat.add (share w 88457 89801 25212) (Nat.add (share w 506073 506373 34683) (Nat.add (share w 96860 97984 24775) (Nat.add (share w 1211345 1212027 40936) (Nat.add (share w 631491 631967 30502) (Nat.add (share w 639853 640178 41669) (Nat.add (share w 622147 622689 43353) (Nat.add (share w 825340 826121 8422) (Nat.add (share w 84255 85709 17466) (Nat.add (share w 500222 500604 52419) (Nat.add (share w 614970 615357 53817) (Nat.add (share w 988685 988928 44859) (Nat.add (share w 134675 134809 97121) (Nat.add (share w 995283 995577 57906) (Nat.add (share w 101062 102075 12707) (Nat.add (share w 813024 813537 16640) (0)))))))))))))))))))))))))))))
private theorem score5_eq (w : Nat) : score5 w = partialSum w ps5 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_0 : testFn score5 (19999 * 19 * total ps5) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_1 : testFn score5 (19999 * 19 * total ps5) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_2 : testFn score5 (19999 * 19 * total ps5) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_3 : testFn score5 (19999 * 19 * total ps5) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_4 : testFn score5 (19999 * 19 * total ps5) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_5 : testFn score5 (19999 * 19 * total ps5) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_6 : testFn score5 (19999 * 19 * total ps5) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_7 : testFn score5 (19999 * 19 * total ps5) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_8 : testFn score5 (19999 * 19 * total ps5) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_9 : testFn score5 (19999 * 19 * total ps5) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_10 : testFn score5 (19999 * 19 * total ps5) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_11 : testFn score5 (19999 * 19 * total ps5) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_12 : testFn score5 (19999 * 19 * total ps5) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_13 : testFn score5 (19999 * 19 * total ps5) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_14 : testFn score5 (19999 * 19 * total ps5) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_15 : testFn score5 (19999 * 19 * total ps5) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_16 : testFn score5 (19999 * 19 * total ps5) 6145 36 = true := by
  decide +kernel

private theorem weights5 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6180) :
    100000 * partialSum w ps5 ≤ 19999 * (19 * w * total ps5) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps5 score5 (total ps5) score5_eq 1 384 w ws5_0 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 385 384 w ws5_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps5 score5 (total ps5) score5_eq 769 384 w ws5_2 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 1153 384 w ws5_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps5 score5 (total ps5) score5_eq 1537 384 w ws5_4 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 1921 384 w ws5_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps5 score5 (total ps5) score5_eq 2305 384 w ws5_6 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 2689 384 w ws5_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps5 score5 (total ps5) score5_eq 3073 384 w ws5_8 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 3457 384 w ws5_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps5 score5 (total ps5) score5_eq 3841 384 w ws5_10 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 4225 384 w ws5_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps5 score5 (total ps5) score5_eq 4609 384 w ws5_12 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 4993 384 w ws5_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps5 score5 (total ps5) score5_eq 5377 384 w ws5_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps5 score5 (total ps5) score5_eq 5761 384 w ws5_15 (by omega) (by omega)
          · exact windowFn ps5 score5 (total ps5) score5_eq 6145 36 w ws5_16 (by omega) (by omega)

private theorem group5 {M : Nat} (hlo : 601 ≤ M) (hhi : M ≤ 605) : Target M := by
  have hpieces : checkPieces 595 17 ps5 = true := by decide +kernel
  refine assemble (W := 6180) (by decide) (by decide +kernel) hpieces ?_ ?_ weights5 ?_
  · omega
  · omega
  · decide +kernel

private def ps6 : Pieces :=
  [(1205571, 1206103, 48485),
  (505185, 505494, 39322),
  (844645, 845314, 25760),
  (625220, 625802, 28703),
  (818619, 819248, 10296),
  (496149, 496470, 39314),
  (503547, 503851, 39981),
  (633553, 633932, 41692),
  (714505, 714654, 63264),
  (1211597, 1212280, 17533),
  (509324, 509573, 46132),
  (1215662, 1216447, 22045),
  (995321, 995614, 43662),
  (848805, 849379, 30112),
  (843242, 843942, 40825),
  (91886, 93130, 20527),
  (634547, 634964, 48325),
  (999399, 999780, 43172),
  (992863, 993159, 33816),
  (610964, 611261, 26031),
  (638693, 639036, 40467),
  (1221805, 1222742, 9849),
  (79386, 80955, 17915),
  (75220, 76896, 17461),
  (501877, 502235, 34462),
  (1207532, 1208114, 35567),
  (635601, 636000, 41359),
  (1213688, 1214423, 20405),
  (850220, 850762, 49290),
  (112720, 113422, 24345),
  (825418, 826193, 4791)]

private def score6 (w : Nat) : Nat :=
  Nat.add (share w 1205571 1206103 48485) (Nat.add (share w 505185 505494 39322) (Nat.add (share w 844645 845314 25760) (Nat.add (share w 625220 625802 28703) (Nat.add (share w 818619 819248 10296) (Nat.add (share w 496149 496470 39314) (Nat.add (share w 503547 503851 39981) (Nat.add (share w 633553 633932 41692) (Nat.add (share w 714505 714654 63264) (Nat.add (share w 1211597 1212280 17533) (Nat.add (share w 509324 509573 46132) (Nat.add (share w 1215662 1216447 22045) (Nat.add (share w 995321 995614 43662) (Nat.add (share w 848805 849379 30112) (Nat.add (share w 843242 843942 40825) (Nat.add (share w 91886 93130 20527) (Nat.add (share w 634547 634964 48325) (Nat.add (share w 999399 999780 43172) (Nat.add (share w 992863 993159 33816) (Nat.add (share w 610964 611261 26031) (Nat.add (share w 638693 639036 40467) (Nat.add (share w 1221805 1222742 9849) (Nat.add (share w 79386 80955 17915) (Nat.add (share w 75220 76896 17461) (Nat.add (share w 501877 502235 34462) (Nat.add (share w 1207532 1208114 35567) (Nat.add (share w 635601 636000 41359) (Nat.add (share w 1213688 1214423 20405) (Nat.add (share w 850220 850762 49290) (Nat.add (share w 112720 113422 24345) (Nat.add (share w 825418 826193 4791) (0)))))))))))))))))))))))))))))))
private theorem score6_eq (w : Nat) : score6 w = partialSum w ps6 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_0 : testFn score6 (19999 * 19 * total ps6) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_1 : testFn score6 (19999 * 19 * total ps6) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_2 : testFn score6 (19999 * 19 * total ps6) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_3 : testFn score6 (19999 * 19 * total ps6) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_4 : testFn score6 (19999 * 19 * total ps6) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_5 : testFn score6 (19999 * 19 * total ps6) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_6 : testFn score6 (19999 * 19 * total ps6) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_7 : testFn score6 (19999 * 19 * total ps6) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_8 : testFn score6 (19999 * 19 * total ps6) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_9 : testFn score6 (19999 * 19 * total ps6) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_10 : testFn score6 (19999 * 19 * total ps6) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_11 : testFn score6 (19999 * 19 * total ps6) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_12 : testFn score6 (19999 * 19 * total ps6) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_13 : testFn score6 (19999 * 19 * total ps6) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_14 : testFn score6 (19999 * 19 * total ps6) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_15 : testFn score6 (19999 * 19 * total ps6) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_16 : testFn score6 (19999 * 19 * total ps6) 6145 24 = true := by
  decide +kernel

private theorem weights6 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6168) :
    100000 * partialSum w ps6 ≤ 19999 * (19 * w * total ps6) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps6 score6 (total ps6) score6_eq 1 384 w ws6_0 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 385 384 w ws6_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps6 score6 (total ps6) score6_eq 769 384 w ws6_2 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 1153 384 w ws6_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps6 score6 (total ps6) score6_eq 1537 384 w ws6_4 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 1921 384 w ws6_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps6 score6 (total ps6) score6_eq 2305 384 w ws6_6 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 2689 384 w ws6_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps6 score6 (total ps6) score6_eq 3073 384 w ws6_8 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 3457 384 w ws6_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps6 score6 (total ps6) score6_eq 3841 384 w ws6_10 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 4225 384 w ws6_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps6 score6 (total ps6) score6_eq 4609 384 w ws6_12 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 4993 384 w ws6_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps6 score6 (total ps6) score6_eq 5377 384 w ws6_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps6 score6 (total ps6) score6_eq 5761 384 w ws6_15 (by omega) (by omega)
          · exact windowFn ps6 score6 (total ps6) score6_eq 6145 24 w ws6_16 (by omega) (by omega)

private theorem group6 {M : Nat} (hlo : 606 ≤ M) (hhi : M ≤ 610) : Target M := by
  have hpieces : checkPieces 600 17 ps6 = true := by decide +kernel
  refine assemble (W := 6168) (by decide) (by decide +kernel) hpieces ?_ ?_ weights6 ?_
  · omega
  · omega
  · decide +kernel

private def ps7 : Pieces :=
  [(492148, 492394, 12208),
  (841802, 842529, 9680),
  (620180, 620671, 22332),
  (812006, 812489, 35871),
  (615100, 615484, 35806),
  (837676, 838497, 8514),
  (1215993, 1216779, 30004),
  (1224045, 1225030, 4998),
  (992920, 993215, 74531),
  (418249, 418467, 23417),
  (115920, 116535, 9798),
  (86995, 88354, 12379),
  (818761, 819387, 26442),
  (1211968, 1212654, 30844),
  (1209890, 1210526, 32291),
  (91127, 92380, 16061),
  (814729, 815269, 49725),
  (82863, 84329, 31680),
  (628317, 628820, 41440),
  (990551, 990737, 53364),
  (505143, 505450, 63915),
  (627280, 627807, 32012),
  (501862, 502217, 51509),
  (845927, 846561, 30685),
  (70466, 72251, 5929),
  (637552, 637913, 42162),
  (807968, 808363, 14654),
  (1007618, 1007852, 64706),
  (1006818, 1007068, 48142),
  (1213922, 1214658, 35854),
  (1205858, 1206394, 6359),
  (630366, 630855, 27429),
  (634484, 634900, 9651)]

private def score7 (w : Nat) : Nat :=
  Nat.add (share w 492148 492394 12208) (Nat.add (share w 841802 842529 9680) (Nat.add (share w 620180 620671 22332) (Nat.add (share w 812006 812489 35871) (Nat.add (share w 615100 615484 35806) (Nat.add (share w 837676 838497 8514) (Nat.add (share w 1215993 1216779 30004) (Nat.add (share w 1224045 1225030 4998) (Nat.add (share w 992920 993215 74531) (Nat.add (share w 418249 418467 23417) (Nat.add (share w 115920 116535 9798) (Nat.add (share w 86995 88354 12379) (Nat.add (share w 818761 819387 26442) (Nat.add (share w 1211968 1212654 30844) (Nat.add (share w 1209890 1210526 32291) (Nat.add (share w 91127 92380 16061) (Nat.add (share w 814729 815269 49725) (Nat.add (share w 82863 84329 31680) (Nat.add (share w 628317 628820 41440) (Nat.add (share w 990551 990737 53364) (Nat.add (share w 505143 505450 63915) (Nat.add (share w 627280 627807 32012) (Nat.add (share w 501862 502217 51509) (Nat.add (share w 845927 846561 30685) (Nat.add (share w 70466 72251 5929) (Nat.add (share w 637552 637913 42162) (Nat.add (share w 807968 808363 14654) (Nat.add (share w 1007618 1007852 64706) (Nat.add (share w 1006818 1007068 48142) (Nat.add (share w 1213922 1214658 35854) (Nat.add (share w 1205858 1206394 6359) (Nat.add (share w 630366 630855 27429) (Nat.add (share w 634484 634900 9651) (0)))))))))))))))))))))))))))))))))
private theorem score7_eq (w : Nat) : score7 w = partialSum w ps7 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_0 : testFn score7 (19999 * 19 * total ps7) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_1 : testFn score7 (19999 * 19 * total ps7) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_2 : testFn score7 (19999 * 19 * total ps7) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_3 : testFn score7 (19999 * 19 * total ps7) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_4 : testFn score7 (19999 * 19 * total ps7) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_5 : testFn score7 (19999 * 19 * total ps7) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_6 : testFn score7 (19999 * 19 * total ps7) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_7 : testFn score7 (19999 * 19 * total ps7) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_8 : testFn score7 (19999 * 19 * total ps7) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_9 : testFn score7 (19999 * 19 * total ps7) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_10 : testFn score7 (19999 * 19 * total ps7) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_11 : testFn score7 (19999 * 19 * total ps7) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_12 : testFn score7 (19999 * 19 * total ps7) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_13 : testFn score7 (19999 * 19 * total ps7) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_14 : testFn score7 (19999 * 19 * total ps7) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_15 : testFn score7 (19999 * 19 * total ps7) 5761 344 = true := by
  decide +kernel

private theorem weights7 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6104) :
    100000 * partialSum w ps7 ≤ 19999 * (19 * w * total ps7) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps7 score7 (total ps7) score7_eq 1 384 w ws7_0 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 385 384 w ws7_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps7 score7 (total ps7) score7_eq 769 384 w ws7_2 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 1153 384 w ws7_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps7 score7 (total ps7) score7_eq 1537 384 w ws7_4 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 1921 384 w ws7_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps7 score7 (total ps7) score7_eq 2305 384 w ws7_6 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 2689 384 w ws7_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps7 score7 (total ps7) score7_eq 3073 384 w ws7_8 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 3457 384 w ws7_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps7 score7 (total ps7) score7_eq 3841 384 w ws7_10 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 4225 384 w ws7_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps7 score7 (total ps7) score7_eq 4609 384 w ws7_12 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 4993 384 w ws7_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps7 score7 (total ps7) score7_eq 5377 384 w ws7_14 (by omega) (by omega)
        · exact windowFn ps7 score7 (total ps7) score7_eq 5761 344 w ws7_15 (by omega) (by omega)

private theorem group7 {M : Nat} (hlo : 611 ≤ M) (hhi : M ≤ 615) : Target M := by
  have hpieces : checkPieces 605 17 ps7 = true := by decide +kernel
  refine assemble (W := 6104) (by decide) (by decide +kernel) hpieces ?_ ?_ weights7 ?_
  · omega
  · omega
  · decide +kernel

private def ps8 : Pieces :=
  [(821525, 822206, 21931),
  (1210275, 1210913, 22038),
  (633385, 633817, 28493),
  (1007556, 1007789, 39545),
  (416882, 417124, 19268),
  (832211, 833118, 5674),
  (624211, 624785, 26534),
  (1212211, 1212899, 15611),
  (65790, 67681, 19679),
  (617199, 617624, 46397),
  (490566, 490783, 59947),
  (1208211, 1208800, 42965),
  (493791, 494066, 62136),
  (1214268, 1215005, 46096),
  (998613, 998969, 33154),
  (627265, 627789, 26681),
  (86282, 87649, 13578),
  (847188, 847789, 23366),
  (1005117, 1005398, 66943),
  (851280, 851789, 29008),
  (636430, 636808, 32408),
  (73987, 75668, 6409),
  (805500, 805840, 13714),
  (1216211, 1216997, 14888),
  (622202, 622735, 21869),
  (818901, 819456, 33040),
  (844478, 845141, 11989),
  (488993, 489181, 64419),
  (1000216, 1000592, 30401),
  (613192, 613532, 43690),
  (90380, 91642, 21034),
  (82183, 83655, 4693),
  (509172, 509419, 26455),
  (820211, 820863, 30923)]

private def score8 (w : Nat) : Nat :=
  Nat.add (share w 821525 822206 21931) (Nat.add (share w 1210275 1210913 22038) (Nat.add (share w 633385 633817 28493) (Nat.add (share w 1007556 1007789 39545) (Nat.add (share w 416882 417124 19268) (Nat.add (share w 832211 833118 5674) (Nat.add (share w 624211 624785 26534) (Nat.add (share w 1212211 1212899 15611) (Nat.add (share w 65790 67681 19679) (Nat.add (share w 617199 617624 46397) (Nat.add (share w 490566 490783 59947) (Nat.add (share w 1208211 1208800 42965) (Nat.add (share w 493791 494066 62136) (Nat.add (share w 1214268 1215005 46096) (Nat.add (share w 998613 998969 33154) (Nat.add (share w 627265 627789 26681) (Nat.add (share w 86282 87649 13578) (Nat.add (share w 847188 847789 23366) (Nat.add (share w 1005117 1005398 66943) (Nat.add (share w 851280 851789 29008) (Nat.add (share w 636430 636808 32408) (Nat.add (share w 73987 75668 6409) (Nat.add (share w 805500 805840 13714) (Nat.add (share w 1216211 1216997 14888) (Nat.add (share w 622202 622735 21869) (Nat.add (share w 818901 819456 33040) (Nat.add (share w 844478 845141 11989) (Nat.add (share w 488993 489181 64419) (Nat.add (share w 1000216 1000592 30401) (Nat.add (share w 613192 613532 43690) (Nat.add (share w 90380 91642 21034) (Nat.add (share w 82183 83655 4693) (Nat.add (share w 509172 509419 26455) (Nat.add (share w 820211 820863 30923) (0))))))))))))))))))))))))))))))))))
private theorem score8_eq (w : Nat) : score8 w = partialSum w ps8 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_0 : testFn score8 (19999 * 19 * total ps8) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_1 : testFn score8 (19999 * 19 * total ps8) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_2 : testFn score8 (19999 * 19 * total ps8) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_3 : testFn score8 (19999 * 19 * total ps8) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_4 : testFn score8 (19999 * 19 * total ps8) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_5 : testFn score8 (19999 * 19 * total ps8) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_6 : testFn score8 (19999 * 19 * total ps8) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_7 : testFn score8 (19999 * 19 * total ps8) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_8 : testFn score8 (19999 * 19 * total ps8) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_9 : testFn score8 (19999 * 19 * total ps8) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_10 : testFn score8 (19999 * 19 * total ps8) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_11 : testFn score8 (19999 * 19 * total ps8) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_12 : testFn score8 (19999 * 19 * total ps8) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_13 : testFn score8 (19999 * 19 * total ps8) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_14 : testFn score8 (19999 * 19 * total ps8) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_15 : testFn score8 (19999 * 19 * total ps8) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_16 : testFn score8 (19999 * 19 * total ps8) 6145 22 = true := by
  decide +kernel

private theorem weights8 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6166) :
    100000 * partialSum w ps8 ≤ 19999 * (19 * w * total ps8) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps8 score8 (total ps8) score8_eq 1 384 w ws8_0 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 385 384 w ws8_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps8 score8 (total ps8) score8_eq 769 384 w ws8_2 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 1153 384 w ws8_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps8 score8 (total ps8) score8_eq 1537 384 w ws8_4 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 1921 384 w ws8_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps8 score8 (total ps8) score8_eq 2305 384 w ws8_6 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 2689 384 w ws8_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps8 score8 (total ps8) score8_eq 3073 384 w ws8_8 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 3457 384 w ws8_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps8 score8 (total ps8) score8_eq 3841 384 w ws8_10 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 4225 384 w ws8_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps8 score8 (total ps8) score8_eq 4609 384 w ws8_12 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 4993 384 w ws8_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps8 score8 (total ps8) score8_eq 5377 384 w ws8_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps8 score8 (total ps8) score8_eq 5761 384 w ws8_15 (by omega) (by omega)
          · exact windowFn ps8 score8 (total ps8) score8_eq 6145 22 w ws8_16 (by omega) (by omega)

private theorem group8 {M : Nat} (hlo : 616 ≤ M) (hhi : M ≤ 620) : Target M := by
  have hpieces : checkPieces 610 17 ps8 = true := by decide +kernel
  refine assemble (W := 6166) (by decide) (by decide +kernel) hpieces ?_ ?_ weights8 ?_
  · omega
  · omega
  · decide +kernel

private def ps9 : Pieces :=
  [(625214, 625781, 18480),
  (1236342, 1237611, 6457),
  (1214495, 1215233, 45958),
  (811020, 811474, 50626),
  (841678, 842398, 16655),
  (1212570, 1213260, 32774),
  (1204646, 1205143, 42930),
  (1000214, 1000587, 32892),
  (631281, 631746, 33859),
  (985059, 985247, 37852),
  (1005867, 1006130, 37038),
  (848428, 848997, 28722),
  (421608, 421765, 71479),
  (101840, 102802, 11654),
  (817670, 818263, 36739),
  (994662, 994932, 32384),
  (626231, 626775, 29376),
  (1007495, 1007727, 75122),
  (505060, 505363, 36591),
  (993033, 993325, 41106),
  (1202590, 1203038, 9504),
  (821638, 822315, 39726),
  (81515, 82992, 15614),
  (1216532, 1217318, 12317),
  (636356, 636733, 56772),
  (504279, 504560, 76913),
  (85580, 86954, 20495),
  (77450, 79030, 20591),
  (632305, 632752, 23174),
  (97775, 98840, 4726),
  (617248, 617672, 35898)]

private def score9 (w : Nat) : Nat :=
  Nat.add (share w 625214 625781 18480) (Nat.add (share w 1236342 1237611 6457) (Nat.add (share w 1214495 1215233 45958) (Nat.add (share w 811020 811474 50626) (Nat.add (share w 841678 842398 16655) (Nat.add (share w 1212570 1213260 32774) (Nat.add (share w 1204646 1205143 42930) (Nat.add (share w 1000214 1000587 32892) (Nat.add (share w 631281 631746 33859) (Nat.add (share w 985059 985247 37852) (Nat.add (share w 1005867 1006130 37038) (Nat.add (share w 848428 848997 28722) (Nat.add (share w 421608 421765 71479) (Nat.add (share w 101840 102802 11654) (Nat.add (share w 817670 818263 36739) (Nat.add (share w 994662 994932 32384) (Nat.add (share w 626231 626775 29376) (Nat.add (share w 1007495 1007727 75122) (Nat.add (share w 505060 505363 36591) (Nat.add (share w 993033 993325 41106) (Nat.add (share w 1202590 1203038 9504) (Nat.add (share w 821638 822315 39726) (Nat.add (share w 81515 82992 15614) (Nat.add (share w 1216532 1217318 12317) (Nat.add (share w 636356 636733 56772) (Nat.add (share w 504279 504560 76913) (Nat.add (share w 85580 86954 20495) (Nat.add (share w 77450 79030 20591) (Nat.add (share w 632305 632752 23174) (Nat.add (share w 97775 98840 4726) (Nat.add (share w 617248 617672 35898) (0)))))))))))))))))))))))))))))))
private theorem score9_eq (w : Nat) : score9 w = partialSum w ps9 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_0 : testFn score9 (19999 * 19 * total ps9) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_1 : testFn score9 (19999 * 19 * total ps9) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_2 : testFn score9 (19999 * 19 * total ps9) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_3 : testFn score9 (19999 * 19 * total ps9) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_4 : testFn score9 (19999 * 19 * total ps9) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_5 : testFn score9 (19999 * 19 * total ps9) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_6 : testFn score9 (19999 * 19 * total ps9) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_7 : testFn score9 (19999 * 19 * total ps9) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_8 : testFn score9 (19999 * 19 * total ps9) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_9 : testFn score9 (19999 * 19 * total ps9) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_10 : testFn score9 (19999 * 19 * total ps9) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_11 : testFn score9 (19999 * 19 * total ps9) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_12 : testFn score9 (19999 * 19 * total ps9) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_13 : testFn score9 (19999 * 19 * total ps9) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_14 : testFn score9 (19999 * 19 * total ps9) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_15 : testFn score9 (19999 * 19 * total ps9) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_16 : testFn score9 (19999 * 19 * total ps9) 6145 203 = true := by
  decide +kernel

private theorem weights9 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6347) :
    100000 * partialSum w ps9 ≤ 19999 * (19 * w * total ps9) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps9 score9 (total ps9) score9_eq 1 384 w ws9_0 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 385 384 w ws9_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps9 score9 (total ps9) score9_eq 769 384 w ws9_2 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 1153 384 w ws9_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps9 score9 (total ps9) score9_eq 1537 384 w ws9_4 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 1921 384 w ws9_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps9 score9 (total ps9) score9_eq 2305 384 w ws9_6 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 2689 384 w ws9_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps9 score9 (total ps9) score9_eq 3073 384 w ws9_8 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 3457 384 w ws9_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps9 score9 (total ps9) score9_eq 3841 384 w ws9_10 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 4225 384 w ws9_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps9 score9 (total ps9) score9_eq 4609 384 w ws9_12 (by omega) (by omega)
        · exact windowFn ps9 score9 (total ps9) score9_eq 4993 384 w ws9_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps9 score9 (total ps9) score9_eq 5377 384 w ws9_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps9 score9 (total ps9) score9_eq 5761 384 w ws9_15 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 6145 203 w ws9_16 (by omega) (by omega)

private theorem group9 {M : Nat} (hlo : 621 ≤ M) (hhi : M ≤ 625) : Target M := by
  have hpieces : checkPieces 615 17 ps9 = true := by decide +kernel
  refine assemble (W := 6347) (by decide) (by decide +kernel) hpieces ?_ ?_ weights9 ?_
  · omega
  · omega
  · decide +kernel

private def ps10 : Pieces :=
  [(619293, 619755, 33734),
  (492334, 492577, 28767),
  (846987, 847584, 24707),
  (994704, 994973, 50530),
  (499421, 499787, 68232),
  (1208869, 1209465, 29586),
  (845623, 846249, 22320),
  (624221, 624787, 12685),
  (92955, 94132, 27785),
  (1214830, 1215569, 34011),
  (1003422, 1003729, 17319),
  (638253, 638593, 68850),
  (494671, 494957, 67313),
  (1206968, 1207517, 15366),
  (820397, 821044, 25213),
  (849649, 850186, 36910),
  (617346, 617766, 43738),
  (844263, 844918, 22199),
  (1212806, 1213497, 44743),
  (493110, 493368, 62857),
  (76826, 78409, 12944),
  (811231, 811685, 45383),
  (1001814, 1002151, 40530),
  (84890, 86271, 20287),
  (80858, 82340, 12679),
  (133277, 133440, 110601),
  (1220680, 1221561, 20294),
  (635260, 635653, 44725)]

private def score10 (w : Nat) : Nat :=
  Nat.add (share w 619293 619755 33734) (Nat.add (share w 492334 492577 28767) (Nat.add (share w 846987 847584 24707) (Nat.add (share w 994704 994973 50530) (Nat.add (share w 499421 499787 68232) (Nat.add (share w 1208869 1209465 29586) (Nat.add (share w 845623 846249 22320) (Nat.add (share w 624221 624787 12685) (Nat.add (share w 92955 94132 27785) (Nat.add (share w 1214830 1215569 34011) (Nat.add (share w 1003422 1003729 17319) (Nat.add (share w 638253 638593 68850) (Nat.add (share w 494671 494957 67313) (Nat.add (share w 1206968 1207517 15366) (Nat.add (share w 820397 821044 25213) (Nat.add (share w 849649 850186 36910) (Nat.add (share w 617346 617766 43738) (Nat.add (share w 844263 844918 22199) (Nat.add (share w 1212806 1213497 44743) (Nat.add (share w 493110 493368 62857) (Nat.add (share w 76826 78409 12944) (Nat.add (share w 811231 811685 45383) (Nat.add (share w 1001814 1002151 40530) (Nat.add (share w 84890 86271 20287) (Nat.add (share w 80858 82340 12679) (Nat.add (share w 133277 133440 110601) (Nat.add (share w 1220680 1221561 20294) (Nat.add (share w 635260 635653 44725) (0))))))))))))))))))))))))))))
private theorem score10_eq (w : Nat) : score10 w = partialSum w ps10 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_0 : testFn score10 (19999 * 19 * total ps10) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_1 : testFn score10 (19999 * 19 * total ps10) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_2 : testFn score10 (19999 * 19 * total ps10) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_3 : testFn score10 (19999 * 19 * total ps10) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_4 : testFn score10 (19999 * 19 * total ps10) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_5 : testFn score10 (19999 * 19 * total ps10) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_6 : testFn score10 (19999 * 19 * total ps10) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_7 : testFn score10 (19999 * 19 * total ps10) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_8 : testFn score10 (19999 * 19 * total ps10) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_9 : testFn score10 (19999 * 19 * total ps10) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_10 : testFn score10 (19999 * 19 * total ps10) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_11 : testFn score10 (19999 * 19 * total ps10) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_12 : testFn score10 (19999 * 19 * total ps10) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_13 : testFn score10 (19999 * 19 * total ps10) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_14 : testFn score10 (19999 * 19 * total ps10) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_15 : testFn score10 (19999 * 19 * total ps10) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_16 : testFn score10 (19999 * 19 * total ps10) 6145 267 = true := by
  decide +kernel

private theorem weights10 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6411) :
    100000 * partialSum w ps10 ≤ 19999 * (19 * w * total ps10) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps10 score10 (total ps10) score10_eq 1 384 w ws10_0 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 385 384 w ws10_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps10 score10 (total ps10) score10_eq 769 384 w ws10_2 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 1153 384 w ws10_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps10 score10 (total ps10) score10_eq 1537 384 w ws10_4 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 1921 384 w ws10_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps10 score10 (total ps10) score10_eq 2305 384 w ws10_6 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 2689 384 w ws10_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps10 score10 (total ps10) score10_eq 3073 384 w ws10_8 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 3457 384 w ws10_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps10 score10 (total ps10) score10_eq 3841 384 w ws10_10 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 4225 384 w ws10_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps10 score10 (total ps10) score10_eq 4609 384 w ws10_12 (by omega) (by omega)
        · exact windowFn ps10 score10 (total ps10) score10_eq 4993 384 w ws10_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps10 score10 (total ps10) score10_eq 5377 384 w ws10_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps10 score10 (total ps10) score10_eq 5761 384 w ws10_15 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 6145 267 w ws10_16 (by omega) (by omega)

private theorem group10 {M : Nat} (hlo : 626 ≤ M) (hhi : M ≤ 630) : Target M := by
  have hpieces : checkPieces 620 17 ps10 = true := by decide +kernel
  refine assemble (W := 6411) (by decide) (by decide +kernel) hpieces ?_ ?_ weights10 ?_
  · omega
  · omega
  · decide +kernel

private def ps11 : Pieces :=
  [(620331, 620809, 28004),
  (1213154, 1213847, 42411),
  (844211, 844864, 40741),
  (849493, 850028, 53880),
  (502603, 502914, 42987),
  (1008982, 1009183, 90433),
  (823139, 823789, 21802),
  (634182, 634590, 38464),
  (850850, 851356, 24332),
  (1220955, 1221834, 20762),
  (1209254, 1209853, 45546),
  (989218, 989456, 35437),
  (1215050, 1215789, 33934),
  (615410, 615789, 28556),
  (504211, 504488, 79077),
  (76211, 77797, 11507),
  (999423, 999789, 61078),
  (617394, 617812, 31600),
  (84211, 85598, 26236),
  (132211, 132400, 97361),
  (104211, 105098, 15698),
  (88211, 89498, 24426),
  (621300, 621799, 18615),
  (508954, 509198, 64595),
  (846856, 847450, 30450),
  (628211, 628700, 39571)]

private def score11 (w : Nat) : Nat :=
  Nat.add (share w 620331 620809 28004) (Nat.add (share w 1213154 1213847 42411) (Nat.add (share w 844211 844864 40741) (Nat.add (share w 849493 850028 53880) (Nat.add (share w 502603 502914 42987) (Nat.add (share w 1008982 1009183 90433) (Nat.add (share w 823139 823789 21802) (Nat.add (share w 634182 634590 38464) (Nat.add (share w 850850 851356 24332) (Nat.add (share w 1220955 1221834 20762) (Nat.add (share w 1209254 1209853 45546) (Nat.add (share w 989218 989456 35437) (Nat.add (share w 1215050 1215789 33934) (Nat.add (share w 615410 615789 28556) (Nat.add (share w 504211 504488 79077) (Nat.add (share w 76211 77797 11507) (Nat.add (share w 999423 999789 61078) (Nat.add (share w 617394 617812 31600) (Nat.add (share w 84211 85598 26236) (Nat.add (share w 132211 132400 97361) (Nat.add (share w 104211 105098 15698) (Nat.add (share w 88211 89498 24426) (Nat.add (share w 621300 621799 18615) (Nat.add (share w 508954 509198 64595) (Nat.add (share w 846856 847450 30450) (Nat.add (share w 628211 628700 39571) (0))))))))))))))))))))))))))
private theorem score11_eq (w : Nat) : score11 w = partialSum w ps11 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_0 : testFn score11 (19999 * 19 * total ps11) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_1 : testFn score11 (19999 * 19 * total ps11) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_2 : testFn score11 (19999 * 19 * total ps11) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_3 : testFn score11 (19999 * 19 * total ps11) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_4 : testFn score11 (19999 * 19 * total ps11) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_5 : testFn score11 (19999 * 19 * total ps11) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_6 : testFn score11 (19999 * 19 * total ps11) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_7 : testFn score11 (19999 * 19 * total ps11) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_8 : testFn score11 (19999 * 19 * total ps11) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_9 : testFn score11 (19999 * 19 * total ps11) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_10 : testFn score11 (19999 * 19 * total ps11) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_11 : testFn score11 (19999 * 19 * total ps11) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_12 : testFn score11 (19999 * 19 * total ps11) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_13 : testFn score11 (19999 * 19 * total ps11) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_14 : testFn score11 (19999 * 19 * total ps11) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_15 : testFn score11 (19999 * 19 * total ps11) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_16 : testFn score11 (19999 * 19 * total ps11) 6145 286 = true := by
  decide +kernel

private theorem weights11 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6430) :
    100000 * partialSum w ps11 ≤ 19999 * (19 * w * total ps11) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps11 score11 (total ps11) score11_eq 1 384 w ws11_0 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 385 384 w ws11_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps11 score11 (total ps11) score11_eq 769 384 w ws11_2 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 1153 384 w ws11_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps11 score11 (total ps11) score11_eq 1537 384 w ws11_4 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 1921 384 w ws11_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps11 score11 (total ps11) score11_eq 2305 384 w ws11_6 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 2689 384 w ws11_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps11 score11 (total ps11) score11_eq 3073 384 w ws11_8 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 3457 384 w ws11_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps11 score11 (total ps11) score11_eq 3841 384 w ws11_10 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 4225 384 w ws11_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps11 score11 (total ps11) score11_eq 4609 384 w ws11_12 (by omega) (by omega)
        · exact windowFn ps11 score11 (total ps11) score11_eq 4993 384 w ws11_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps11 score11 (total ps11) score11_eq 5377 384 w ws11_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps11 score11 (total ps11) score11_eq 5761 384 w ws11_15 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 6145 286 w ws11_16 (by omega) (by omega)

private theorem group11 {M : Nat} (hlo : 631 ≤ M) (hhi : M ≤ 635) : Target M := by
  have hpieces : checkPieces 625 17 ps11 = true := by decide +kernel
  refine assemble (W := 6430) (by decide) (by decide +kernel) hpieces ?_ ?_ weights11 ?_
  · omega
  · omega
  · decide +kernel

private def ps12 : Pieces :=
  [(633120, 633543, 29090),
  (1201755, 1202172, 48770),
  (505738, 506025, 30071),
  (71638, 73325, 13836),
  (103384, 104285, 6352),
  (1223114, 1224038, 17082),
  (504940, 505238, 20680),
  (135130, 135245, 36899),
  (75606, 77195, 23025),
  (416224, 416457, 52806),
  (1006548, 1006793, 77145),
  (628170, 628677, 38085),
  (818034, 818620, 31598),
  (828378, 829156, 12167),
  (995540, 995822, 23236),
  (1002586, 1002905, 39042),
  (811540, 811994, 49243),
  (989302, 989540, 59497),
  (1215374, 1216114, 14284),
  (613559, 613896, 27413),
  (509687, 509919, 18912),
  (636069, 636441, 21909),
  (814158, 814665, 53461),
  (67670, 69455, 19243),
  (1004956, 1005230, 34547),
  (1207635, 1208190, 43884),
  (1209507, 1210108, 48175),
  (625209, 625767, 25535),
  (807658, 808032, 32370),
  (841479, 842186, 14502),
  (999428, 999791, 53128),
  (632120, 632559, 47758)]

private def score12 (w : Nat) : Nat :=
  Nat.add (share w 633120 633543 29090) (Nat.add (share w 1201755 1202172 48770) (Nat.add (share w 505738 506025 30071) (Nat.add (share w 71638 73325 13836) (Nat.add (share w 103384 104285 6352) (Nat.add (share w 1223114 1224038 17082) (Nat.add (share w 504940 505238 20680) (Nat.add (share w 135130 135245 36899) (Nat.add (share w 75606 77195 23025) (Nat.add (share w 416224 416457 52806) (Nat.add (share w 1006548 1006793 77145) (Nat.add (share w 628170 628677 38085) (Nat.add (share w 818034 818620 31598) (Nat.add (share w 828378 829156 12167) (Nat.add (share w 995540 995822 23236) (Nat.add (share w 1002586 1002905 39042) (Nat.add (share w 811540 811994 49243) (Nat.add (share w 989302 989540 59497) (Nat.add (share w 1215374 1216114 14284) (Nat.add (share w 613559 613896 27413) (Nat.add (share w 509687 509919 18912) (Nat.add (share w 636069 636441 21909) (Nat.add (share w 814158 814665 53461) (Nat.add (share w 67670 69455 19243) (Nat.add (share w 1004956 1005230 34547) (Nat.add (share w 1207635 1208190 43884) (Nat.add (share w 1209507 1210108 48175) (Nat.add (share w 625209 625767 25535) (Nat.add (share w 807658 808032 32370) (Nat.add (share w 841479 842186 14502) (Nat.add (share w 999428 999791 53128) (Nat.add (share w 632120 632559 47758) (0))))))))))))))))))))))))))))))))
private theorem score12_eq (w : Nat) : score12 w = partialSum w ps12 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_0 : testFn score12 (19999 * 19 * total ps12) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_1 : testFn score12 (19999 * 19 * total ps12) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_2 : testFn score12 (19999 * 19 * total ps12) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_3 : testFn score12 (19999 * 19 * total ps12) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_4 : testFn score12 (19999 * 19 * total ps12) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_5 : testFn score12 (19999 * 19 * total ps12) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_6 : testFn score12 (19999 * 19 * total ps12) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_7 : testFn score12 (19999 * 19 * total ps12) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_8 : testFn score12 (19999 * 19 * total ps12) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_9 : testFn score12 (19999 * 19 * total ps12) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_10 : testFn score12 (19999 * 19 * total ps12) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_11 : testFn score12 (19999 * 19 * total ps12) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_12 : testFn score12 (19999 * 19 * total ps12) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_13 : testFn score12 (19999 * 19 * total ps12) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_14 : testFn score12 (19999 * 19 * total ps12) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_15 : testFn score12 (19999 * 19 * total ps12) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_16 : testFn score12 (19999 * 19 * total ps12) 6145 381 = true := by
  decide +kernel

private theorem weights12 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6525) :
    100000 * partialSum w ps12 ≤ 19999 * (19 * w * total ps12) := by
  by_cases hsplit : w < 3073
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps12 score12 (total ps12) score12_eq 1 384 w ws12_0 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 385 384 w ws12_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps12 score12 (total ps12) score12_eq 769 384 w ws12_2 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 1153 384 w ws12_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps12 score12 (total ps12) score12_eq 1537 384 w ws12_4 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 1921 384 w ws12_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps12 score12 (total ps12) score12_eq 2305 384 w ws12_6 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 2689 384 w ws12_7 (by omega) (by omega)
  · by_cases hsplit : w < 4609
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3457
        · exact windowFn ps12 score12 (total ps12) score12_eq 3073 384 w ws12_8 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 3457 384 w ws12_9 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · exact windowFn ps12 score12 (total ps12) score12_eq 3841 384 w ws12_10 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 4225 384 w ws12_11 (by omega) (by omega)
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4993
        · exact windowFn ps12 score12 (total ps12) score12_eq 4609 384 w ws12_12 (by omega) (by omega)
        · exact windowFn ps12 score12 (total ps12) score12_eq 4993 384 w ws12_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps12 score12 (total ps12) score12_eq 5377 384 w ws12_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps12 score12 (total ps12) score12_eq 5761 384 w ws12_15 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 6145 381 w ws12_16 (by omega) (by omega)

private theorem group12 {M : Nat} (hlo : 636 ≤ M) (hhi : M ≤ 640) : Target M := by
  have hpieces : checkPieces 630 17 ps12 = true := by decide +kernel
  refine assemble (W := 6525) (by decide) (by decide +kernel) hpieces ?_ ?_ weights12 ?_
  · omega
  · omega
  · decide +kernel

private def ps13 : Pieces :=
  [(492511, 492751, 48532),
  (616536, 616931, 17462),
  (823280, 823969, 31139),
  (494794, 495076, 40178),
  (1215588, 1216328, 38605),
  (623280, 623812, 28448),
  (989385, 989621, 33327),
  (504145, 504419, 54382),
  (94696, 95804, 19923),
  (818175, 818690, 32390),
  (638921, 639242, 59433),
  (634066, 634412, 26670),
  (1232922, 1234069, 6787),
  (846664, 847254, 36229),
  (505693, 505979, 25457),
  (636000, 636371, 41549),
  (1202200, 1202623, 22129),
  (82885, 84283, 19573),
  (995574, 995855, 67261),
  (847931, 848492, 21179),
  (102570, 103484, 19623),
  (134066, 134206, 72823),
  (86822, 88123, 25079),
  (993249, 993534, 53044),
  (1209880, 1210484, 43054),
  (832253, 833126, 23852),
  (508814, 509056, 44951),
  (809140, 809541, 19414),
  (1211741, 1212391, 43511),
  (629138, 629598, 26048),
  (620388, 620862, 30549)]

private def score13 (w : Nat) : Nat :=
  Nat.add (share w 492511 492751 48532) (Nat.add (share w 616536 616931 17462) (Nat.add (share w 823280 823969 31139) (Nat.add (share w 494794 495076 40178) (Nat.add (share w 1215588 1216328 38605) (Nat.add (share w 623280 623812 28448) (Nat.add (share w 989385 989621 33327) (Nat.add (share w 504145 504419 54382) (Nat.add (share w 94696 95804 19923) (Nat.add (share w 818175 818690 32390) (Nat.add (share w 638921 639242 59433) (Nat.add (share w 634066 634412 26670) (Nat.add (share w 1232922 1234069 6787) (Nat.add (share w 846664 847254 36229) (Nat.add (share w 505693 505979 25457) (Nat.add (share w 636000 636371 41549) (Nat.add (share w 1202200 1202623 22129) (Nat.add (share w 82885 84283 19573) (Nat.add (share w 995574 995855 67261) (Nat.add (share w 847931 848492 21179) (Nat.add (share w 102570 103484 19623) (Nat.add (share w 134066 134206 72823) (Nat.add (share w 86822 88123 25079) (Nat.add (share w 993249 993534 53044) (Nat.add (share w 1209880 1210484 43054) (Nat.add (share w 832253 833126 23852) (Nat.add (share w 508814 509056 44951) (Nat.add (share w 809140 809541 19414) (Nat.add (share w 1211741 1212391 43511) (Nat.add (share w 629138 629598 26048) (Nat.add (share w 620388 620862 30549) (0)))))))))))))))))))))))))))))))
private theorem score13_eq (w : Nat) : score13 w = partialSum w ps13 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_0 : testFn score13 (19999 * 19 * total ps13) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_1 : testFn score13 (19999 * 19 * total ps13) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_2 : testFn score13 (19999 * 19 * total ps13) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_3 : testFn score13 (19999 * 19 * total ps13) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_4 : testFn score13 (19999 * 19 * total ps13) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_5 : testFn score13 (19999 * 19 * total ps13) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_6 : testFn score13 (19999 * 19 * total ps13) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_7 : testFn score13 (19999 * 19 * total ps13) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_8 : testFn score13 (19999 * 19 * total ps13) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_9 : testFn score13 (19999 * 19 * total ps13) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_10 : testFn score13 (19999 * 19 * total ps13) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_11 : testFn score13 (19999 * 19 * total ps13) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_12 : testFn score13 (19999 * 19 * total ps13) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_13 : testFn score13 (19999 * 19 * total ps13) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_14 : testFn score13 (19999 * 19 * total ps13) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_15 : testFn score13 (19999 * 19 * total ps13) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_16 : testFn score13 (19999 * 19 * total ps13) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_17 : testFn score13 (19999 * 19 * total ps13) 6529 54 = true := by
  decide +kernel

private theorem weights13 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6582) :
    100000 * partialSum w ps13 ≤ 19999 * (19 * w * total ps13) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps13 score13 (total ps13) score13_eq 1 384 w ws13_0 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 385 384 w ws13_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps13 score13 (total ps13) score13_eq 769 384 w ws13_2 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 1153 384 w ws13_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps13 score13 (total ps13) score13_eq 1537 384 w ws13_4 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 1921 384 w ws13_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps13 score13 (total ps13) score13_eq 2305 384 w ws13_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps13 score13 (total ps13) score13_eq 2689 384 w ws13_7 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 3073 384 w ws13_8 (by omega) (by omega)
  · by_cases hsplit : w < 4993
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps13 score13 (total ps13) score13_eq 3457 384 w ws13_9 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 3841 384 w ws13_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps13 score13 (total ps13) score13_eq 4225 384 w ws13_11 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 4609 384 w ws13_12 (by omega) (by omega)
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 5377
        · exact windowFn ps13 score13 (total ps13) score13_eq 4993 384 w ws13_13 (by omega) (by omega)
        · exact windowFn ps13 score13 (total ps13) score13_eq 5377 384 w ws13_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps13 score13 (total ps13) score13_eq 5761 384 w ws13_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps13 score13 (total ps13) score13_eq 6145 384 w ws13_16 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 6529 54 w ws13_17 (by omega) (by omega)

private theorem group13 {M : Nat} (hlo : 641 ≤ M) (hhi : M ≤ 645) : Target M := by
  have hpieces : checkPieces 635 17 ps13 = true := by decide +kernel
  refine assemble (W := 6582) (by decide) (by decide +kernel) hpieces ?_ ?_ weights13 ?_
  · omega
  · omega
  · decide +kernel

private def ps14 : Pieces :=
  [(843956, 844600, 29740),
  (495628, 495888, 25053),
  (822067, 822727, 36472),
  (101769, 102695, 22349),
  (86144, 87451, 16773),
  (82237, 83640, 20399),
  (634941, 635326, 41546),
  (1206308, 1206825, 22850),
  (850440, 850944, 41843),
  (624245, 624794, 34308),
  (1223524, 1224443, 18444),
  (847862, 848422, 37420),
  (496385, 496690, 38986),
  (74425, 76018, 18056),
  (509536, 509767, 60125),
  (1212091, 1212743, 21089),
  (1002546, 1002861, 54547),
  (613768, 614103, 45100),
  (619468, 619919, 27112),
  (1208280, 1208843, 28895),
  (1007204, 1007432, 72099),
  (1210125, 1210731, 25627),
  (508745, 508986, 50918),
  (1213942, 1214638, 36910),
  (997135, 997466, 37662),
  (491000, 491214, 43684),
  (820812, 821446, 23236),
  (133019, 133183, 104378),
  (622339, 622848, 41030)]

private def score14 (w : Nat) : Nat :=
  Nat.add (share w 843956 844600 29740) (Nat.add (share w 495628 495888 25053) (Nat.add (share w 822067 822727 36472) (Nat.add (share w 101769 102695 22349) (Nat.add (share w 86144 87451 16773) (Nat.add (share w 82237 83640 20399) (Nat.add (share w 634941 635326 41546) (Nat.add (share w 1206308 1206825 22850) (Nat.add (share w 850440 850944 41843) (Nat.add (share w 624245 624794 34308) (Nat.add (share w 1223524 1224443 18444) (Nat.add (share w 847862 848422 37420) (Nat.add (share w 496385 496690 38986) (Nat.add (share w 74425 76018 18056) (Nat.add (share w 509536 509767 60125) (Nat.add (share w 1212091 1212743 21089) (Nat.add (share w 1002546 1002861 54547) (Nat.add (share w 613768 614103 45100) (Nat.add (share w 619468 619919 27112) (Nat.add (share w 1208280 1208843 28895) (Nat.add (share w 1007204 1007432 72099) (Nat.add (share w 1210125 1210731 25627) (Nat.add (share w 508745 508986 50918) (Nat.add (share w 1213942 1214638 36910) (Nat.add (share w 997135 997466 37662) (Nat.add (share w 491000 491214 43684) (Nat.add (share w 820812 821446 23236) (Nat.add (share w 133019 133183 104378) (Nat.add (share w 622339 622848 41030) (0)))))))))))))))))))))))))))))
private theorem score14_eq (w : Nat) : score14 w = partialSum w ps14 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_0 : testFn score14 (19999 * 19 * total ps14) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_1 : testFn score14 (19999 * 19 * total ps14) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_2 : testFn score14 (19999 * 19 * total ps14) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_3 : testFn score14 (19999 * 19 * total ps14) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_4 : testFn score14 (19999 * 19 * total ps14) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_5 : testFn score14 (19999 * 19 * total ps14) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_6 : testFn score14 (19999 * 19 * total ps14) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_7 : testFn score14 (19999 * 19 * total ps14) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_8 : testFn score14 (19999 * 19 * total ps14) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_9 : testFn score14 (19999 * 19 * total ps14) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_10 : testFn score14 (19999 * 19 * total ps14) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_11 : testFn score14 (19999 * 19 * total ps14) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_12 : testFn score14 (19999 * 19 * total ps14) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_13 : testFn score14 (19999 * 19 * total ps14) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_14 : testFn score14 (19999 * 19 * total ps14) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_15 : testFn score14 (19999 * 19 * total ps14) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_16 : testFn score14 (19999 * 19 * total ps14) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_17 : testFn score14 (19999 * 19 * total ps14) 6529 81 = true := by
  decide +kernel

private theorem weights14 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6609) :
    100000 * partialSum w ps14 ≤ 19999 * (19 * w * total ps14) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps14 score14 (total ps14) score14_eq 1 384 w ws14_0 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 385 384 w ws14_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps14 score14 (total ps14) score14_eq 769 384 w ws14_2 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 1153 384 w ws14_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps14 score14 (total ps14) score14_eq 1537 384 w ws14_4 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 1921 384 w ws14_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps14 score14 (total ps14) score14_eq 2305 384 w ws14_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps14 score14 (total ps14) score14_eq 2689 384 w ws14_7 (by omega) (by omega)
          · exact windowFn ps14 score14 (total ps14) score14_eq 3073 384 w ws14_8 (by omega) (by omega)
  · by_cases hsplit : w < 4993
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps14 score14 (total ps14) score14_eq 3457 384 w ws14_9 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 3841 384 w ws14_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps14 score14 (total ps14) score14_eq 4225 384 w ws14_11 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 4609 384 w ws14_12 (by omega) (by omega)
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 5377
        · exact windowFn ps14 score14 (total ps14) score14_eq 4993 384 w ws14_13 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 5377 384 w ws14_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps14 score14 (total ps14) score14_eq 5761 384 w ws14_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps14 score14 (total ps14) score14_eq 6145 384 w ws14_16 (by omega) (by omega)
          · exact windowFn ps14 score14 (total ps14) score14_eq 6529 81 w ws14_17 (by omega) (by omega)

private theorem group14 {M : Nat} (hlo : 646 ≤ M) (hhi : M ≤ 650) : Target M := by
  have hpieces : checkPieces 640 17 ps14 = true := by decide +kernel
  refine assemble (W := 6609) (by decide) (by decide +kernel) hpieces ?_ ?_ weights14 ?_
  · omega
  · omega
  · decide +kernel

private def ps15 : Pieces :=
  [(818382, 818962, 8271),
  (416236, 416463, 58394),
  (1005596, 1005852, 75030),
  (633898, 634298, 35841),
  (93228, 94354, 14449),
  (1223685, 1224602, 19958),
  (89352, 90572, 23280),
  (814594, 815098, 11906),
  (1221833, 1222706, 23352),
  (494874, 495152, 12289),
  (842553, 843220, 27461),
  (827211, 827969, 16363),
  (807018, 807370, 47940),
  (636778, 637129, 53257),
  (85476, 86790, 21325),
  (616690, 617080, 32095),
  (625204, 625748, 28981),
  (847727, 848285, 44295),
  (1214269, 1214966, 46491),
  (1208533, 1209098, 34954),
  (843857, 844497, 26392),
  (1216109, 1216850, 12360),
  (504826, 505119, 36933),
  (989546, 989781, 72526),
  (995641, 995920, 60047),
  (131987, 132176, 135436),
  (499443, 499796, 57895),
  (66096, 67879, 15316),
  (1000977, 1001317, 36238)]

private def score15 (w : Nat) : Nat :=
  Nat.add (share w 818382 818962 8271) (Nat.add (share w 416236 416463 58394) (Nat.add (share w 1005596 1005852 75030) (Nat.add (share w 633898 634298 35841) (Nat.add (share w 93228 94354 14449) (Nat.add (share w 1223685 1224602 19958) (Nat.add (share w 89352 90572 23280) (Nat.add (share w 814594 815098 11906) (Nat.add (share w 1221833 1222706 23352) (Nat.add (share w 494874 495152 12289) (Nat.add (share w 842553 843220 27461) (Nat.add (share w 827211 827969 16363) (Nat.add (share w 807018 807370 47940) (Nat.add (share w 636778 637129 53257) (Nat.add (share w 85476 86790 21325) (Nat.add (share w 616690 617080 32095) (Nat.add (share w 625204 625748 28981) (Nat.add (share w 847727 848285 44295) (Nat.add (share w 1214269 1214966 46491) (Nat.add (share w 1208533 1209098 34954) (Nat.add (share w 843857 844497 26392) (Nat.add (share w 1216109 1216850 12360) (Nat.add (share w 504826 505119 36933) (Nat.add (share w 989546 989781 72526) (Nat.add (share w 995641 995920 60047) (Nat.add (share w 131987 132176 135436) (Nat.add (share w 499443 499796 57895) (Nat.add (share w 66096 67879 15316) (Nat.add (share w 1000977 1001317 36238) (0)))))))))))))))))))))))))))))
private theorem score15_eq (w : Nat) : score15 w = partialSum w ps15 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_0 : testFn score15 (19999 * 19 * total ps15) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_1 : testFn score15 (19999 * 19 * total ps15) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_2 : testFn score15 (19999 * 19 * total ps15) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_3 : testFn score15 (19999 * 19 * total ps15) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_4 : testFn score15 (19999 * 19 * total ps15) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_5 : testFn score15 (19999 * 19 * total ps15) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_6 : testFn score15 (19999 * 19 * total ps15) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_7 : testFn score15 (19999 * 19 * total ps15) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_8 : testFn score15 (19999 * 19 * total ps15) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_9 : testFn score15 (19999 * 19 * total ps15) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_10 : testFn score15 (19999 * 19 * total ps15) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_11 : testFn score15 (19999 * 19 * total ps15) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_12 : testFn score15 (19999 * 19 * total ps15) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_13 : testFn score15 (19999 * 19 * total ps15) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_14 : testFn score15 (19999 * 19 * total ps15) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_15 : testFn score15 (19999 * 19 * total ps15) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_16 : testFn score15 (19999 * 19 * total ps15) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_17 : testFn score15 (19999 * 19 * total ps15) 6529 157 = true := by
  decide +kernel

private theorem weights15 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6685) :
    100000 * partialSum w ps15 ≤ 19999 * (19 * w * total ps15) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps15 score15 (total ps15) score15_eq 1 384 w ws15_0 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 385 384 w ws15_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps15 score15 (total ps15) score15_eq 769 384 w ws15_2 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 1153 384 w ws15_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps15 score15 (total ps15) score15_eq 1537 384 w ws15_4 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 1921 384 w ws15_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps15 score15 (total ps15) score15_eq 2305 384 w ws15_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps15 score15 (total ps15) score15_eq 2689 384 w ws15_7 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 3073 384 w ws15_8 (by omega) (by omega)
  · by_cases hsplit : w < 4993
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps15 score15 (total ps15) score15_eq 3457 384 w ws15_9 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 3841 384 w ws15_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps15 score15 (total ps15) score15_eq 4225 384 w ws15_11 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 4609 384 w ws15_12 (by omega) (by omega)
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 5377
        · exact windowFn ps15 score15 (total ps15) score15_eq 4993 384 w ws15_13 (by omega) (by omega)
        · exact windowFn ps15 score15 (total ps15) score15_eq 5377 384 w ws15_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps15 score15 (total ps15) score15_eq 5761 384 w ws15_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps15 score15 (total ps15) score15_eq 6145 384 w ws15_16 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 6529 157 w ws15_17 (by omega) (by omega)

private theorem group15 {M : Nat} (hlo : 651 ≤ M) (hhi : M ≤ 655) : Target M := by
  have hpieces : checkPieces 645 17 ps15 = true := by decide +kernel
  refine assemble (W := 6685) (by decide) (by decide +kernel) hpieces ?_ ?_ weights15 ?_
  · omega
  · omega
  · decide +kernel

private def ps16 : Pieces :=
  [(624259, 624798, 19944),
  (809687, 810089, 36737),
  (1212661, 1213315, 32001),
  (820982, 821610, 33159),
  (994175, 994421, 88396),
  (494912, 495189, 49507),
  (1216414, 1217155, 42317),
  (634818, 635140, 34079),
  (628073, 628566, 43337),
  (845057, 845666, 16222),
  (819747, 820350, 33928),
  (100203, 101153, 31186),
  (612060, 612355, 26969),
  (815988, 816515, 21397),
  (1007895, 1008109, 79724),
  (1218243, 1219028, 12529),
  (1214484, 1215182, 15505),
  (833536, 834388, 13120),
  (989625, 989859, 61198),
  (1210725, 1211336, 44282),
  (1006347, 1006588, 50700),
  (492680, 492918, 46665),
  (107895, 108661, 9832),
  (631902, 632331, 24030),
  (414980, 415182, 43155),
  (632871, 633285, 38347),
  (80972, 82385, 22671),
  (850203, 850705, 23139),
  (622371, 622874, 21534),
  (84818, 86138, 23340),
  (134818, 134937, 29804),
  (498689, 499029, 28926)]

private def score16 (w : Nat) : Nat :=
  Nat.add (share w 624259 624798 19944) (Nat.add (share w 809687 810089 36737) (Nat.add (share w 1212661 1213315 32001) (Nat.add (share w 820982 821610 33159) (Nat.add (share w 994175 994421 88396) (Nat.add (share w 494912 495189 49507) (Nat.add (share w 1216414 1217155 42317) (Nat.add (share w 634818 635140 34079) (Nat.add (share w 628073 628566 43337) (Nat.add (share w 845057 845666 16222) (Nat.add (share w 819747 820350 33928) (Nat.add (share w 100203 101153 31186) (Nat.add (share w 612060 612355 26969) (Nat.add (share w 815988 816515 21397) (Nat.add (share w 1007895 1008109 79724) (Nat.add (share w 1218243 1219028 12529) (Nat.add (share w 1214484 1215182 15505) (Nat.add (share w 833536 834388 13120) (Nat.add (share w 989625 989859 61198) (Nat.add (share w 1210725 1211336 44282) (Nat.add (share w 1006347 1006588 50700) (Nat.add (share w 492680 492918 46665) (Nat.add (share w 107895 108661 9832) (Nat.add (share w 631902 632331 24030) (Nat.add (share w 414980 415182 43155) (Nat.add (share w 632871 633285 38347) (Nat.add (share w 80972 82385 22671) (Nat.add (share w 850203 850705 23139) (Nat.add (share w 622371 622874 21534) (Nat.add (share w 84818 86138 23340) (Nat.add (share w 134818 134937 29804) (Nat.add (share w 498689 499029 28926) (0))))))))))))))))))))))))))))))))
private theorem score16_eq (w : Nat) : score16 w = partialSum w ps16 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_0 : testFn score16 (19999 * 19 * total ps16) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_1 : testFn score16 (19999 * 19 * total ps16) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_2 : testFn score16 (19999 * 19 * total ps16) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_3 : testFn score16 (19999 * 19 * total ps16) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_4 : testFn score16 (19999 * 19 * total ps16) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_5 : testFn score16 (19999 * 19 * total ps16) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_6 : testFn score16 (19999 * 19 * total ps16) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_7 : testFn score16 (19999 * 19 * total ps16) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_8 : testFn score16 (19999 * 19 * total ps16) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_9 : testFn score16 (19999 * 19 * total ps16) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_10 : testFn score16 (19999 * 19 * total ps16) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_11 : testFn score16 (19999 * 19 * total ps16) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_12 : testFn score16 (19999 * 19 * total ps16) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_13 : testFn score16 (19999 * 19 * total ps16) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_14 : testFn score16 (19999 * 19 * total ps16) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_15 : testFn score16 (19999 * 19 * total ps16) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_16 : testFn score16 (19999 * 19 * total ps16) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_17 : testFn score16 (19999 * 19 * total ps16) 6529 208 = true := by
  decide +kernel

private theorem weights16 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6736) :
    100000 * partialSum w ps16 ≤ 19999 * (19 * w * total ps16) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps16 score16 (total ps16) score16_eq 1 384 w ws16_0 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 385 384 w ws16_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps16 score16 (total ps16) score16_eq 769 384 w ws16_2 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 1153 384 w ws16_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps16 score16 (total ps16) score16_eq 1537 384 w ws16_4 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 1921 384 w ws16_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps16 score16 (total ps16) score16_eq 2305 384 w ws16_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps16 score16 (total ps16) score16_eq 2689 384 w ws16_7 (by omega) (by omega)
          · exact windowFn ps16 score16 (total ps16) score16_eq 3073 384 w ws16_8 (by omega) (by omega)
  · by_cases hsplit : w < 4993
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps16 score16 (total ps16) score16_eq 3457 384 w ws16_9 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 3841 384 w ws16_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps16 score16 (total ps16) score16_eq 4225 384 w ws16_11 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 4609 384 w ws16_12 (by omega) (by omega)
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 5377
        · exact windowFn ps16 score16 (total ps16) score16_eq 4993 384 w ws16_13 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 5377 384 w ws16_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps16 score16 (total ps16) score16_eq 5761 384 w ws16_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps16 score16 (total ps16) score16_eq 6145 384 w ws16_16 (by omega) (by omega)
          · exact windowFn ps16 score16 (total ps16) score16_eq 6529 208 w ws16_17 (by omega) (by omega)

private theorem group16 {M : Nat} (hlo : 656 ≤ M) (hhi : M ≤ 660) : Target M := by
  have hpieces : checkPieces 650 17 ps16 = true := by decide +kernel
  refine assemble (W := 6736) (by decide) (by decide +kernel) hpieces ?_ ?_ weights16 ?_
  · omega
  · omega
  · decide +kernel

private def ps17 : Pieces :=
  [(1212883, 1213539, 40836),
  (993451, 993730, 32426),
  (613052, 613366, 14557),
  (989703, 989936, 69499),
  (632823, 633186, 18193),
  (91804, 92948, 22845),
  (999449, 999799, 68852),
  (851346, 851821, 35390),
  (1211076, 1211689, 11873),
  (1009305, 1009490, 38360),
  (850049, 850549, 39041),
  (634699, 635079, 36689),
  (1207350, 1207878, 43564),
  (492734, 492971, 38801),
  (504018, 504287, 63742),
  (76537, 78045, 13168),
  (635665, 636030, 45672),
  (1201689, 1202089, 35024),
  (1209152, 1209722, 22265),
  (133789, 133932, 116180),
  (68904, 70593, 17938),
  (87988, 89222, 10801),
  (844950, 845556, 43102),
  (624263, 624799, 21970),
  (616789, 617177, 27508),
  (831046, 831860, 17056),
  (828555, 829327, 12490),
  (80354, 81771, 7327),
  (1222253, 1223122, 18392),
  (621455, 621936, 41125),
  (495726, 495982, 21284),
  (500959, 501300, 33836),
  (848755, 849282, 26610)]

private def score17 (w : Nat) : Nat :=
  Nat.add (share w 1212883 1213539 40836) (Nat.add (share w 993451 993730 32426) (Nat.add (share w 613052 613366 14557) (Nat.add (share w 989703 989936 69499) (Nat.add (share w 632823 633186 18193) (Nat.add (share w 91804 92948 22845) (Nat.add (share w 999449 999799 68852) (Nat.add (share w 851346 851821 35390) (Nat.add (share w 1211076 1211689 11873) (Nat.add (share w 1009305 1009490 38360) (Nat.add (share w 850049 850549 39041) (Nat.add (share w 634699 635079 36689) (Nat.add (share w 1207350 1207878 43564) (Nat.add (share w 492734 492971 38801) (Nat.add (share w 504018 504287 63742) (Nat.add (share w 76537 78045 13168) (Nat.add (share w 635665 636030 45672) (Nat.add (share w 1201689 1202089 35024) (Nat.add (share w 1209152 1209722 22265) (Nat.add (share w 133789 133932 116180) (Nat.add (share w 68904 70593 17938) (Nat.add (share w 87988 89222 10801) (Nat.add (share w 844950 845556 43102) (Nat.add (share w 624263 624799 21970) (Nat.add (share w 616789 617177 27508) (Nat.add (share w 831046 831860 17056) (Nat.add (share w 828555 829327 12490) (Nat.add (share w 80354 81771 7327) (Nat.add (share w 1222253 1223122 18392) (Nat.add (share w 621455 621936 41125) (Nat.add (share w 495726 495982 21284) (Nat.add (share w 500959 501300 33836) (Nat.add (share w 848755 849282 26610) (0)))))))))))))))))))))))))))))))))
private theorem score17_eq (w : Nat) : score17 w = partialSum w ps17 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_0 : testFn score17 (19999 * 19 * total ps17) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_1 : testFn score17 (19999 * 19 * total ps17) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_2 : testFn score17 (19999 * 19 * total ps17) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_3 : testFn score17 (19999 * 19 * total ps17) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_4 : testFn score17 (19999 * 19 * total ps17) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_5 : testFn score17 (19999 * 19 * total ps17) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_6 : testFn score17 (19999 * 19 * total ps17) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_7 : testFn score17 (19999 * 19 * total ps17) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_8 : testFn score17 (19999 * 19 * total ps17) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_9 : testFn score17 (19999 * 19 * total ps17) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_10 : testFn score17 (19999 * 19 * total ps17) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_11 : testFn score17 (19999 * 19 * total ps17) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_12 : testFn score17 (19999 * 19 * total ps17) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_13 : testFn score17 (19999 * 19 * total ps17) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_14 : testFn score17 (19999 * 19 * total ps17) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_15 : testFn score17 (19999 * 19 * total ps17) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_16 : testFn score17 (19999 * 19 * total ps17) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_17 : testFn score17 (19999 * 19 * total ps17) 6529 264 = true := by
  decide +kernel

private theorem weights17 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6792) :
    100000 * partialSum w ps17 ≤ 19999 * (19 * w * total ps17) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps17 score17 (total ps17) score17_eq 1 384 w ws17_0 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 385 384 w ws17_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps17 score17 (total ps17) score17_eq 769 384 w ws17_2 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 1153 384 w ws17_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps17 score17 (total ps17) score17_eq 1537 384 w ws17_4 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 1921 384 w ws17_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps17 score17 (total ps17) score17_eq 2305 384 w ws17_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps17 score17 (total ps17) score17_eq 2689 384 w ws17_7 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 3073 384 w ws17_8 (by omega) (by omega)
  · by_cases hsplit : w < 4993
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps17 score17 (total ps17) score17_eq 3457 384 w ws17_9 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 3841 384 w ws17_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps17 score17 (total ps17) score17_eq 4225 384 w ws17_11 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 4609 384 w ws17_12 (by omega) (by omega)
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 5377
        · exact windowFn ps17 score17 (total ps17) score17_eq 4993 384 w ws17_13 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 5377 384 w ws17_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps17 score17 (total ps17) score17_eq 5761 384 w ws17_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps17 score17 (total ps17) score17_eq 6145 384 w ws17_16 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 6529 264 w ws17_17 (by omega) (by omega)

private theorem group17 {M : Nat} (hlo : 661 ≤ M) (hhi : M ≤ 665) : Target M := by
  have hpieces : checkPieces 655 17 ps17 = true := by decide +kernel
  refine assemble (W := 6792) (by decide) (by decide +kernel) hpieces ?_ ?_ weights17 ?_
  · omega
  · omega
  · decide +kernel

private def ps18 : Pieces :=
  [(79745, 81166, 23974),
  (1205816, 1206306, 14465),
  (500200, 500546, 62815),
  (851183, 851656, 16957),
  (87321, 88562, 18974),
  (132776, 132941, 93444),
  (844897, 845502, 27772),
  (1218714, 1219497, 16602),
  (821201, 821770, 33938),
  (75957, 77468, 12382),
  (993500, 993777, 43386),
  (614100, 614432, 18846),
  (634640, 635019, 37101),
  (989780, 990012, 74463),
  (501707, 502036, 32702),
  (98685, 99657, 16178),
  (502465, 502763, 27114),
  (631818, 632201, 40291),
  (1001705, 1002024, 55809),
  (623341, 623855, 30470),
  (1203899, 1204346, 54335),
  (492788, 493024, 43904),
  (1215010, 1215709, 30542),
  (1209515, 1210088, 24434),
  (629912, 630368, 30581),
  (616838, 617224, 21554),
  (633683, 634077, 33819),
  (1213213, 1213870, 30860),
  (839836, 840545, 17670),
  (91109, 92260, 6910),
  (812510, 812962, 44432),
  (818714, 819287, 40585)]

private def score18 (w : Nat) : Nat :=
  Nat.add (share w 79745 81166 23974) (Nat.add (share w 1205816 1206306 14465) (Nat.add (share w 500200 500546 62815) (Nat.add (share w 851183 851656 16957) (Nat.add (share w 87321 88562 18974) (Nat.add (share w 132776 132941 93444) (Nat.add (share w 844897 845502 27772) (Nat.add (share w 1218714 1219497 16602) (Nat.add (share w 821201 821770 33938) (Nat.add (share w 75957 77468 12382) (Nat.add (share w 993500 993777 43386) (Nat.add (share w 614100 614432 18846) (Nat.add (share w 634640 635019 37101) (Nat.add (share w 989780 990012 74463) (Nat.add (share w 501707 502036 32702) (Nat.add (share w 98685 99657 16178) (Nat.add (share w 502465 502763 27114) (Nat.add (share w 631818 632201 40291) (Nat.add (share w 1001705 1002024 55809) (Nat.add (share w 623341 623855 30470) (Nat.add (share w 1203899 1204346 54335) (Nat.add (share w 492788 493024 43904) (Nat.add (share w 1215010 1215709 30542) (Nat.add (share w 1209515 1210088 24434) (Nat.add (share w 629912 630368 30581) (Nat.add (share w 616838 617224 21554) (Nat.add (share w 633683 634077 33819) (Nat.add (share w 1213213 1213870 30860) (Nat.add (share w 839836 840545 17670) (Nat.add (share w 91109 92260 6910) (Nat.add (share w 812510 812962 44432) (Nat.add (share w 818714 819287 40585) (0))))))))))))))))))))))))))))))))
private theorem score18_eq (w : Nat) : score18 w = partialSum w ps18 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_0 : testFn score18 (19999 * 19 * total ps18) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_1 : testFn score18 (19999 * 19 * total ps18) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_2 : testFn score18 (19999 * 19 * total ps18) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_3 : testFn score18 (19999 * 19 * total ps18) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_4 : testFn score18 (19999 * 19 * total ps18) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_5 : testFn score18 (19999 * 19 * total ps18) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_6 : testFn score18 (19999 * 19 * total ps18) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_7 : testFn score18 (19999 * 19 * total ps18) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_8 : testFn score18 (19999 * 19 * total ps18) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_9 : testFn score18 (19999 * 19 * total ps18) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_10 : testFn score18 (19999 * 19 * total ps18) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_11 : testFn score18 (19999 * 19 * total ps18) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_12 : testFn score18 (19999 * 19 * total ps18) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_13 : testFn score18 (19999 * 19 * total ps18) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_14 : testFn score18 (19999 * 19 * total ps18) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_15 : testFn score18 (19999 * 19 * total ps18) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_16 : testFn score18 (19999 * 19 * total ps18) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_17 : testFn score18 (19999 * 19 * total ps18) 6529 81 = true := by
  decide +kernel

private theorem weights18 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6609) :
    100000 * partialSum w ps18 ≤ 19999 * (19 * w * total ps18) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps18 score18 (total ps18) score18_eq 1 384 w ws18_0 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 385 384 w ws18_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps18 score18 (total ps18) score18_eq 769 384 w ws18_2 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 1153 384 w ws18_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps18 score18 (total ps18) score18_eq 1537 384 w ws18_4 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 1921 384 w ws18_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps18 score18 (total ps18) score18_eq 2305 384 w ws18_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps18 score18 (total ps18) score18_eq 2689 384 w ws18_7 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 3073 384 w ws18_8 (by omega) (by omega)
  · by_cases hsplit : w < 4993
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps18 score18 (total ps18) score18_eq 3457 384 w ws18_9 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 3841 384 w ws18_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps18 score18 (total ps18) score18_eq 4225 384 w ws18_11 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 4609 384 w ws18_12 (by omega) (by omega)
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 5377
        · exact windowFn ps18 score18 (total ps18) score18_eq 4993 384 w ws18_13 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 5377 384 w ws18_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps18 score18 (total ps18) score18_eq 5761 384 w ws18_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps18 score18 (total ps18) score18_eq 6145 384 w ws18_16 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 6529 81 w ws18_17 (by omega) (by omega)

private theorem group18 {M : Nat} (hlo : 666 ≤ M) (hhi : M ≤ 670) : Target M := by
  have hpieces : checkPieces 660 17 ps18 = true := by decide +kernel
  refine assemble (W := 6609) (by decide) (by decide +kernel) hpieces ?_ ?_ weights18 ?_
  · omega
  · omega
  · decide +kernel

private def ps19 : Pieces :=
  [(832300, 833135, 14205),
  (810209, 810613, 39264),
  (509180, 509406, 44305),
  (1213429, 1214087, 16256),
  (1000947, 1001278, 38744),
  (816370, 816894, 27679),
  (628940, 629408, 55205),
  (632683, 633090, 22059),
  (67868, 69557, 3822),
  (995054, 995312, 25997),
  (131777, 131965, 64527),
  (1204305, 1204757, 12432),
  (1000198, 1000544, 22221),
  (986162, 986350, 32314),
  (844793, 845394, 33976),
  (1006204, 1006443, 43460),
  (504681, 504968, 44986),
  (416865, 417087, 71454),
  (631777, 632159, 65745),
  (1215319, 1216018, 28734),
  (1200634, 1201003, 38407),
  (90424, 91583, 22954),
  (495025, 495297, 86936),
  (1209753, 1210328, 37461),
  (813891, 814366, 44935),
  (820047, 820642, 26905),
  (616934, 617317, 31814),
  (71627, 73228, 20404),
  (97943, 98925, 7530),
  (508418, 508655, 41129),
  (1224459, 1225366, 30746),
  (86665, 87912, 21555)]

private def score19 (w : Nat) : Nat :=
  Nat.add (share w 832300 833135 14205) (Nat.add (share w 810209 810613 39264) (Nat.add (share w 509180 509406 44305) (Nat.add (share w 1213429 1214087 16256) (Nat.add (share w 1000947 1001278 38744) (Nat.add (share w 816370 816894 27679) (Nat.add (share w 628940 629408 55205) (Nat.add (share w 632683 633090 22059) (Nat.add (share w 67868 69557 3822) (Nat.add (share w 995054 995312 25997) (Nat.add (share w 131777 131965 64527) (Nat.add (share w 1204305 1204757 12432) (Nat.add (share w 1000198 1000544 22221) (Nat.add (share w 986162 986350 32314) (Nat.add (share w 844793 845394 33976) (Nat.add (share w 1006204 1006443 43460) (Nat.add (share w 504681 504968 44986) (Nat.add (share w 416865 417087 71454) (Nat.add (share w 631777 632159 65745) (Nat.add (share w 1215319 1216018 28734) (Nat.add (share w 1200634 1201003 38407) (Nat.add (share w 90424 91583 22954) (Nat.add (share w 495025 495297 86936) (Nat.add (share w 1209753 1210328 37461) (Nat.add (share w 813891 814366 44935) (Nat.add (share w 820047 820642 26905) (Nat.add (share w 616934 617317 31814) (Nat.add (share w 71627 73228 20404) (Nat.add (share w 97943 98925 7530) (Nat.add (share w 508418 508655 41129) (Nat.add (share w 1224459 1225366 30746) (Nat.add (share w 86665 87912 21555) (0))))))))))))))))))))))))))))))))
private theorem score19_eq (w : Nat) : score19 w = partialSum w ps19 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_0 : testFn score19 (19999 * 19 * total ps19) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_1 : testFn score19 (19999 * 19 * total ps19) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_2 : testFn score19 (19999 * 19 * total ps19) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_3 : testFn score19 (19999 * 19 * total ps19) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_4 : testFn score19 (19999 * 19 * total ps19) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_5 : testFn score19 (19999 * 19 * total ps19) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_6 : testFn score19 (19999 * 19 * total ps19) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_7 : testFn score19 (19999 * 19 * total ps19) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_8 : testFn score19 (19999 * 19 * total ps19) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_9 : testFn score19 (19999 * 19 * total ps19) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_10 : testFn score19 (19999 * 19 * total ps19) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_11 : testFn score19 (19999 * 19 * total ps19) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_12 : testFn score19 (19999 * 19 * total ps19) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_13 : testFn score19 (19999 * 19 * total ps19) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_14 : testFn score19 (19999 * 19 * total ps19) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_15 : testFn score19 (19999 * 19 * total ps19) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_16 : testFn score19 (19999 * 19 * total ps19) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_17 : testFn score19 (19999 * 19 * total ps19) 6529 337 = true := by
  decide +kernel

private theorem weights19 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6865) :
    100000 * partialSum w ps19 ≤ 19999 * (19 * w * total ps19) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps19 score19 (total ps19) score19_eq 1 384 w ws19_0 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 385 384 w ws19_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps19 score19 (total ps19) score19_eq 769 384 w ws19_2 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 1153 384 w ws19_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps19 score19 (total ps19) score19_eq 1537 384 w ws19_4 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 1921 384 w ws19_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps19 score19 (total ps19) score19_eq 2305 384 w ws19_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps19 score19 (total ps19) score19_eq 2689 384 w ws19_7 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 3073 384 w ws19_8 (by omega) (by omega)
  · by_cases hsplit : w < 4993
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps19 score19 (total ps19) score19_eq 3457 384 w ws19_9 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 3841 384 w ws19_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps19 score19 (total ps19) score19_eq 4225 384 w ws19_11 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 4609 384 w ws19_12 (by omega) (by omega)
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 5377
        · exact windowFn ps19 score19 (total ps19) score19_eq 4993 384 w ws19_13 (by omega) (by omega)
        · exact windowFn ps19 score19 (total ps19) score19_eq 5377 384 w ws19_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps19 score19 (total ps19) score19_eq 5761 384 w ws19_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps19 score19 (total ps19) score19_eq 6145 384 w ws19_16 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 6529 337 w ws19_17 (by omega) (by omega)

private theorem group19 {M : Nat} (hlo : 671 ≤ M) (hhi : M ≤ 675) : Target M := by
  have hpieces : checkPieces 665 17 ps19 = true := by decide +kernel
  refine assemble (W := 6865) (by decide) (by decide +kernel) hpieces ?_ ?_ weights19 ?_
  · omega
  · omega
  · decide +kernel

private def ps20 : Pieces :=
  [(1215521, 1216221, 41037),
  (502428, 502723, 33186),
  (622448, 622937, 28062),
  (828660, 829417, 18310),
  (1204572, 1205027, 13733),
  (491396, 491607, 72520),
  (1004661, 1004924, 32381),
  (636357, 636703, 40435),
  (989930, 990160, 71296),
  (508356, 508592, 61491),
  (74824, 76338, 17999),
  (417484, 417695, 64459),
  (818906, 819476, 36922),
  (844690, 845289, 38863),
  (1210105, 1210683, 39745),
  (1002432, 1002735, 31972),
  (820163, 820699, 27975),
  (71092, 72694, 15194),
  (100943, 101849, 10344),
  (1206461, 1206957, 19742),
  (807941, 808298, 38098),
  (625196, 625722, 41132),
  (504647, 504931, 90827),
  (97212, 98204, 18206),
  (817711, 818256, 24257),
  (634525, 634844, 60392),
  (1213749, 1214408, 9498),
  (89749, 90916, 17975),
  (631697, 632117, 42658),
  (1202816, 1203231, 30195),
  (1221038, 1221860, 16388)]

private def score20 (w : Nat) : Nat :=
  Nat.add (share w 1215521 1216221 41037) (Nat.add (share w 502428 502723 33186) (Nat.add (share w 622448 622937 28062) (Nat.add (share w 828660 829417 18310) (Nat.add (share w 1204572 1205027 13733) (Nat.add (share w 491396 491607 72520) (Nat.add (share w 1004661 1004924 32381) (Nat.add (share w 636357 636703 40435) (Nat.add (share w 989930 990160 71296) (Nat.add (share w 508356 508592 61491) (Nat.add (share w 74824 76338 17999) (Nat.add (share w 417484 417695 64459) (Nat.add (share w 818906 819476 36922) (Nat.add (share w 844690 845289 38863) (Nat.add (share w 1210105 1210683 39745) (Nat.add (share w 1002432 1002735 31972) (Nat.add (share w 820163 820699 27975) (Nat.add (share w 71092 72694 15194) (Nat.add (share w 100943 101849 10344) (Nat.add (share w 1206461 1206957 19742) (Nat.add (share w 807941 808298 38098) (Nat.add (share w 625196 625722 41132) (Nat.add (share w 504647 504931 90827) (Nat.add (share w 97212 98204 18206) (Nat.add (share w 817711 818256 24257) (Nat.add (share w 634525 634844 60392) (Nat.add (share w 1213749 1214408 9498) (Nat.add (share w 89749 90916 17975) (Nat.add (share w 631697 632117 42658) (Nat.add (share w 1202816 1203231 30195) (Nat.add (share w 1221038 1221860 16388) (0)))))))))))))))))))))))))))))))
private theorem score20_eq (w : Nat) : score20 w = partialSum w ps20 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_0 : testFn score20 (19999 * 19 * total ps20) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_1 : testFn score20 (19999 * 19 * total ps20) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_2 : testFn score20 (19999 * 19 * total ps20) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_3 : testFn score20 (19999 * 19 * total ps20) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_4 : testFn score20 (19999 * 19 * total ps20) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_5 : testFn score20 (19999 * 19 * total ps20) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_6 : testFn score20 (19999 * 19 * total ps20) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_7 : testFn score20 (19999 * 19 * total ps20) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_8 : testFn score20 (19999 * 19 * total ps20) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_9 : testFn score20 (19999 * 19 * total ps20) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_10 : testFn score20 (19999 * 19 * total ps20) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_11 : testFn score20 (19999 * 19 * total ps20) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_12 : testFn score20 (19999 * 19 * total ps20) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_13 : testFn score20 (19999 * 19 * total ps20) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_14 : testFn score20 (19999 * 19 * total ps20) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_15 : testFn score20 (19999 * 19 * total ps20) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_16 : testFn score20 (19999 * 19 * total ps20) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_17 : testFn score20 (19999 * 19 * total ps20) 6529 257 = true := by
  decide +kernel

private theorem weights20 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6785) :
    100000 * partialSum w ps20 ≤ 19999 * (19 * w * total ps20) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps20 score20 (total ps20) score20_eq 1 384 w ws20_0 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 385 384 w ws20_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps20 score20 (total ps20) score20_eq 769 384 w ws20_2 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 1153 384 w ws20_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps20 score20 (total ps20) score20_eq 1537 384 w ws20_4 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 1921 384 w ws20_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps20 score20 (total ps20) score20_eq 2305 384 w ws20_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps20 score20 (total ps20) score20_eq 2689 384 w ws20_7 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 3073 384 w ws20_8 (by omega) (by omega)
  · by_cases hsplit : w < 4993
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps20 score20 (total ps20) score20_eq 3457 384 w ws20_9 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 3841 384 w ws20_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps20 score20 (total ps20) score20_eq 4225 384 w ws20_11 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 4609 384 w ws20_12 (by omega) (by omega)
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 5377
        · exact windowFn ps20 score20 (total ps20) score20_eq 4993 384 w ws20_13 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 5377 384 w ws20_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps20 score20 (total ps20) score20_eq 5761 384 w ws20_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps20 score20 (total ps20) score20_eq 6145 384 w ws20_16 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 6529 257 w ws20_17 (by omega) (by omega)

private theorem group20 {M : Nat} (hlo : 676 ≤ M) (hhi : M ≤ 680) : Target M := by
  have hpieces : checkPieces 670 17 ps20 = true := by decide +kernel
  refine assemble (W := 6785) (by decide) (by decide +kernel) hpieces ?_ ?_ weights20 ?_
  · omega
  · omega
  · decide +kernel

private def ps21 : Pieces :=
  [(638100, 638415, 53981),
  (827477, 828207, 6156),
  (85381, 86640, 16655),
  (1206713, 1207212, 28564),
  (990003, 990233, 118896),
  (416861, 417080, 11775),
  (810611, 810916, 8455),
  (812964, 813414, 39332),
  (617924, 618323, 44529),
  (637232, 637490, 36507),
  (1210336, 1210916, 36400),
  (832318, 833138, 15292),
  (998014, 998326, 48977),
  (89084, 90258, 20718),
  (496568, 496860, 22564),
  (1001667, 1001980, 34873),
  (96492, 97494, 12162),
  (1003899, 1004175, 55250),
  (1006832, 1007055, 46043),
  (503899, 504163, 34711),
  (843390, 844012, 23524),
  (814229, 814619, 36471),
  (844640, 845237, 36737),
  (1007603, 1007814, 17064),
  (1221206, 1222027, 14134),
  (1212202, 1212823, 45824),
  (635350, 635709, 34380),
  (610657, 610916, 31344),
  (626121, 626620, 47587),
  (92788, 93876, 19740),
  (133529, 133673, 74421),
  (77973, 79404, 14706),
  (1215820, 1216521, 35056),
  (839692, 840389, 17074)]

private def score21 (w : Nat) : Nat :=
  Nat.add (share w 638100 638415 53981) (Nat.add (share w 827477 828207 6156) (Nat.add (share w 85381 86640 16655) (Nat.add (share w 1206713 1207212 28564) (Nat.add (share w 990003 990233 118896) (Nat.add (share w 416861 417080 11775) (Nat.add (share w 810611 810916 8455) (Nat.add (share w 812964 813414 39332) (Nat.add (share w 617924 618323 44529) (Nat.add (share w 637232 637490 36507) (Nat.add (share w 1210336 1210916 36400) (Nat.add (share w 832318 833138 15292) (Nat.add (share w 998014 998326 48977) (Nat.add (share w 89084 90258 20718) (Nat.add (share w 496568 496860 22564) (Nat.add (share w 1001667 1001980 34873) (Nat.add (share w 96492 97494 12162) (Nat.add (share w 1003899 1004175 55250) (Nat.add (share w 1006832 1007055 46043) (Nat.add (share w 503899 504163 34711) (Nat.add (share w 843390 844012 23524) (Nat.add (share w 814229 814619 36471) (Nat.add (share w 844640 845237 36737) (Nat.add (share w 1007603 1007814 17064) (Nat.add (share w 1221206 1222027 14134) (Nat.add (share w 1212202 1212823 45824) (Nat.add (share w 635350 635709 34380) (Nat.add (share w 610657 610916 31344) (Nat.add (share w 626121 626620 47587) (Nat.add (share w 92788 93876 19740) (Nat.add (share w 133529 133673 74421) (Nat.add (share w 77973 79404 14706) (Nat.add (share w 1215820 1216521 35056) (Nat.add (share w 839692 840389 17074) (0))))))))))))))))))))))))))))))))))
private theorem score21_eq (w : Nat) : score21 w = partialSum w ps21 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_0 : testFn score21 (19999 * 19 * total ps21) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_1 : testFn score21 (19999 * 19 * total ps21) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_2 : testFn score21 (19999 * 19 * total ps21) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_3 : testFn score21 (19999 * 19 * total ps21) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_4 : testFn score21 (19999 * 19 * total ps21) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_5 : testFn score21 (19999 * 19 * total ps21) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_6 : testFn score21 (19999 * 19 * total ps21) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_7 : testFn score21 (19999 * 19 * total ps21) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_8 : testFn score21 (19999 * 19 * total ps21) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_9 : testFn score21 (19999 * 19 * total ps21) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_10 : testFn score21 (19999 * 19 * total ps21) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_11 : testFn score21 (19999 * 19 * total ps21) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_12 : testFn score21 (19999 * 19 * total ps21) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_13 : testFn score21 (19999 * 19 * total ps21) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_14 : testFn score21 (19999 * 19 * total ps21) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_15 : testFn score21 (19999 * 19 * total ps21) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_16 : testFn score21 (19999 * 19 * total ps21) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_17 : testFn score21 (19999 * 19 * total ps21) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_18 : testFn score21 (19999 * 19 * total ps21) 6913 86 = true := by
  decide +kernel

private theorem weights21 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6998) :
    100000 * partialSum w ps21 ≤ 19999 * (19 * w * total ps21) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps21 score21 (total ps21) score21_eq 1 384 w ws21_0 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 385 384 w ws21_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps21 score21 (total ps21) score21_eq 769 384 w ws21_2 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 1153 384 w ws21_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps21 score21 (total ps21) score21_eq 1537 384 w ws21_4 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 1921 384 w ws21_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps21 score21 (total ps21) score21_eq 2305 384 w ws21_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps21 score21 (total ps21) score21_eq 2689 384 w ws21_7 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 3073 384 w ws21_8 (by omega) (by omega)
  · by_cases hsplit : w < 5377
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps21 score21 (total ps21) score21_eq 3457 384 w ws21_9 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 3841 384 w ws21_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps21 score21 (total ps21) score21_eq 4225 384 w ws21_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps21 score21 (total ps21) score21_eq 4609 384 w ws21_12 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 4993 384 w ws21_13 (by omega) (by omega)
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5761
        · exact windowFn ps21 score21 (total ps21) score21_eq 5377 384 w ws21_14 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 5761 384 w ws21_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps21 score21 (total ps21) score21_eq 6145 384 w ws21_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps21 score21 (total ps21) score21_eq 6529 384 w ws21_17 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 6913 86 w ws21_18 (by omega) (by omega)

private theorem group21 {M : Nat} (hlo : 681 ≤ M) (hhi : M ≤ 685) : Target M := by
  have hpieces : checkPieces 675 17 ps21 = true := by decide +kernel
  refine assemble (W := 6998) (by decide) (by decide +kernel) hpieces ?_ ?_ weights21 ?_
  · omega
  · omega
  · decide +kernel

private def ps22 : Pieces :=
  [(819155, 819659, 10749),
  (995861, 996130, 88010),
  (415053, 415247, 47804),
  (499471, 499806, 12403),
  (132547, 132713, 101861),
  (632547, 632904, 60436),
  (837198, 837940, 20558),
  (511889, 512075, 60543),
  (1216017, 1216718, 24547),
  (846968, 847512, 28858),
  (990075, 990304, 17438),
  (1003870, 1004145, 24336),
  (633429, 633816, 64161),
  (821516, 822126, 11302),
  (501657, 501977, 39042),
  (1223211, 1224071, 30232),
  (92106, 93201, 34877),
  (1210678, 1211260, 32054),
  (88429, 89609, 15766),
  (845782, 846352, 37061),
  (81076, 82425, 19119),
  (1207086, 1207589, 24783),
  (506802, 507004, 61089),
  (77400, 78833, 12153),
  (813139, 813590, 24421),
  (995161, 995414, 71892),
  (998753, 999075, 22365),
  (1212420, 1213041, 41340),
  (816737, 817255, 29581),
  (627026, 627515, 56430),
  (810709, 811113, 22955)]

private def score22 (w : Nat) : Nat :=
  Nat.add (share w 819155 819659 10749) (Nat.add (share w 995861 996130 88010) (Nat.add (share w 415053 415247 47804) (Nat.add (share w 499471 499806 12403) (Nat.add (share w 132547 132713 101861) (Nat.add (share w 632547 632904 60436) (Nat.add (share w 837198 837940 20558) (Nat.add (share w 511889 512075 60543) (Nat.add (share w 1216017 1216718 24547) (Nat.add (share w 846968 847512 28858) (Nat.add (share w 990075 990304 17438) (Nat.add (share w 1003870 1004145 24336) (Nat.add (share w 633429 633816 64161) (Nat.add (share w 821516 822126 11302) (Nat.add (share w 501657 501977 39042) (Nat.add (share w 1223211 1224071 30232) (Nat.add (share w 92106 93201 34877) (Nat.add (share w 1210678 1211260 32054) (Nat.add (share w 88429 89609 15766) (Nat.add (share w 845782 846352 37061) (Nat.add (share w 81076 82425 19119) (Nat.add (share w 1207086 1207589 24783) (Nat.add (share w 506802 507004 61089) (Nat.add (share w 77400 78833 12153) (Nat.add (share w 813139 813590 24421) (Nat.add (share w 995161 995414 71892) (Nat.add (share w 998753 999075 22365) (Nat.add (share w 1212420 1213041 41340) (Nat.add (share w 816737 817255 29581) (Nat.add (share w 627026 627515 56430) (Nat.add (share w 810709 811113 22955) (0)))))))))))))))))))))))))))))))
private theorem score22_eq (w : Nat) : score22 w = partialSum w ps22 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_0 : testFn score22 (19999 * 19 * total ps22) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_1 : testFn score22 (19999 * 19 * total ps22) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_2 : testFn score22 (19999 * 19 * total ps22) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_3 : testFn score22 (19999 * 19 * total ps22) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_4 : testFn score22 (19999 * 19 * total ps22) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_5 : testFn score22 (19999 * 19 * total ps22) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_6 : testFn score22 (19999 * 19 * total ps22) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_7 : testFn score22 (19999 * 19 * total ps22) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_8 : testFn score22 (19999 * 19 * total ps22) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_9 : testFn score22 (19999 * 19 * total ps22) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_10 : testFn score22 (19999 * 19 * total ps22) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_11 : testFn score22 (19999 * 19 * total ps22) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_12 : testFn score22 (19999 * 19 * total ps22) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_13 : testFn score22 (19999 * 19 * total ps22) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_14 : testFn score22 (19999 * 19 * total ps22) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_15 : testFn score22 (19999 * 19 * total ps22) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_16 : testFn score22 (19999 * 19 * total ps22) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_17 : testFn score22 (19999 * 19 * total ps22) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_18 : testFn score22 (19999 * 19 * total ps22) 6913 136 = true := by
  decide +kernel

private theorem weights22 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7048) :
    100000 * partialSum w ps22 ≤ 19999 * (19 * w * total ps22) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps22 score22 (total ps22) score22_eq 1 384 w ws22_0 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 385 384 w ws22_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps22 score22 (total ps22) score22_eq 769 384 w ws22_2 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 1153 384 w ws22_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps22 score22 (total ps22) score22_eq 1537 384 w ws22_4 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 1921 384 w ws22_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps22 score22 (total ps22) score22_eq 2305 384 w ws22_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps22 score22 (total ps22) score22_eq 2689 384 w ws22_7 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 3073 384 w ws22_8 (by omega) (by omega)
  · by_cases hsplit : w < 5377
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps22 score22 (total ps22) score22_eq 3457 384 w ws22_9 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 3841 384 w ws22_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps22 score22 (total ps22) score22_eq 4225 384 w ws22_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps22 score22 (total ps22) score22_eq 4609 384 w ws22_12 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 4993 384 w ws22_13 (by omega) (by omega)
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5761
        · exact windowFn ps22 score22 (total ps22) score22_eq 5377 384 w ws22_14 (by omega) (by omega)
        · exact windowFn ps22 score22 (total ps22) score22_eq 5761 384 w ws22_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps22 score22 (total ps22) score22_eq 6145 384 w ws22_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps22 score22 (total ps22) score22_eq 6529 384 w ws22_17 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 6913 136 w ws22_18 (by omega) (by omega)

private theorem group22 {M : Nat} (hlo : 686 ≤ M) (hhi : M ≤ 690) : Target M := by
  have hpieces : checkPieces 680 17 ps22 = true := by decide +kernel
  refine assemble (W := 7048) (by decide) (by decide +kernel) hpieces ?_ ?_ weights22 ?_
  · omega
  · omega
  · decide +kernel

private def ps23 : Pieces :=
  [(1210903, 1211486, 36432),
  (1004559, 1004818, 29928),
  (624297, 624808, 19648),
  (630659, 631053, 51468),
  (502375, 502665, 40786),
  (637019, 637347, 53279),
  (633380, 633765, 38637),
  (487994, 488146, 57386),
  (1216308, 1217009, 33034),
  (613598, 613907, 42581),
  (503842, 504103, 66274),
  (495909, 496158, 66042),
  (1207331, 1207837, 45583),
  (80485, 81837, 13543),
  (131579, 131766, 90273),
  (1209175, 1209720, 39157),
  (831144, 831924, 26134),
  (511803, 511989, 91433),
  (819216, 819779, 47095),
  (69536, 71138, 17503),
  (91433, 92536, 21056),
  (844442, 845033, 25678),
  (618046, 618440, 32931),
  (87784, 88970, 25655),
  (999473, 999807, 47113),
  (1219874, 1220653, 14375),
  (824011, 824625, 34930),
  (846908, 847451, 30348)]

private def score23 (w : Nat) : Nat :=
  Nat.add (share w 1210903 1211486 36432) (Nat.add (share w 1004559 1004818 29928) (Nat.add (share w 624297 624808 19648) (Nat.add (share w 630659 631053 51468) (Nat.add (share w 502375 502665 40786) (Nat.add (share w 637019 637347 53279) (Nat.add (share w 633380 633765 38637) (Nat.add (share w 487994 488146 57386) (Nat.add (share w 1216308 1217009 33034) (Nat.add (share w 613598 613907 42581) (Nat.add (share w 503842 504103 66274) (Nat.add (share w 495909 496158 66042) (Nat.add (share w 1207331 1207837 45583) (Nat.add (share w 80485 81837 13543) (Nat.add (share w 131579 131766 90273) (Nat.add (share w 1209175 1209720 39157) (Nat.add (share w 831144 831924 26134) (Nat.add (share w 511803 511989 91433) (Nat.add (share w 819216 819779 47095) (Nat.add (share w 69536 71138 17503) (Nat.add (share w 91433 92536 21056) (Nat.add (share w 844442 845033 25678) (Nat.add (share w 618046 618440 32931) (Nat.add (share w 87784 88970 25655) (Nat.add (share w 999473 999807 47113) (Nat.add (share w 1219874 1220653 14375) (Nat.add (share w 824011 824625 34930) (Nat.add (share w 846908 847451 30348) (0))))))))))))))))))))))))))))
private theorem score23_eq (w : Nat) : score23 w = partialSum w ps23 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_0 : testFn score23 (19999 * 19 * total ps23) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_1 : testFn score23 (19999 * 19 * total ps23) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_2 : testFn score23 (19999 * 19 * total ps23) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_3 : testFn score23 (19999 * 19 * total ps23) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_4 : testFn score23 (19999 * 19 * total ps23) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_5 : testFn score23 (19999 * 19 * total ps23) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_6 : testFn score23 (19999 * 19 * total ps23) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_7 : testFn score23 (19999 * 19 * total ps23) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_8 : testFn score23 (19999 * 19 * total ps23) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_9 : testFn score23 (19999 * 19 * total ps23) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_10 : testFn score23 (19999 * 19 * total ps23) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_11 : testFn score23 (19999 * 19 * total ps23) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_12 : testFn score23 (19999 * 19 * total ps23) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_13 : testFn score23 (19999 * 19 * total ps23) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_14 : testFn score23 (19999 * 19 * total ps23) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_15 : testFn score23 (19999 * 19 * total ps23) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_16 : testFn score23 (19999 * 19 * total ps23) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_17 : testFn score23 (19999 * 19 * total ps23) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_18 : testFn score23 (19999 * 19 * total ps23) 6913 71 = true := by
  decide +kernel

private theorem weights23 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 6983) :
    100000 * partialSum w ps23 ≤ 19999 * (19 * w * total ps23) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps23 score23 (total ps23) score23_eq 1 384 w ws23_0 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 385 384 w ws23_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps23 score23 (total ps23) score23_eq 769 384 w ws23_2 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 1153 384 w ws23_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps23 score23 (total ps23) score23_eq 1537 384 w ws23_4 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 1921 384 w ws23_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps23 score23 (total ps23) score23_eq 2305 384 w ws23_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps23 score23 (total ps23) score23_eq 2689 384 w ws23_7 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 3073 384 w ws23_8 (by omega) (by omega)
  · by_cases hsplit : w < 5377
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps23 score23 (total ps23) score23_eq 3457 384 w ws23_9 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 3841 384 w ws23_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps23 score23 (total ps23) score23_eq 4225 384 w ws23_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps23 score23 (total ps23) score23_eq 4609 384 w ws23_12 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 4993 384 w ws23_13 (by omega) (by omega)
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5761
        · exact windowFn ps23 score23 (total ps23) score23_eq 5377 384 w ws23_14 (by omega) (by omega)
        · exact windowFn ps23 score23 (total ps23) score23_eq 5761 384 w ws23_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps23 score23 (total ps23) score23_eq 6145 384 w ws23_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps23 score23 (total ps23) score23_eq 6529 384 w ws23_17 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 6913 71 w ws23_18 (by omega) (by omega)

private theorem group23 {M : Nat} (hlo : 691 ≤ M) (hhi : M ≤ 695) : Target M := by
  have hpieces : checkPieces 685 17 ps23 = true := by decide +kernel
  refine assemble (W := 6983) (by decide) (by decide +kernel) hpieces ?_ ?_ weights23 ?_
  · omega
  · omega
  · decide +kernel

private def ps24 : Pieces :=
  [(490942, 491139, 36270),
  (998770, 999088, 48015),
  (629713, 630125, 23218),
  (112510, 113128, 28019),
  (1212953, 1213577, 38374),
  (1209407, 1209954, 34601),
  (1214776, 1215439, 42584),
  (1216499, 1217200, 11231),
  (1207694, 1208203, 33223),
  (416262, 416475, 30728),
  (508848, 509071, 36727),
  (101640, 102504, 19617),
  (105264, 106045, 12769),
  (612793, 613085, 51779),
  (995920, 996186, 80760),
  (625191, 625701, 62325),
  (845566, 846130, 32629),
  (990216, 990444, 10945),
  (834728, 835507, 12373),
  (631503, 631915, 45251),
  (848017, 848534, 40323),
  (819336, 819896, 49677),
  (617208, 617584, 63355),
  (855264, 855636, 14344),
  (98017, 98963, 11529),
  (1009598, 1009770, 99022),
  (1003814, 1004086, 29151),
  (87148, 88340, 23832),
  (986655, 986842, 53079),
  (495938, 496186, 42466),
  (65409, 67094, 9762),
  (816949, 817465, 32457)]

private def score24 (w : Nat) : Nat :=
  Nat.add (share w 490942 491139 36270) (Nat.add (share w 998770 999088 48015) (Nat.add (share w 629713 630125 23218) (Nat.add (share w 112510 113128 28019) (Nat.add (share w 1212953 1213577 38374) (Nat.add (share w 1209407 1209954 34601) (Nat.add (share w 1214776 1215439 42584) (Nat.add (share w 1216499 1217200 11231) (Nat.add (share w 1207694 1208203 33223) (Nat.add (share w 416262 416475 30728) (Nat.add (share w 508848 509071 36727) (Nat.add (share w 101640 102504 19617) (Nat.add (share w 105264 106045 12769) (Nat.add (share w 612793 613085 51779) (Nat.add (share w 995920 996186 80760) (Nat.add (share w 625191 625701 62325) (Nat.add (share w 845566 846130 32629) (Nat.add (share w 990216 990444 10945) (Nat.add (share w 834728 835507 12373) (Nat.add (share w 631503 631915 45251) (Nat.add (share w 848017 848534 40323) (Nat.add (share w 819336 819896 49677) (Nat.add (share w 617208 617584 63355) (Nat.add (share w 855264 855636 14344) (Nat.add (share w 98017 98963 11529) (Nat.add (share w 1009598 1009770 99022) (Nat.add (share w 1003814 1004086 29151) (Nat.add (share w 87148 88340 23832) (Nat.add (share w 986655 986842 53079) (Nat.add (share w 495938 496186 42466) (Nat.add (share w 65409 67094 9762) (Nat.add (share w 816949 817465 32457) (0))))))))))))))))))))))))))))))))
private theorem score24_eq (w : Nat) : score24 w = partialSum w ps24 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_0 : testFn score24 (19999 * 19 * total ps24) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_1 : testFn score24 (19999 * 19 * total ps24) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_2 : testFn score24 (19999 * 19 * total ps24) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_3 : testFn score24 (19999 * 19 * total ps24) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_4 : testFn score24 (19999 * 19 * total ps24) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_5 : testFn score24 (19999 * 19 * total ps24) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_6 : testFn score24 (19999 * 19 * total ps24) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_7 : testFn score24 (19999 * 19 * total ps24) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_8 : testFn score24 (19999 * 19 * total ps24) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_9 : testFn score24 (19999 * 19 * total ps24) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_10 : testFn score24 (19999 * 19 * total ps24) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_11 : testFn score24 (19999 * 19 * total ps24) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_12 : testFn score24 (19999 * 19 * total ps24) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_13 : testFn score24 (19999 * 19 * total ps24) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_14 : testFn score24 (19999 * 19 * total ps24) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_15 : testFn score24 (19999 * 19 * total ps24) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_16 : testFn score24 (19999 * 19 * total ps24) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_17 : testFn score24 (19999 * 19 * total ps24) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_18 : testFn score24 (19999 * 19 * total ps24) 6913 211 = true := by
  decide +kernel

private theorem weights24 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7123) :
    100000 * partialSum w ps24 ≤ 19999 * (19 * w * total ps24) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps24 score24 (total ps24) score24_eq 1 384 w ws24_0 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 385 384 w ws24_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps24 score24 (total ps24) score24_eq 769 384 w ws24_2 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 1153 384 w ws24_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps24 score24 (total ps24) score24_eq 1537 384 w ws24_4 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 1921 384 w ws24_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps24 score24 (total ps24) score24_eq 2305 384 w ws24_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps24 score24 (total ps24) score24_eq 2689 384 w ws24_7 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 3073 384 w ws24_8 (by omega) (by omega)
  · by_cases hsplit : w < 5377
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps24 score24 (total ps24) score24_eq 3457 384 w ws24_9 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 3841 384 w ws24_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps24 score24 (total ps24) score24_eq 4225 384 w ws24_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps24 score24 (total ps24) score24_eq 4609 384 w ws24_12 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 4993 384 w ws24_13 (by omega) (by omega)
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5761
        · exact windowFn ps24 score24 (total ps24) score24_eq 5377 384 w ws24_14 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 5761 384 w ws24_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps24 score24 (total ps24) score24_eq 6145 384 w ws24_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps24 score24 (total ps24) score24_eq 6529 384 w ws24_17 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 6913 211 w ws24_18 (by omega) (by omega)

private theorem group24 {M : Nat} (hlo : 696 ≤ M) (hhi : M ≤ 700) : Target M := by
  have hpieces : checkPieces 690 17 ps24 = true := by decide +kernel
  refine assemble (W := 7123) (by decide) (by decide +kernel) hpieces ?_ ?_ weights24 ?_
  · omega
  · omega
  · decide +kernel

private def ps25 : Pieces :=
  [(90118, 91235, 22722),
  (612862, 613154, 18498),
  (818240, 818776, 13553),
  (990286, 990512, 104312),
  (1213266, 1213891, 40681),
  (630562, 630985, 44218),
  (828818, 829552, 25165),
  (82924, 84203, 14263),
  (1207932, 1208443, 23912),
  (613726, 614035, 41390),
  (505203, 505471, 34273),
  (626089, 626575, 33535),
  (1214975, 1215638, 22676),
  (508785, 509007, 46532),
  (844299, 844885, 31666),
  (498068, 498376, 38403),
  (493144, 493373, 91799),
  (1227330, 1228259, 16115),
  (637725, 638037, 51368),
  (1209750, 1210299, 21461),
  (845514, 846076, 38275),
  (502341, 502627, 42160),
  (618124, 618515, 40433),
  (840707, 841363, 20522),
  (133283, 133429, 130834),
  (820608, 821188, 30504),
  (93715, 94751, 31915),
  (999480, 999810, 36371),
  (1211453, 1212040, 16653),
  (1206233, 1206707, 21327),
  (75729, 77170, 16178)]

private def score25 (w : Nat) : Nat :=
  Nat.add (share w 90118 91235 22722) (Nat.add (share w 612862 613154 18498) (Nat.add (share w 818240 818776 13553) (Nat.add (share w 990286 990512 104312) (Nat.add (share w 1213266 1213891 40681) (Nat.add (share w 630562 630985 44218) (Nat.add (share w 828818 829552 25165) (Nat.add (share w 82924 84203 14263) (Nat.add (share w 1207932 1208443 23912) (Nat.add (share w 613726 614035 41390) (Nat.add (share w 505203 505471 34273) (Nat.add (share w 626089 626575 33535) (Nat.add (share w 1214975 1215638 22676) (Nat.add (share w 508785 509007 46532) (Nat.add (share w 844299 844885 31666) (Nat.add (share w 498068 498376 38403) (Nat.add (share w 493144 493373 91799) (Nat.add (share w 1227330 1228259 16115) (Nat.add (share w 637725 638037 51368) (Nat.add (share w 1209750 1210299 21461) (Nat.add (share w 845514 846076 38275) (Nat.add (share w 502341 502627 42160) (Nat.add (share w 618124 618515 40433) (Nat.add (share w 840707 841363 20522) (Nat.add (share w 133283 133429 130834) (Nat.add (share w 820608 821188 30504) (Nat.add (share w 93715 94751 31915) (Nat.add (share w 999480 999810 36371) (Nat.add (share w 1211453 1212040 16653) (Nat.add (share w 1206233 1206707 21327) (Nat.add (share w 75729 77170 16178) (0)))))))))))))))))))))))))))))))
private theorem score25_eq (w : Nat) : score25 w = partialSum w ps25 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_0 : testFn score25 (19999 * 19 * total ps25) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_1 : testFn score25 (19999 * 19 * total ps25) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_2 : testFn score25 (19999 * 19 * total ps25) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_3 : testFn score25 (19999 * 19 * total ps25) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_4 : testFn score25 (19999 * 19 * total ps25) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_5 : testFn score25 (19999 * 19 * total ps25) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_6 : testFn score25 (19999 * 19 * total ps25) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_7 : testFn score25 (19999 * 19 * total ps25) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_8 : testFn score25 (19999 * 19 * total ps25) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_9 : testFn score25 (19999 * 19 * total ps25) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_10 : testFn score25 (19999 * 19 * total ps25) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_11 : testFn score25 (19999 * 19 * total ps25) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_12 : testFn score25 (19999 * 19 * total ps25) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_13 : testFn score25 (19999 * 19 * total ps25) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_14 : testFn score25 (19999 * 19 * total ps25) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_15 : testFn score25 (19999 * 19 * total ps25) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_16 : testFn score25 (19999 * 19 * total ps25) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_17 : testFn score25 (19999 * 19 * total ps25) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_18 : testFn score25 (19999 * 19 * total ps25) 6913 216 = true := by
  decide +kernel

private theorem weights25 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7128) :
    100000 * partialSum w ps25 ≤ 19999 * (19 * w * total ps25) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps25 score25 (total ps25) score25_eq 1 384 w ws25_0 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 385 384 w ws25_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps25 score25 (total ps25) score25_eq 769 384 w ws25_2 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 1153 384 w ws25_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps25 score25 (total ps25) score25_eq 1537 384 w ws25_4 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 1921 384 w ws25_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps25 score25 (total ps25) score25_eq 2305 384 w ws25_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps25 score25 (total ps25) score25_eq 2689 384 w ws25_7 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 3073 384 w ws25_8 (by omega) (by omega)
  · by_cases hsplit : w < 5377
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps25 score25 (total ps25) score25_eq 3457 384 w ws25_9 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 3841 384 w ws25_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps25 score25 (total ps25) score25_eq 4225 384 w ws25_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps25 score25 (total ps25) score25_eq 4609 384 w ws25_12 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 4993 384 w ws25_13 (by omega) (by omega)
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5761
        · exact windowFn ps25 score25 (total ps25) score25_eq 5377 384 w ws25_14 (by omega) (by omega)
        · exact windowFn ps25 score25 (total ps25) score25_eq 5761 384 w ws25_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps25 score25 (total ps25) score25_eq 6145 384 w ws25_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps25 score25 (total ps25) score25_eq 6529 384 w ws25_17 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 6913 216 w ws25_18 (by omega) (by omega)

private theorem group25 {M : Nat} (hlo : 701 ≤ M) (hhi : M ≤ 705) : Target M := by
  have hpieces : checkPieces 695 17 ps25 = true := by decide +kernel
  refine assemble (W := 7128) (by decide) (by decide +kernel) hpieces ?_ ?_ weights25 ?_
  · omega
  · omega
  · decide +kernel

private def ps26 : Pieces :=
  [(624308, 624812, 23891),
  (618201, 618589, 5133),
  (615569, 615909, 27344),
  (832352, 833145, 19668),
  (498781, 499099, 52633),
  (820715, 821240, 15951),
  (89474, 90598, 24191),
  (986843, 987029, 30497),
  (1215268, 1215932, 33062),
  (831190, 831954, 10709),
  (999484, 999812, 38761),
  (93046, 94089, 24589),
  (629633, 630067, 27584),
  (613790, 614097, 39032),
  (493192, 493421, 60953),
  (823014, 823635, 15465),
  (626969, 627445, 35524),
  (114474, 115039, 23478),
  (1202982, 1203383, 34402),
  (845409, 845969, 29764),
  (1218760, 1219498, 21214),
  (812510, 812936, 36881),
  (508723, 508944, 58808),
  (990354, 990580, 103044),
  (100188, 101073, 25998),
  (611218, 611477, 25721),
  (818366, 818900, 48435),
  (132331, 132497, 104014),
  (96617, 97581, 11297),
  (1213471, 1214097, 34946),
  (619933, 620354, 28481),
  (995296, 995545, 58771),
  (1211776, 1212365, 45365)]

private def score26 (w : Nat) : Nat :=
  Nat.add (share w 624308 624812 23891) (Nat.add (share w 618201 618589 5133) (Nat.add (share w 615569 615909 27344) (Nat.add (share w 832352 833145 19668) (Nat.add (share w 498781 499099 52633) (Nat.add (share w 820715 821240 15951) (Nat.add (share w 89474 90598 24191) (Nat.add (share w 986843 987029 30497) (Nat.add (share w 1215268 1215932 33062) (Nat.add (share w 831190 831954 10709) (Nat.add (share w 999484 999812 38761) (Nat.add (share w 93046 94089 24589) (Nat.add (share w 629633 630067 27584) (Nat.add (share w 613790 614097 39032) (Nat.add (share w 493192 493421 60953) (Nat.add (share w 823014 823635 15465) (Nat.add (share w 626969 627445 35524) (Nat.add (share w 114474 115039 23478) (Nat.add (share w 1202982 1203383 34402) (Nat.add (share w 845409 845969 29764) (Nat.add (share w 1218760 1219498 21214) (Nat.add (share w 812510 812936 36881) (Nat.add (share w 508723 508944 58808) (Nat.add (share w 990354 990580 103044) (Nat.add (share w 100188 101073 25998) (Nat.add (share w 611218 611477 25721) (Nat.add (share w 818366 818900 48435) (Nat.add (share w 132331 132497 104014) (Nat.add (share w 96617 97581 11297) (Nat.add (share w 1213471 1214097 34946) (Nat.add (share w 619933 620354 28481) (Nat.add (share w 995296 995545 58771) (Nat.add (share w 1211776 1212365 45365) (0)))))))))))))))))))))))))))))))))
private theorem score26_eq (w : Nat) : score26 w = partialSum w ps26 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_0 : testFn score26 (19999 * 19 * total ps26) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_1 : testFn score26 (19999 * 19 * total ps26) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_2 : testFn score26 (19999 * 19 * total ps26) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_3 : testFn score26 (19999 * 19 * total ps26) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_4 : testFn score26 (19999 * 19 * total ps26) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_5 : testFn score26 (19999 * 19 * total ps26) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_6 : testFn score26 (19999 * 19 * total ps26) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_7 : testFn score26 (19999 * 19 * total ps26) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_8 : testFn score26 (19999 * 19 * total ps26) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_9 : testFn score26 (19999 * 19 * total ps26) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_10 : testFn score26 (19999 * 19 * total ps26) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_11 : testFn score26 (19999 * 19 * total ps26) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_12 : testFn score26 (19999 * 19 * total ps26) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_13 : testFn score26 (19999 * 19 * total ps26) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_14 : testFn score26 (19999 * 19 * total ps26) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_15 : testFn score26 (19999 * 19 * total ps26) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_16 : testFn score26 (19999 * 19 * total ps26) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_17 : testFn score26 (19999 * 19 * total ps26) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_18 : testFn score26 (19999 * 19 * total ps26) 6913 305 = true := by
  decide +kernel

private theorem weights26 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7217) :
    100000 * partialSum w ps26 ≤ 19999 * (19 * w * total ps26) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps26 score26 (total ps26) score26_eq 1 384 w ws26_0 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 385 384 w ws26_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps26 score26 (total ps26) score26_eq 769 384 w ws26_2 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 1153 384 w ws26_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps26 score26 (total ps26) score26_eq 1537 384 w ws26_4 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 1921 384 w ws26_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps26 score26 (total ps26) score26_eq 2305 384 w ws26_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps26 score26 (total ps26) score26_eq 2689 384 w ws26_7 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 3073 384 w ws26_8 (by omega) (by omega)
  · by_cases hsplit : w < 5377
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps26 score26 (total ps26) score26_eq 3457 384 w ws26_9 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 3841 384 w ws26_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps26 score26 (total ps26) score26_eq 4225 384 w ws26_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps26 score26 (total ps26) score26_eq 4609 384 w ws26_12 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 4993 384 w ws26_13 (by omega) (by omega)
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5761
        · exact windowFn ps26 score26 (total ps26) score26_eq 5377 384 w ws26_14 (by omega) (by omega)
        · exact windowFn ps26 score26 (total ps26) score26_eq 5761 384 w ws26_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps26 score26 (total ps26) score26_eq 6145 384 w ws26_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps26 score26 (total ps26) score26_eq 6529 384 w ws26_17 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 6913 305 w ws26_18 (by omega) (by omega)

private theorem group26 {M : Nat} (hlo : 706 ≤ M) (hhi : M ≤ 710) : Target M := by
  have hpieces : checkPieces 700 17 ps26 = true := by decide +kernel
  refine assemble (W := 7217) (by decide) (by decide +kernel) hpieces ?_ ?_ weights26 ?_
  · omega
  · omega
  · decide +kernel

private def ps27 : Pieces :=
  [(106570, 107307, 18291),
  (74655, 76100, 25275),
  (500187, 500512, 37382),
  (833520, 834309, 12853),
  (1210308, 1210861, 30350),
  (848843, 849332, 15612),
  (996005, 996267, 106558),
  (81747, 83035, 19175),
  (1218933, 1219671, 6182),
  (1199906, 1200238, 25710),
  (714472, 714600, 53408),
  (640215, 640485, 48435),
  (1003733, 1004000, 31218),
  (821958, 822508, 46303),
  (841771, 842397, 16370),
  (623443, 623926, 19187),
  (1213775, 1214402, 15692),
  (493239, 493467, 48094),
  (813814, 814261, 22644),
  (508661, 508882, 30280),
  (92386, 93437, 24072),
  (1205044, 1205487, 36172),
  (635780, 636117, 60571),
  (617381, 617752, 49882),
  (816155, 816645, 44759),
  (1206840, 1207320, 31499),
  (990421, 990646, 87009),
  (490448, 490633, 22132),
  (625186, 625686, 44000),
  (812683, 813109, 33935),
  (491131, 491327, 52391),
  (1215461, 1216125, 41260),
  (633143, 633521, 32207)]

private def score27 (w : Nat) : Nat :=
  Nat.add (share w 106570 107307 18291) (Nat.add (share w 74655 76100 25275) (Nat.add (share w 500187 500512 37382) (Nat.add (share w 833520 834309 12853) (Nat.add (share w 1210308 1210861 30350) (Nat.add (share w 848843 849332 15612) (Nat.add (share w 996005 996267 106558) (Nat.add (share w 81747 83035 19175) (Nat.add (share w 1218933 1219671 6182) (Nat.add (share w 1199906 1200238 25710) (Nat.add (share w 714472 714600 53408) (Nat.add (share w 640215 640485 48435) (Nat.add (share w 1003733 1004000 31218) (Nat.add (share w 821958 822508 46303) (Nat.add (share w 841771 842397 16370) (Nat.add (share w 623443 623926 19187) (Nat.add (share w 1213775 1214402 15692) (Nat.add (share w 493239 493467 48094) (Nat.add (share w 813814 814261 22644) (Nat.add (share w 508661 508882 30280) (Nat.add (share w 92386 93437 24072) (Nat.add (share w 1205044 1205487 36172) (Nat.add (share w 635780 636117 60571) (Nat.add (share w 617381 617752 49882) (Nat.add (share w 816155 816645 44759) (Nat.add (share w 1206840 1207320 31499) (Nat.add (share w 990421 990646 87009) (Nat.add (share w 490448 490633 22132) (Nat.add (share w 625186 625686 44000) (Nat.add (share w 812683 813109 33935) (Nat.add (share w 491131 491327 52391) (Nat.add (share w 1215461 1216125 41260) (Nat.add (share w 633143 633521 32207) (0)))))))))))))))))))))))))))))))))
private theorem score27_eq (w : Nat) : score27 w = partialSum w ps27 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_0 : testFn score27 (19999 * 19 * total ps27) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_1 : testFn score27 (19999 * 19 * total ps27) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_2 : testFn score27 (19999 * 19 * total ps27) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_3 : testFn score27 (19999 * 19 * total ps27) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_4 : testFn score27 (19999 * 19 * total ps27) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_5 : testFn score27 (19999 * 19 * total ps27) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_6 : testFn score27 (19999 * 19 * total ps27) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_7 : testFn score27 (19999 * 19 * total ps27) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_8 : testFn score27 (19999 * 19 * total ps27) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_9 : testFn score27 (19999 * 19 * total ps27) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_10 : testFn score27 (19999 * 19 * total ps27) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_11 : testFn score27 (19999 * 19 * total ps27) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_12 : testFn score27 (19999 * 19 * total ps27) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_13 : testFn score27 (19999 * 19 * total ps27) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_14 : testFn score27 (19999 * 19 * total ps27) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_15 : testFn score27 (19999 * 19 * total ps27) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_16 : testFn score27 (19999 * 19 * total ps27) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_17 : testFn score27 (19999 * 19 * total ps27) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_18 : testFn score27 (19999 * 19 * total ps27) 6913 381 = true := by
  decide +kernel

private theorem weights27 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7293) :
    100000 * partialSum w ps27 ≤ 19999 * (19 * w * total ps27) := by
  by_cases hsplit : w < 3457
  · by_cases hsplit : w < 1537
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps27 score27 (total ps27) score27_eq 1 384 w ws27_0 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 385 384 w ws27_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps27 score27 (total ps27) score27_eq 769 384 w ws27_2 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 1153 384 w ws27_3 (by omega) (by omega)
    · by_cases hsplit : w < 2305
      · by_cases hsplit : w < 1921
        · exact windowFn ps27 score27 (total ps27) score27_eq 1537 384 w ws27_4 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 1921 384 w ws27_5 (by omega) (by omega)
      · by_cases hsplit : w < 2689
        · exact windowFn ps27 score27 (total ps27) score27_eq 2305 384 w ws27_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps27 score27 (total ps27) score27_eq 2689 384 w ws27_7 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 3073 384 w ws27_8 (by omega) (by omega)
  · by_cases hsplit : w < 5377
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3841
        · exact windowFn ps27 score27 (total ps27) score27_eq 3457 384 w ws27_9 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 3841 384 w ws27_10 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · exact windowFn ps27 score27 (total ps27) score27_eq 4225 384 w ws27_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps27 score27 (total ps27) score27_eq 4609 384 w ws27_12 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 4993 384 w ws27_13 (by omega) (by omega)
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5761
        · exact windowFn ps27 score27 (total ps27) score27_eq 5377 384 w ws27_14 (by omega) (by omega)
        · exact windowFn ps27 score27 (total ps27) score27_eq 5761 384 w ws27_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps27 score27 (total ps27) score27_eq 6145 384 w ws27_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps27 score27 (total ps27) score27_eq 6529 384 w ws27_17 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 6913 381 w ws27_18 (by omega) (by omega)

private theorem group27 {M : Nat} (hlo : 711 ≤ M) (hhi : M ≤ 715) : Target M := by
  have hpieces : checkPieces 705 17 ps27 = true := by decide +kernel
  refine assemble (W := 7293) (by decide) (by decide +kernel) hpieces ?_ ?_ weights27 ?_
  · omega
  · omega
  · decide +kernel

private def ps28 : Pieces :=
  [(612216, 612490, 18891),
  (413975, 414141, 59645),
  (1220872, 1221645, 15994),
  (990487, 990712, 93510),
  (1212303, 1212895, 27925),
  (70608, 72132, 25774),
  (834693, 835453, 28397),
  (611370, 611629, 65431),
  (493285, 493513, 45506),
  (116383, 116898, 41333),
  (620872, 621303, 28752),
  (360829, 360928, 130598),
  (811646, 812051, 24952),
  (841735, 842359, 25947),
  (853416, 853813, 40140),
  (809410, 809673, 42461),
  (1208859, 1209378, 23387),
  (994657, 994892, 62386),
  (999491, 999814, 44617),
  (621729, 622177, 33614),
  (91735, 92793, 21146),
  (95256, 96237, 17393),
  (619131, 619532, 45087),
  (133989, 134116, 114247),
  (1207079, 1207561, 42416),
  (813975, 814421, 25559),
  (1224320, 1225166, 23620),
  (1205416, 1205862, 41568),
  (489837, 490011, 78245),
  (844067, 844646, 23524),
  (996033, 996293, 81588)]

private def score28 (w : Nat) : Nat :=
  Nat.add (share w 612216 612490 18891) (Nat.add (share w 413975 414141 59645) (Nat.add (share w 1220872 1221645 15994) (Nat.add (share w 990487 990712 93510) (Nat.add (share w 1212303 1212895 27925) (Nat.add (share w 70608 72132 25774) (Nat.add (share w 834693 835453 28397) (Nat.add (share w 611370 611629 65431) (Nat.add (share w 493285 493513 45506) (Nat.add (share w 116383 116898 41333) (Nat.add (share w 620872 621303 28752) (Nat.add (share w 360829 360928 130598) (Nat.add (share w 811646 812051 24952) (Nat.add (share w 841735 842359 25947) (Nat.add (share w 853416 853813 40140) (Nat.add (share w 809410 809673 42461) (Nat.add (share w 1208859 1209378 23387) (Nat.add (share w 994657 994892 62386) (Nat.add (share w 999491 999814 44617) (Nat.add (share w 621729 622177 33614) (Nat.add (share w 91735 92793 21146) (Nat.add (share w 95256 96237 17393) (Nat.add (share w 619131 619532 45087) (Nat.add (share w 133989 134116 114247) (Nat.add (share w 1207079 1207561 42416) (Nat.add (share w 813975 814421 25559) (Nat.add (share w 1224320 1225166 23620) (Nat.add (share w 1205416 1205862 41568) (Nat.add (share w 489837 490011 78245) (Nat.add (share w 844067 844646 23524) (Nat.add (share w 996033 996293 81588) (0)))))))))))))))))))))))))))))))
private theorem score28_eq (w : Nat) : score28 w = partialSum w ps28 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_0 : testFn score28 (19999 * 19 * total ps28) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_1 : testFn score28 (19999 * 19 * total ps28) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_2 : testFn score28 (19999 * 19 * total ps28) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_3 : testFn score28 (19999 * 19 * total ps28) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_4 : testFn score28 (19999 * 19 * total ps28) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_5 : testFn score28 (19999 * 19 * total ps28) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_6 : testFn score28 (19999 * 19 * total ps28) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_7 : testFn score28 (19999 * 19 * total ps28) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_8 : testFn score28 (19999 * 19 * total ps28) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_9 : testFn score28 (19999 * 19 * total ps28) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_10 : testFn score28 (19999 * 19 * total ps28) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_11 : testFn score28 (19999 * 19 * total ps28) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_12 : testFn score28 (19999 * 19 * total ps28) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_13 : testFn score28 (19999 * 19 * total ps28) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_14 : testFn score28 (19999 * 19 * total ps28) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_15 : testFn score28 (19999 * 19 * total ps28) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_16 : testFn score28 (19999 * 19 * total ps28) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_17 : testFn score28 (19999 * 19 * total ps28) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_18 : testFn score28 (19999 * 19 * total ps28) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_19 : testFn score28 (19999 * 19 * total ps28) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_20 : testFn score28 (19999 * 19 * total ps28) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_21 : testFn score28 (19999 * 19 * total ps28) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_22 : testFn score28 (19999 * 19 * total ps28) 8449 105 = true := by
  decide +kernel

private theorem weights28 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8553) :
    100000 * partialSum w ps28 ≤ 19999 * (19 * w * total ps28) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps28 score28 (total ps28) score28_eq 1 384 w ws28_0 (by omega) (by omega)
        · exact windowFn ps28 score28 (total ps28) score28_eq 385 384 w ws28_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps28 score28 (total ps28) score28_eq 769 384 w ws28_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps28 score28 (total ps28) score28_eq 1153 384 w ws28_3 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 1537 384 w ws28_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps28 score28 (total ps28) score28_eq 1921 384 w ws28_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps28 score28 (total ps28) score28_eq 2305 384 w ws28_6 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 2689 384 w ws28_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps28 score28 (total ps28) score28_eq 3073 384 w ws28_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps28 score28 (total ps28) score28_eq 3457 384 w ws28_9 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 3841 384 w ws28_10 (by omega) (by omega)
  · by_cases hsplit : w < 6529
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4609
        · exact windowFn ps28 score28 (total ps28) score28_eq 4225 384 w ws28_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps28 score28 (total ps28) score28_eq 4609 384 w ws28_12 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 4993 384 w ws28_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps28 score28 (total ps28) score28_eq 5377 384 w ws28_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps28 score28 (total ps28) score28_eq 5761 384 w ws28_15 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 6145 384 w ws28_16 (by omega) (by omega)
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · exact windowFn ps28 score28 (total ps28) score28_eq 6529 384 w ws28_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps28 score28 (total ps28) score28_eq 6913 384 w ws28_18 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 7297 384 w ws28_19 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · exact windowFn ps28 score28 (total ps28) score28_eq 7681 384 w ws28_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps28 score28 (total ps28) score28_eq 8065 384 w ws28_21 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 8449 105 w ws28_22 (by omega) (by omega)

private theorem group28 {M : Nat} (hlo : 716 ≤ M) (hhi : M ≤ 720) : Target M := by
  have hpieces : checkPieces 710 17 ps28 = true := by decide +kernel
  refine assemble (W := 8553) (by decide) (by decide +kernel) hpieces ?_ ?_ weights28 ?_
  · omega
  · omega
  · decide +kernel

private def ps29 : Pieces :=
  [(1221111, 1221883, 32200),
  (823226, 823838, 13501),
  (415703, 415899, 62480),
  (614036, 614341, 37140),
  (814134, 814501, 16631),
  (1212510, 1213102, 50681),
  (834681, 835436, 15057),
  (637370, 637679, 67491),
  (998813, 999120, 57429),
  (87597, 88739, 35727),
  (504356, 504626, 58260),
  (843978, 844553, 43204),
  (848648, 849134, 50793),
  (1214271, 1214900, 31096),
  (1006451, 1006669, 53032),
  (1215934, 1216599, 27126),
  (809509, 809872, 38106),
  (133052, 133198, 90763),
  (630407, 630820, 38229),
  (849835, 850299, 23503),
  (1205660, 1206109, 16793),
  (84101, 85319, 31094),
  (990553, 990776, 48994),
  (498121, 498421, 49224),
  (1007855, 1008049, 63687),
  (627799, 628253, 59848),
  (507833, 508061, 72751),
  (94590, 95579, 21564)]

private def score29 (w : Nat) : Nat :=
  Nat.add (share w 1221111 1221883 32200) (Nat.add (share w 823226 823838 13501) (Nat.add (share w 415703 415899 62480) (Nat.add (share w 614036 614341 37140) (Nat.add (share w 814134 814501 16631) (Nat.add (share w 1212510 1213102 50681) (Nat.add (share w 834681 835436 15057) (Nat.add (share w 637370 637679 67491) (Nat.add (share w 998813 999120 57429) (Nat.add (share w 87597 88739 35727) (Nat.add (share w 504356 504626 58260) (Nat.add (share w 843978 844553 43204) (Nat.add (share w 848648 849134 50793) (Nat.add (share w 1214271 1214900 31096) (Nat.add (share w 1006451 1006669 53032) (Nat.add (share w 1215934 1216599 27126) (Nat.add (share w 809509 809872 38106) (Nat.add (share w 133052 133198 90763) (Nat.add (share w 630407 630820 38229) (Nat.add (share w 849835 850299 23503) (Nat.add (share w 1205660 1206109 16793) (Nat.add (share w 84101 85319 31094) (Nat.add (share w 990553 990776 48994) (Nat.add (share w 498121 498421 49224) (Nat.add (share w 1007855 1008049 63687) (Nat.add (share w 627799 628253 59848) (Nat.add (share w 507833 508061 72751) (Nat.add (share w 94590 95579 21564) (0))))))))))))))))))))))))))))
private theorem score29_eq (w : Nat) : score29 w = partialSum w ps29 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_0 : testFn score29 (19999 * 19 * total ps29) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_1 : testFn score29 (19999 * 19 * total ps29) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_2 : testFn score29 (19999 * 19 * total ps29) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_3 : testFn score29 (19999 * 19 * total ps29) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_4 : testFn score29 (19999 * 19 * total ps29) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_5 : testFn score29 (19999 * 19 * total ps29) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_6 : testFn score29 (19999 * 19 * total ps29) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_7 : testFn score29 (19999 * 19 * total ps29) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_8 : testFn score29 (19999 * 19 * total ps29) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_9 : testFn score29 (19999 * 19 * total ps29) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_10 : testFn score29 (19999 * 19 * total ps29) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_11 : testFn score29 (19999 * 19 * total ps29) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_12 : testFn score29 (19999 * 19 * total ps29) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_13 : testFn score29 (19999 * 19 * total ps29) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_14 : testFn score29 (19999 * 19 * total ps29) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_15 : testFn score29 (19999 * 19 * total ps29) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_16 : testFn score29 (19999 * 19 * total ps29) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_17 : testFn score29 (19999 * 19 * total ps29) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_18 : testFn score29 (19999 * 19 * total ps29) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_19 : testFn score29 (19999 * 19 * total ps29) 7297 109 = true := by
  decide +kernel

private theorem weights29 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7405) :
    100000 * partialSum w ps29 ≤ 19999 * (19 * w * total ps29) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps29 score29 (total ps29) score29_eq 1 384 w ws29_0 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 385 384 w ws29_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps29 score29 (total ps29) score29_eq 769 384 w ws29_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps29 score29 (total ps29) score29_eq 1153 384 w ws29_3 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 1537 384 w ws29_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps29 score29 (total ps29) score29_eq 1921 384 w ws29_5 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 2305 384 w ws29_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps29 score29 (total ps29) score29_eq 2689 384 w ws29_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps29 score29 (total ps29) score29_eq 3073 384 w ws29_8 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 3457 384 w ws29_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps29 score29 (total ps29) score29_eq 3841 384 w ws29_10 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 4225 384 w ws29_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps29 score29 (total ps29) score29_eq 4609 384 w ws29_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps29 score29 (total ps29) score29_eq 4993 384 w ws29_13 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 5377 384 w ws29_14 (by omega) (by omega)
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 6145
        · exact windowFn ps29 score29 (total ps29) score29_eq 5761 384 w ws29_15 (by omega) (by omega)
        · exact windowFn ps29 score29 (total ps29) score29_eq 6145 384 w ws29_16 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · exact windowFn ps29 score29 (total ps29) score29_eq 6529 384 w ws29_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps29 score29 (total ps29) score29_eq 6913 384 w ws29_18 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 7297 109 w ws29_19 (by omega) (by omega)

private theorem group29 {M : Nat} (hlo : 721 ≤ M) (hhi : M ≤ 725) : Target M := by
  have hpieces : checkPieces 715 17 ps29 = true := by decide +kernel
  refine assemble (W := 7405) (by decide) (by decide +kernel) hpieces ?_ ?_ weights29 ?_
  · omega
  · omega
  · decide +kernel

private def ps30 : Pieces :=
  [(853165, 853562, 40605),
  (1234873, 1235928, 11523),
  (506424, 506623, 22279),
  (1209418, 1209942, 64858),
  (1006407, 1006623, 65534),
  (633839, 634199, 19023),
  (822190, 822733, 5834),
  (827836, 828527, 19397),
  (626047, 626523, 48933),
  (614095, 614400, 52825),
  (352920, 353003, 152448),
  (803994, 804255, 54708),
  (816506, 816992, 49877),
  (628655, 629072, 22419),
  (505023, 505284, 59236),
  (511232, 511416, 48015),
  (488568, 488721, 60757),
  (996778, 997047, 38806),
  (132128, 132294, 126467),
  (66155, 67756, 15270),
  (616665, 617015, 45343),
  (1207663, 1208150, 34922),
  (845058, 845609, 28633),
  (489975, 490149, 57002),
  (418000, 418188, 49271),
  (843933, 844507, 10230),
  (83517, 84739, 13464),
  (1226402, 1227279, 18668),
  (994033, 994293, 48390),
  (990617, 990840, 66733),
  (93933, 94929, 22058),
  (1202625, 1203007, 34915),
  (34905, 37185, 3132),
  (90461, 91533, 27975)]

private def score30 (w : Nat) : Nat :=
  Nat.add (share w 853165 853562 40605) (Nat.add (share w 1234873 1235928 11523) (Nat.add (share w 506424 506623 22279) (Nat.add (share w 1209418 1209942 64858) (Nat.add (share w 1006407 1006623 65534) (Nat.add (share w 633839 634199 19023) (Nat.add (share w 822190 822733 5834) (Nat.add (share w 827836 828527 19397) (Nat.add (share w 626047 626523 48933) (Nat.add (share w 614095 614400 52825) (Nat.add (share w 352920 353003 152448) (Nat.add (share w 803994 804255 54708) (Nat.add (share w 816506 816992 49877) (Nat.add (share w 628655 629072 22419) (Nat.add (share w 505023 505284 59236) (Nat.add (share w 511232 511416 48015) (Nat.add (share w 488568 488721 60757) (Nat.add (share w 996778 997047 38806) (Nat.add (share w 132128 132294 126467) (Nat.add (share w 66155 67756 15270) (Nat.add (share w 616665 617015 45343) (Nat.add (share w 1207663 1208150 34922) (Nat.add (share w 845058 845609 28633) (Nat.add (share w 489975 490149 57002) (Nat.add (share w 418000 418188 49271) (Nat.add (share w 843933 844507 10230) (Nat.add (share w 83517 84739 13464) (Nat.add (share w 1226402 1227279 18668) (Nat.add (share w 994033 994293 48390) (Nat.add (share w 990617 990840 66733) (Nat.add (share w 93933 94929 22058) (Nat.add (share w 1202625 1203007 34915) (Nat.add (share w 34905 37185 3132) (Nat.add (share w 90461 91533 27975) (0))))))))))))))))))))))))))))))))))
private theorem score30_eq (w : Nat) : score30 w = partialSum w ps30 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_0 : testFn score30 (19999 * 19 * total ps30) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_1 : testFn score30 (19999 * 19 * total ps30) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_2 : testFn score30 (19999 * 19 * total ps30) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_3 : testFn score30 (19999 * 19 * total ps30) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_4 : testFn score30 (19999 * 19 * total ps30) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_5 : testFn score30 (19999 * 19 * total ps30) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_6 : testFn score30 (19999 * 19 * total ps30) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_7 : testFn score30 (19999 * 19 * total ps30) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_8 : testFn score30 (19999 * 19 * total ps30) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_9 : testFn score30 (19999 * 19 * total ps30) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_10 : testFn score30 (19999 * 19 * total ps30) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_11 : testFn score30 (19999 * 19 * total ps30) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_12 : testFn score30 (19999 * 19 * total ps30) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_13 : testFn score30 (19999 * 19 * total ps30) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_14 : testFn score30 (19999 * 19 * total ps30) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_15 : testFn score30 (19999 * 19 * total ps30) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_16 : testFn score30 (19999 * 19 * total ps30) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_17 : testFn score30 (19999 * 19 * total ps30) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_18 : testFn score30 (19999 * 19 * total ps30) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_19 : testFn score30 (19999 * 19 * total ps30) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_20 : testFn score30 (19999 * 19 * total ps30) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_21 : testFn score30 (19999 * 19 * total ps30) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_22 : testFn score30 (19999 * 19 * total ps30) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_23 : testFn score30 (19999 * 19 * total ps30) 8833 6 = true := by
  decide +kernel

private theorem weights30 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8838) :
    100000 * partialSum w ps30 ≤ 19999 * (19 * w * total ps30) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps30 score30 (total ps30) score30_eq 1 384 w ws30_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps30 score30 (total ps30) score30_eq 385 384 w ws30_1 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 769 384 w ws30_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps30 score30 (total ps30) score30_eq 1153 384 w ws30_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps30 score30 (total ps30) score30_eq 1537 384 w ws30_4 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 1921 384 w ws30_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps30 score30 (total ps30) score30_eq 2305 384 w ws30_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps30 score30 (total ps30) score30_eq 2689 384 w ws30_7 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 3073 384 w ws30_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps30 score30 (total ps30) score30_eq 3457 384 w ws30_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps30 score30 (total ps30) score30_eq 3841 384 w ws30_10 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 4225 384 w ws30_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps30 score30 (total ps30) score30_eq 4609 384 w ws30_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps30 score30 (total ps30) score30_eq 4993 384 w ws30_13 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 5377 384 w ws30_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps30 score30 (total ps30) score30_eq 5761 384 w ws30_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps30 score30 (total ps30) score30_eq 6145 384 w ws30_16 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 6529 384 w ws30_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps30 score30 (total ps30) score30_eq 6913 384 w ws30_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps30 score30 (total ps30) score30_eq 7297 384 w ws30_19 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 7681 384 w ws30_20 (by omega) (by omega)
      · by_cases hsplit : w < 8449
        · exact windowFn ps30 score30 (total ps30) score30_eq 8065 384 w ws30_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps30 score30 (total ps30) score30_eq 8449 384 w ws30_22 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 8833 6 w ws30_23 (by omega) (by omega)

private theorem group30 {M : Nat} (hlo : 726 ≤ M) (hhi : M ≤ 730) : Target M := by
  have hpieces : checkPieces 720 17 ps30 = true := by decide +kernel
  refine assemble (W := 8838) (by decide) (by decide +kernel) hpieces ?_ ?_ weights30 ?_
  · omega
  · omega
  · decide +kernel

private def ps31 : Pieces :=
  [(502937, 503200, 52337),
  (618422, 618801, 19555),
  (807611, 807934, 39972),
  (994766, 994997, 64454),
  (1214753, 1215383, 29588),
  (623485, 623956, 47340),
  (72596, 74046, 18400),
  (620097, 620508, 62406),
  (134665, 134775, 88553),
  (1221501, 1222270, 20460),
  (89837, 90915, 21642),
  (1223151, 1223956, 13845),
  (841561, 842176, 17960),
  (821124, 821689, 14437),
  (636358, 636678, 53718),
  (508423, 508641, 91315),
  (507079, 507264, 106165),
  (418562, 418741, 64329),
  (809895, 810163, 42213),
  (997465, 997761, 54017),
  (1216395, 1217059, 22040),
  (990681, 990903, 71216),
  (416281, 416485, 50829),
  (820016, 820508, 30298),
  (107079, 107784, 25689),
  (1202881, 1203266, 27958),
  (817746, 818250, 23646),
  (814367, 814812, 33973),
  (117423, 117906, 20248),
  (816642, 817059, 35088),
  (103630, 104410, 15460),
  (1199503, 1199818, 47447),
  (79492, 80794, 7711),
  (359770, 359875, 98012)]

private def score31 (w : Nat) : Nat :=
  Nat.add (share w 502937 503200 52337) (Nat.add (share w 618422 618801 19555) (Nat.add (share w 807611 807934 39972) (Nat.add (share w 994766 994997 64454) (Nat.add (share w 1214753 1215383 29588) (Nat.add (share w 623485 623956 47340) (Nat.add (share w 72596 74046 18400) (Nat.add (share w 620097 620508 62406) (Nat.add (share w 134665 134775 88553) (Nat.add (share w 1221501 1222270 20460) (Nat.add (share w 89837 90915 21642) (Nat.add (share w 1223151 1223956 13845) (Nat.add (share w 841561 842176 17960) (Nat.add (share w 821124 821689 14437) (Nat.add (share w 636358 636678 53718) (Nat.add (share w 508423 508641 91315) (Nat.add (share w 507079 507264 106165) (Nat.add (share w 418562 418741 64329) (Nat.add (share w 809895 810163 42213) (Nat.add (share w 997465 997761 54017) (Nat.add (share w 1216395 1217059 22040) (Nat.add (share w 990681 990903 71216) (Nat.add (share w 416281 416485 50829) (Nat.add (share w 820016 820508 30298) (Nat.add (share w 107079 107784 25689) (Nat.add (share w 1202881 1203266 27958) (Nat.add (share w 817746 818250 23646) (Nat.add (share w 814367 814812 33973) (Nat.add (share w 117423 117906 20248) (Nat.add (share w 816642 817059 35088) (Nat.add (share w 103630 104410 15460) (Nat.add (share w 1199503 1199818 47447) (Nat.add (share w 79492 80794 7711) (Nat.add (share w 359770 359875 98012) (0))))))))))))))))))))))))))))))))))
private theorem score31_eq (w : Nat) : score31 w = partialSum w ps31 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_0 : testFn score31 (19999 * 19 * total ps31) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_1 : testFn score31 (19999 * 19 * total ps31) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_2 : testFn score31 (19999 * 19 * total ps31) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_3 : testFn score31 (19999 * 19 * total ps31) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_4 : testFn score31 (19999 * 19 * total ps31) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_5 : testFn score31 (19999 * 19 * total ps31) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_6 : testFn score31 (19999 * 19 * total ps31) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_7 : testFn score31 (19999 * 19 * total ps31) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_8 : testFn score31 (19999 * 19 * total ps31) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_9 : testFn score31 (19999 * 19 * total ps31) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_10 : testFn score31 (19999 * 19 * total ps31) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_11 : testFn score31 (19999 * 19 * total ps31) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_12 : testFn score31 (19999 * 19 * total ps31) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_13 : testFn score31 (19999 * 19 * total ps31) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_14 : testFn score31 (19999 * 19 * total ps31) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_15 : testFn score31 (19999 * 19 * total ps31) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_16 : testFn score31 (19999 * 19 * total ps31) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_17 : testFn score31 (19999 * 19 * total ps31) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_18 : testFn score31 (19999 * 19 * total ps31) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_19 : testFn score31 (19999 * 19 * total ps31) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_20 : testFn score31 (19999 * 19 * total ps31) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_21 : testFn score31 (19999 * 19 * total ps31) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_22 : testFn score31 (19999 * 19 * total ps31) 8449 342 = true := by
  decide +kernel

private theorem weights31 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8790) :
    100000 * partialSum w ps31 ≤ 19999 * (19 * w * total ps31) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps31 score31 (total ps31) score31_eq 1 384 w ws31_0 (by omega) (by omega)
        · exact windowFn ps31 score31 (total ps31) score31_eq 385 384 w ws31_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps31 score31 (total ps31) score31_eq 769 384 w ws31_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps31 score31 (total ps31) score31_eq 1153 384 w ws31_3 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 1537 384 w ws31_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps31 score31 (total ps31) score31_eq 1921 384 w ws31_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps31 score31 (total ps31) score31_eq 2305 384 w ws31_6 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 2689 384 w ws31_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps31 score31 (total ps31) score31_eq 3073 384 w ws31_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps31 score31 (total ps31) score31_eq 3457 384 w ws31_9 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 3841 384 w ws31_10 (by omega) (by omega)
  · by_cases hsplit : w < 6529
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4609
        · exact windowFn ps31 score31 (total ps31) score31_eq 4225 384 w ws31_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps31 score31 (total ps31) score31_eq 4609 384 w ws31_12 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 4993 384 w ws31_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps31 score31 (total ps31) score31_eq 5377 384 w ws31_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps31 score31 (total ps31) score31_eq 5761 384 w ws31_15 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 6145 384 w ws31_16 (by omega) (by omega)
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · exact windowFn ps31 score31 (total ps31) score31_eq 6529 384 w ws31_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps31 score31 (total ps31) score31_eq 6913 384 w ws31_18 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 7297 384 w ws31_19 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · exact windowFn ps31 score31 (total ps31) score31_eq 7681 384 w ws31_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps31 score31 (total ps31) score31_eq 8065 384 w ws31_21 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 8449 342 w ws31_22 (by omega) (by omega)

private theorem group31 {M : Nat} (hlo : 731 ≤ M) (hhi : M ≤ 735) : Target M := by
  have hpieces : checkPieces 725 17 ps31 = true := by decide +kernel
  refine assemble (W := 8790) (by decide) (by decide +kernel) hpieces ?_ ?_ weights31 ?_
  · omega
  · omega
  · decide +kernel

private def ps32 : Pieces :=
  [(820070, 820613, 24622),
  (637970, 638264, 27721),
  (633742, 634051, 44262),
  (844914, 845460, 31061),
  (634559, 634903, 41976),
  (1002232, 1002514, 46336),
  (815613, 816077, 23053),
  (1007030, 1007235, 55697),
  (497489, 497774, 24737),
  (1216665, 1217330, 49949),
  (1208231, 1208723, 34856),
  (133742, 133871, 101508),
  (990744, 990965, 93790),
  (814520, 814888, 51750),
  (75523, 76901, 20298),
  (632011, 632393, 37059),
  (82373, 83603, 12781),
  (109770, 110413, 29239),
  (826790, 827453, 17927),
  (1003605, 1003865, 48959),
  (619289, 619682, 35857),
  (508366, 508582, 45866),
  (817871, 818312, 24693),
  (1004279, 1004527, 53794),
  (625180, 625664, 50122),
  (1214942, 1215573, 43339),
  (78948, 80252, 24445),
  (1206611, 1207070, 45116),
  (502229, 502504, 42767),
  (113194, 113764, 9881),
  (816710, 817193, 35519)]

private def score32 (w : Nat) : Nat :=
  Nat.add (share w 820070 820613 24622) (Nat.add (share w 637970 638264 27721) (Nat.add (share w 633742 634051 44262) (Nat.add (share w 844914 845460 31061) (Nat.add (share w 634559 634903 41976) (Nat.add (share w 1002232 1002514 46336) (Nat.add (share w 815613 816077 23053) (Nat.add (share w 1007030 1007235 55697) (Nat.add (share w 497489 497774 24737) (Nat.add (share w 1216665 1217330 49949) (Nat.add (share w 1208231 1208723 34856) (Nat.add (share w 133742 133871 101508) (Nat.add (share w 990744 990965 93790) (Nat.add (share w 814520 814888 51750) (Nat.add (share w 75523 76901 20298) (Nat.add (share w 632011 632393 37059) (Nat.add (share w 82373 83603 12781) (Nat.add (share w 109770 110413 29239) (Nat.add (share w 826790 827453 17927) (Nat.add (share w 1003605 1003865 48959) (Nat.add (share w 619289 619682 35857) (Nat.add (share w 508366 508582 45866) (Nat.add (share w 817871 818312 24693) (Nat.add (share w 1004279 1004527 53794) (Nat.add (share w 625180 625664 50122) (Nat.add (share w 1214942 1215573 43339) (Nat.add (share w 78948 80252 24445) (Nat.add (share w 1206611 1207070 45116) (Nat.add (share w 502229 502504 42767) (Nat.add (share w 113194 113764 9881) (Nat.add (share w 816710 817193 35519) (0)))))))))))))))))))))))))))))))
private theorem score32_eq (w : Nat) : score32 w = partialSum w ps32 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_0 : testFn score32 (19999 * 19 * total ps32) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_1 : testFn score32 (19999 * 19 * total ps32) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_2 : testFn score32 (19999 * 19 * total ps32) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_3 : testFn score32 (19999 * 19 * total ps32) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_4 : testFn score32 (19999 * 19 * total ps32) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_5 : testFn score32 (19999 * 19 * total ps32) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_6 : testFn score32 (19999 * 19 * total ps32) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_7 : testFn score32 (19999 * 19 * total ps32) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_8 : testFn score32 (19999 * 19 * total ps32) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_9 : testFn score32 (19999 * 19 * total ps32) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_10 : testFn score32 (19999 * 19 * total ps32) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_11 : testFn score32 (19999 * 19 * total ps32) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_12 : testFn score32 (19999 * 19 * total ps32) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_13 : testFn score32 (19999 * 19 * total ps32) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_14 : testFn score32 (19999 * 19 * total ps32) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_15 : testFn score32 (19999 * 19 * total ps32) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_16 : testFn score32 (19999 * 19 * total ps32) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_17 : testFn score32 (19999 * 19 * total ps32) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_18 : testFn score32 (19999 * 19 * total ps32) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_19 : testFn score32 (19999 * 19 * total ps32) 7297 246 = true := by
  decide +kernel

private theorem weights32 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7542) :
    100000 * partialSum w ps32 ≤ 19999 * (19 * w * total ps32) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps32 score32 (total ps32) score32_eq 1 384 w ws32_0 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 385 384 w ws32_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps32 score32 (total ps32) score32_eq 769 384 w ws32_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps32 score32 (total ps32) score32_eq 1153 384 w ws32_3 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 1537 384 w ws32_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps32 score32 (total ps32) score32_eq 1921 384 w ws32_5 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 2305 384 w ws32_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps32 score32 (total ps32) score32_eq 2689 384 w ws32_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps32 score32 (total ps32) score32_eq 3073 384 w ws32_8 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 3457 384 w ws32_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps32 score32 (total ps32) score32_eq 3841 384 w ws32_10 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 4225 384 w ws32_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps32 score32 (total ps32) score32_eq 4609 384 w ws32_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps32 score32 (total ps32) score32_eq 4993 384 w ws32_13 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 5377 384 w ws32_14 (by omega) (by omega)
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 6145
        · exact windowFn ps32 score32 (total ps32) score32_eq 5761 384 w ws32_15 (by omega) (by omega)
        · exact windowFn ps32 score32 (total ps32) score32_eq 6145 384 w ws32_16 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · exact windowFn ps32 score32 (total ps32) score32_eq 6529 384 w ws32_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps32 score32 (total ps32) score32_eq 6913 384 w ws32_18 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 7297 246 w ws32_19 (by omega) (by omega)

private theorem group32 {M : Nat} (hlo : 736 ≤ M) (hhi : M ≤ 740) : Target M := by
  have hpieces : checkPieces 730 17 ps32 = true := by decide +kernel
  refine assemble (W := 7542) (by decide) (by decide +kernel) hpieces ?_ ?_ weights32 ?_
  · omega
  · omega
  · decide +kernel

private def ps33 : Pieces :=
  [(504238, 504503, 54169),
  (848212, 848692, 37616),
  (637900, 638193, 56930),
  (1210176, 1210705, 36402),
  (494829, 495072, 67153),
  (1005614, 1005840, 73237),
  (1203509, 1203902, 26755),
  (361177, 361269, 60275),
  (1215222, 1215853, 50543),
  (850520, 850959, 41169),
  (817933, 818435, 31935),
  (990806, 991026, 65124),
  (1205236, 1205663, 16355),
  (829071, 829752, 5252),
  (500180, 500491, 14798),
  (852761, 853157, 45183),
  (88615, 89704, 32531),
  (1211893, 1212457, 31690),
  (507621, 507845, 43617),
  (841427, 842035, 17682),
  (1213509, 1214106, 13768),
  (71608, 73060, 14365),
  (95418, 96362, 22262),
  (631973, 632314, 34138),
  (502214, 502487, 36813),
  (102220, 103020, 28376),
  (633648, 634003, 55094),
  (627723, 628166, 35097),
  (819084, 819548, 19623),
  (1226843, 1227712, 6052),
  (813509, 813932, 15402),
  (626030, 626491, 38787),
  (994153, 994409, 18338),
  (492145, 492348, 45967),
  (615150, 615467, 42371)]

private def score33 (w : Nat) : Nat :=
  Nat.add (share w 504238 504503 54169) (Nat.add (share w 848212 848692 37616) (Nat.add (share w 637900 638193 56930) (Nat.add (share w 1210176 1210705 36402) (Nat.add (share w 494829 495072 67153) (Nat.add (share w 1005614 1005840 73237) (Nat.add (share w 1203509 1203902 26755) (Nat.add (share w 361177 361269 60275) (Nat.add (share w 1215222 1215853 50543) (Nat.add (share w 850520 850959 41169) (Nat.add (share w 817933 818435 31935) (Nat.add (share w 990806 991026 65124) (Nat.add (share w 1205236 1205663 16355) (Nat.add (share w 829071 829752 5252) (Nat.add (share w 500180 500491 14798) (Nat.add (share w 852761 853157 45183) (Nat.add (share w 88615 89704 32531) (Nat.add (share w 1211893 1212457 31690) (Nat.add (share w 507621 507845 43617) (Nat.add (share w 841427 842035 17682) (Nat.add (share w 1213509 1214106 13768) (Nat.add (share w 71608 73060 14365) (Nat.add (share w 95418 96362 22262) (Nat.add (share w 631973 632314 34138) (Nat.add (share w 502214 502487 36813) (Nat.add (share w 102220 103020 28376) (Nat.add (share w 633648 634003 55094) (Nat.add (share w 627723 628166 35097) (Nat.add (share w 819084 819548 19623) (Nat.add (share w 1226843 1227712 6052) (Nat.add (share w 813509 813932 15402) (Nat.add (share w 626030 626491 38787) (Nat.add (share w 994153 994409 18338) (Nat.add (share w 492145 492348 45967) (Nat.add (share w 615150 615467 42371) (0)))))))))))))))))))))))))))))))))))
private theorem score33_eq (w : Nat) : score33 w = partialSum w ps33 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_0 : testFn score33 (19999 * 19 * total ps33) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_1 : testFn score33 (19999 * 19 * total ps33) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_2 : testFn score33 (19999 * 19 * total ps33) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_3 : testFn score33 (19999 * 19 * total ps33) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_4 : testFn score33 (19999 * 19 * total ps33) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_5 : testFn score33 (19999 * 19 * total ps33) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_6 : testFn score33 (19999 * 19 * total ps33) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_7 : testFn score33 (19999 * 19 * total ps33) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_8 : testFn score33 (19999 * 19 * total ps33) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_9 : testFn score33 (19999 * 19 * total ps33) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_10 : testFn score33 (19999 * 19 * total ps33) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_11 : testFn score33 (19999 * 19 * total ps33) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_12 : testFn score33 (19999 * 19 * total ps33) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_13 : testFn score33 (19999 * 19 * total ps33) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_14 : testFn score33 (19999 * 19 * total ps33) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_15 : testFn score33 (19999 * 19 * total ps33) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_16 : testFn score33 (19999 * 19 * total ps33) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_17 : testFn score33 (19999 * 19 * total ps33) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_18 : testFn score33 (19999 * 19 * total ps33) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_19 : testFn score33 (19999 * 19 * total ps33) 7297 283 = true := by
  decide +kernel

private theorem weights33 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7579) :
    100000 * partialSum w ps33 ≤ 19999 * (19 * w * total ps33) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps33 score33 (total ps33) score33_eq 1 384 w ws33_0 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 385 384 w ws33_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps33 score33 (total ps33) score33_eq 769 384 w ws33_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps33 score33 (total ps33) score33_eq 1153 384 w ws33_3 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 1537 384 w ws33_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps33 score33 (total ps33) score33_eq 1921 384 w ws33_5 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 2305 384 w ws33_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps33 score33 (total ps33) score33_eq 2689 384 w ws33_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps33 score33 (total ps33) score33_eq 3073 384 w ws33_8 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 3457 384 w ws33_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps33 score33 (total ps33) score33_eq 3841 384 w ws33_10 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 4225 384 w ws33_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps33 score33 (total ps33) score33_eq 4609 384 w ws33_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps33 score33 (total ps33) score33_eq 4993 384 w ws33_13 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 5377 384 w ws33_14 (by omega) (by omega)
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 6145
        · exact windowFn ps33 score33 (total ps33) score33_eq 5761 384 w ws33_15 (by omega) (by omega)
        · exact windowFn ps33 score33 (total ps33) score33_eq 6145 384 w ws33_16 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · exact windowFn ps33 score33 (total ps33) score33_eq 6529 384 w ws33_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps33 score33 (total ps33) score33_eq 6913 384 w ws33_18 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 7297 283 w ws33_19 (by omega) (by omega)

private theorem group33 {M : Nat} (hlo : 741 ≤ M) (hhi : M ≤ 745) : Target M := by
  have hpieces : checkPieces 735 17 ps33 = true := by decide +kernel
  refine assemble (W := 7579) (by decide) (by decide +kernel) hpieces ?_ ?_ weights33 ?_
  · omega
  · omega
  · decide +kernel

private def ps34 : Pieces :=
  [(503557, 503804, 30990),
  (809194, 809539, 28658),
  (1227026, 1227892, 24581),
  (992871, 993065, 23948),
  (634456, 634746, 44151),
  (821367, 821925, 68326),
  (88016, 89111, 10616),
  (1202162, 1202524, 38814),
  (84638, 85804, 24919),
  (1208784, 1209281, 48283),
  (490241, 490414, 91933),
  (814744, 815186, 30426),
  (621868, 622299, 31969),
  (617705, 618065, 37067),
  (91395, 92418, 27615),
  (1213799, 1214397, 50185),
  (822456, 823034, 25400),
  (635313, 635587, 28301),
  (616886, 617231, 24305),
  (631935, 632276, 17805),
  (1203878, 1204275, 26839),
  (1000852, 1001151, 40233),
  (508253, 508468, 55102),
  (624345, 624822, 34749),
  (847007, 847507, 14515),
  (826894, 827524, 10486),
  (131935, 132101, 128627),
  (1002869, 1003136, 68479),
  (505569, 505778, 62984),
  (845865, 846386, 19182),
  (997516, 997807, 53507),
  (74503, 75884, 22498),
  (1001521, 1001810, 3116)]

private def score34 (w : Nat) : Nat :=
  Nat.add (share w 503557 503804 30990) (Nat.add (share w 809194 809539 28658) (Nat.add (share w 1227026 1227892 24581) (Nat.add (share w 992871 993065 23948) (Nat.add (share w 634456 634746 44151) (Nat.add (share w 821367 821925 68326) (Nat.add (share w 88016 89111 10616) (Nat.add (share w 1202162 1202524 38814) (Nat.add (share w 84638 85804 24919) (Nat.add (share w 1208784 1209281 48283) (Nat.add (share w 490241 490414 91933) (Nat.add (share w 814744 815186 30426) (Nat.add (share w 621868 622299 31969) (Nat.add (share w 617705 618065 37067) (Nat.add (share w 91395 92418 27615) (Nat.add (share w 1213799 1214397 50185) (Nat.add (share w 822456 823034 25400) (Nat.add (share w 635313 635587 28301) (Nat.add (share w 616886 617231 24305) (Nat.add (share w 631935 632276 17805) (Nat.add (share w 1203878 1204275 26839) (Nat.add (share w 1000852 1001151 40233) (Nat.add (share w 508253 508468 55102) (Nat.add (share w 624345 624822 34749) (Nat.add (share w 847007 847507 14515) (Nat.add (share w 826894 827524 10486) (Nat.add (share w 131935 132101 128627) (Nat.add (share w 1002869 1003136 68479) (Nat.add (share w 505569 505778 62984) (Nat.add (share w 845865 846386 19182) (Nat.add (share w 997516 997807 53507) (Nat.add (share w 74503 75884 22498) (Nat.add (share w 1001521 1001810 3116) (0)))))))))))))))))))))))))))))))))
private theorem score34_eq (w : Nat) : score34 w = partialSum w ps34 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_0 : testFn score34 (19999 * 19 * total ps34) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_1 : testFn score34 (19999 * 19 * total ps34) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_2 : testFn score34 (19999 * 19 * total ps34) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_3 : testFn score34 (19999 * 19 * total ps34) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_4 : testFn score34 (19999 * 19 * total ps34) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_5 : testFn score34 (19999 * 19 * total ps34) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_6 : testFn score34 (19999 * 19 * total ps34) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_7 : testFn score34 (19999 * 19 * total ps34) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_8 : testFn score34 (19999 * 19 * total ps34) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_9 : testFn score34 (19999 * 19 * total ps34) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_10 : testFn score34 (19999 * 19 * total ps34) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_11 : testFn score34 (19999 * 19 * total ps34) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_12 : testFn score34 (19999 * 19 * total ps34) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_13 : testFn score34 (19999 * 19 * total ps34) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_14 : testFn score34 (19999 * 19 * total ps34) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_15 : testFn score34 (19999 * 19 * total ps34) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_16 : testFn score34 (19999 * 19 * total ps34) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_17 : testFn score34 (19999 * 19 * total ps34) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_18 : testFn score34 (19999 * 19 * total ps34) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_19 : testFn score34 (19999 * 19 * total ps34) 7297 370 = true := by
  decide +kernel

private theorem weights34 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7666) :
    100000 * partialSum w ps34 ≤ 19999 * (19 * w * total ps34) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps34 score34 (total ps34) score34_eq 1 384 w ws34_0 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 385 384 w ws34_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps34 score34 (total ps34) score34_eq 769 384 w ws34_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps34 score34 (total ps34) score34_eq 1153 384 w ws34_3 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 1537 384 w ws34_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps34 score34 (total ps34) score34_eq 1921 384 w ws34_5 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 2305 384 w ws34_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps34 score34 (total ps34) score34_eq 2689 384 w ws34_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps34 score34 (total ps34) score34_eq 3073 384 w ws34_8 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 3457 384 w ws34_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps34 score34 (total ps34) score34_eq 3841 384 w ws34_10 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 4225 384 w ws34_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps34 score34 (total ps34) score34_eq 4609 384 w ws34_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps34 score34 (total ps34) score34_eq 4993 384 w ws34_13 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 5377 384 w ws34_14 (by omega) (by omega)
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 6145
        · exact windowFn ps34 score34 (total ps34) score34_eq 5761 384 w ws34_15 (by omega) (by omega)
        · exact windowFn ps34 score34 (total ps34) score34_eq 6145 384 w ws34_16 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · exact windowFn ps34 score34 (total ps34) score34_eq 6529 384 w ws34_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps34 score34 (total ps34) score34_eq 6913 384 w ws34_18 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 7297 370 w ws34_19 (by omega) (by omega)

private theorem group34 {M : Nat} (hlo : 746 ≤ M) (hhi : M ≤ 750) : Target M := by
  have hpieces : checkPieces 740 17 ps34 = true := by decide +kernel
  refine assemble (W := 7666) (by decide) (by decide +kernel) hpieces ?_ ?_ weights34 ?_
  · omega
  · omega
  · decide +kernel

end RunnerCertificate

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro M hlo hhi
  by_cases hsplit : M < 661
  · by_cases hsplit : M < 616
    · by_cases hsplit : M < 596
      · by_cases hsplit : M < 586
        · by_cases hsplit : M < 581
          · exact RunnerCertificate.group0 (by omega) (by omega)
          · exact RunnerCertificate.group1 (by omega) (by omega)
        · by_cases hsplit : M < 591
          · exact RunnerCertificate.group2 (by omega) (by omega)
          · exact RunnerCertificate.group3 (by omega) (by omega)
      · by_cases hsplit : M < 606
        · by_cases hsplit : M < 601
          · exact RunnerCertificate.group4 (by omega) (by omega)
          · exact RunnerCertificate.group5 (by omega) (by omega)
        · by_cases hsplit : M < 611
          · exact RunnerCertificate.group6 (by omega) (by omega)
          · exact RunnerCertificate.group7 (by omega) (by omega)
    · by_cases hsplit : M < 636
      · by_cases hsplit : M < 626
        · by_cases hsplit : M < 621
          · exact RunnerCertificate.group8 (by omega) (by omega)
          · exact RunnerCertificate.group9 (by omega) (by omega)
        · by_cases hsplit : M < 631
          · exact RunnerCertificate.group10 (by omega) (by omega)
          · exact RunnerCertificate.group11 (by omega) (by omega)
      · by_cases hsplit : M < 646
        · by_cases hsplit : M < 641
          · exact RunnerCertificate.group12 (by omega) (by omega)
          · exact RunnerCertificate.group13 (by omega) (by omega)
        · by_cases hsplit : M < 651
          · exact RunnerCertificate.group14 (by omega) (by omega)
          · by_cases hsplit : M < 656
            · exact RunnerCertificate.group15 (by omega) (by omega)
            · exact RunnerCertificate.group16 (by omega) (by omega)
  · by_cases hsplit : M < 706
    · by_cases hsplit : M < 681
      · by_cases hsplit : M < 671
        · by_cases hsplit : M < 666
          · exact RunnerCertificate.group17 (by omega) (by omega)
          · exact RunnerCertificate.group18 (by omega) (by omega)
        · by_cases hsplit : M < 676
          · exact RunnerCertificate.group19 (by omega) (by omega)
          · exact RunnerCertificate.group20 (by omega) (by omega)
      · by_cases hsplit : M < 691
        · by_cases hsplit : M < 686
          · exact RunnerCertificate.group21 (by omega) (by omega)
          · exact RunnerCertificate.group22 (by omega) (by omega)
        · by_cases hsplit : M < 696
          · exact RunnerCertificate.group23 (by omega) (by omega)
          · by_cases hsplit : M < 701
            · exact RunnerCertificate.group24 (by omega) (by omega)
            · exact RunnerCertificate.group25 (by omega) (by omega)
    · by_cases hsplit : M < 726
      · by_cases hsplit : M < 716
        · by_cases hsplit : M < 711
          · exact RunnerCertificate.group26 (by omega) (by omega)
          · exact RunnerCertificate.group27 (by omega) (by omega)
        · by_cases hsplit : M < 721
          · exact RunnerCertificate.group28 (by omega) (by omega)
          · exact RunnerCertificate.group29 (by omega) (by omega)
      · by_cases hsplit : M < 736
        · by_cases hsplit : M < 731
          · exact RunnerCertificate.group30 (by omega) (by omega)
          · exact RunnerCertificate.group31 (by omega) (by omega)
        · by_cases hsplit : M < 741
          · exact RunnerCertificate.group32 (by omega) (by omega)
          · by_cases hsplit : M < 746
            · exact RunnerCertificate.group33 (by omega) (by omega)
            · exact RunnerCertificate.group34 (by omega) (by omega)



