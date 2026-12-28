import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/397229 (@huurou, C版の有限検査による隣接範囲の証明).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/396630 (@huurou, 累積長による上界と数値証明書の検証).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/397042 (@huurou, 展開済みの区間和の検証).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379832 (@para1lel, 区間の安全性判定).
-- Credit: @Pampasgras (weighted union-bound reduction); @walterreade (split at M = 1051); @huurou (credited by the distributed stub).
-- Mが751から1023までの場合を56組に分け、各組で同じ重み付き区間を使う。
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
  [(504182, 504443, 20671),
  (1004193, 1004437, 35297),
  (621884, 622313, 22042),
  (502858, 503116, 41967),
  (1225535, 1226365, 17527),
  (508198, 508412, 76732),
  (1209109, 1209609, 29584),
  (636053, 636369, 47821),
  (104204, 104951, 37726),
  (846897, 847396, 20263),
  (1215679, 1216311, 42917),
  (1002188, 1002464, 33326),
  (632707, 633071, 70942),
  (1212394, 1212960, 49011),
  (87425, 88526, 26565),
  (507519, 507741, 34297),
  (851383, 851800, 44073),
  (499516, 499823, 51858),
  (84070, 85241, 25530),
  (817038, 817517, 29274),
  (620227, 620628, 29238),
  (842459, 843041, 33818),
  (1207410, 1207877, 33825),
  (823626, 824220, 8243),
  (818176, 818615, 24414),
  (633555, 633861, 39860),
  (100848, 101666, 15495),
  (497539, 497818, 32940),
  (845815, 846335, 16634),
  (625176, 625650, 23503),
  (492248, 492450, 83276),
  (821461, 821971, 26553),
  (134405, 134518, 131120)]

private def score0 (w : Nat) : Nat :=
  Nat.add (share w 504182 504443 20671) (Nat.add (share w 1004193 1004437 35297) (Nat.add (share w 621884 622313 22042) (Nat.add (share w 502858 503116 41967) (Nat.add (share w 1225535 1226365 17527) (Nat.add (share w 508198 508412 76732) (Nat.add (share w 1209109 1209609 29584) (Nat.add (share w 636053 636369 47821) (Nat.add (share w 104204 104951 37726) (Nat.add (share w 846897 847396 20263) (Nat.add (share w 1215679 1216311 42917) (Nat.add (share w 1002188 1002464 33326) (Nat.add (share w 632707 633071 70942) (Nat.add (share w 1212394 1212960 49011) (Nat.add (share w 87425 88526 26565) (Nat.add (share w 507519 507741 34297) (Nat.add (share w 851383 851800 44073) (Nat.add (share w 499516 499823 51858) (Nat.add (share w 84070 85241 25530) (Nat.add (share w 817038 817517 29274) (Nat.add (share w 620227 620628 29238) (Nat.add (share w 842459 843041 33818) (Nat.add (share w 1207410 1207877 33825) (Nat.add (share w 823626 824220 8243) (Nat.add (share w 818176 818615 24414) (Nat.add (share w 633555 633861 39860) (Nat.add (share w 100848 101666 15495) (Nat.add (share w 497539 497818 32940) (Nat.add (share w 845815 846335 16634) (Nat.add (share w 625176 625650 23503) (Nat.add (share w 492248 492450 83276) (Nat.add (share w 821461 821971 26553) (Nat.add (share w 134405 134518 131120) (0)))))))))))))))))))))))))))))))))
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
private theorem ws0_15 : testFn score0 (19999 * 19 * total ps0) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_16 : testFn score0 (19999 * 19 * total ps0) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_17 : testFn score0 (19999 * 19 * total ps0) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_18 : testFn score0 (19999 * 19 * total ps0) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_19 : testFn score0 (19999 * 19 * total ps0) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws0_20 : testFn score0 (19999 * 19 * total ps0) 7681 31 = true := by
  decide +kernel

private theorem weights0 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7711) :
    100000 * partialSum w ps0 ≤ 19999 * (19 * w * total ps0) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps0 score0 (total ps0) score0_eq 1 384 w ws0_0 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 385 384 w ws0_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps0 score0 (total ps0) score0_eq 769 384 w ws0_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps0 score0 (total ps0) score0_eq 1153 384 w ws0_3 (by omega) (by omega)
          · exact windowFn ps0 score0 (total ps0) score0_eq 1537 384 w ws0_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps0 score0 (total ps0) score0_eq 1921 384 w ws0_5 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 2305 384 w ws0_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps0 score0 (total ps0) score0_eq 2689 384 w ws0_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps0 score0 (total ps0) score0_eq 3073 384 w ws0_8 (by omega) (by omega)
          · exact windowFn ps0 score0 (total ps0) score0_eq 3457 384 w ws0_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps0 score0 (total ps0) score0_eq 3841 384 w ws0_10 (by omega) (by omega)
        · exact windowFn ps0 score0 (total ps0) score0_eq 4225 384 w ws0_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps0 score0 (total ps0) score0_eq 4609 384 w ws0_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps0 score0 (total ps0) score0_eq 4993 384 w ws0_13 (by omega) (by omega)
          · exact windowFn ps0 score0 (total ps0) score0_eq 5377 384 w ws0_14 (by omega) (by omega)
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps0 score0 (total ps0) score0_eq 5761 384 w ws0_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps0 score0 (total ps0) score0_eq 6145 384 w ws0_16 (by omega) (by omega)
          · exact windowFn ps0 score0 (total ps0) score0_eq 6529 384 w ws0_17 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · exact windowFn ps0 score0 (total ps0) score0_eq 6913 384 w ws0_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps0 score0 (total ps0) score0_eq 7297 384 w ws0_19 (by omega) (by omega)
          · exact windowFn ps0 score0 (total ps0) score0_eq 7681 31 w ws0_20 (by omega) (by omega)

private theorem group0 {M : Nat} (hlo : 751 ≤ M) (hhi : M ≤ 755) : Target M := by
  have hpieces : checkPieces 745 17 ps0 = true := by decide +kernel
  refine assemble (W := 7711) (by decide) (by decide +kernel) hpieces ?_ ?_ weights0 ?_
  · omega
  · omega
  · decide +kernel

private def ps1 : Pieces :=
  [(1215859, 1216491, 23603),
  (995603, 995841, 26017),
  (1227326, 1228186, 12501),
  (80176, 81420, 14863),
  (840176, 840796, 17422),
  (1202787, 1203157, 23539),
  (1212591, 1213157, 16874),
  (76843, 78157, 23955),
  (841266, 841864, 20981),
  (86843, 87948, 20703),
  (634305, 634644, 69651),
  (613749, 614035, 23551),
  (504154, 504414, 71922),
  (1006843, 1007045, 29739),
  (849044, 849501, 48601),
  (96843, 97739, 11104),
  (990987, 991204, 107596),
  (821508, 822061, 33329),
  (621900, 622328, 45285),
  (494283, 494513, 45686),
  (635149, 635476, 24644),
  (354504, 354600, 129085),
  (1214271, 1214871, 46492),
  (844590, 845128, 40888),
  (501503, 501795, 34386),
  (110176, 110794, 27845),
  (499520, 499824, 23753),
  (503509, 503754, 29427),
  (1209323, 1209824, 32283),
  (612886, 613157, 31220),
  (850176, 850613, 28751),
  (1204480, 1204884, 29710),
  (500176, 500482, 35208),
  (631824, 632199, 31195),
  (617013, 617355, 33048)]

private def score1 (w : Nat) : Nat :=
  Nat.add (share w 1215859 1216491 23603) (Nat.add (share w 995603 995841 26017) (Nat.add (share w 1227326 1228186 12501) (Nat.add (share w 80176 81420 14863) (Nat.add (share w 840176 840796 17422) (Nat.add (share w 1202787 1203157 23539) (Nat.add (share w 1212591 1213157 16874) (Nat.add (share w 76843 78157 23955) (Nat.add (share w 841266 841864 20981) (Nat.add (share w 86843 87948 20703) (Nat.add (share w 634305 634644 69651) (Nat.add (share w 613749 614035 23551) (Nat.add (share w 504154 504414 71922) (Nat.add (share w 1006843 1007045 29739) (Nat.add (share w 849044 849501 48601) (Nat.add (share w 96843 97739 11104) (Nat.add (share w 990987 991204 107596) (Nat.add (share w 821508 822061 33329) (Nat.add (share w 621900 622328 45285) (Nat.add (share w 494283 494513 45686) (Nat.add (share w 635149 635476 24644) (Nat.add (share w 354504 354600 129085) (Nat.add (share w 1214271 1214871 46492) (Nat.add (share w 844590 845128 40888) (Nat.add (share w 501503 501795 34386) (Nat.add (share w 110176 110794 27845) (Nat.add (share w 499520 499824 23753) (Nat.add (share w 503509 503754 29427) (Nat.add (share w 1209323 1209824 32283) (Nat.add (share w 612886 613157 31220) (Nat.add (share w 850176 850613 28751) (Nat.add (share w 1204480 1204884 29710) (Nat.add (share w 500176 500482 35208) (Nat.add (share w 631824 632199 31195) (Nat.add (share w 617013 617355 33048) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws1_15 : testFn score1 (19999 * 19 * total ps1) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_16 : testFn score1 (19999 * 19 * total ps1) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_17 : testFn score1 (19999 * 19 * total ps1) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_18 : testFn score1 (19999 * 19 * total ps1) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_19 : testFn score1 (19999 * 19 * total ps1) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws1_20 : testFn score1 (19999 * 19 * total ps1) 7681 84 = true := by
  decide +kernel

private theorem weights1 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7764) :
    100000 * partialSum w ps1 ≤ 19999 * (19 * w * total ps1) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps1 score1 (total ps1) score1_eq 1 384 w ws1_0 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 385 384 w ws1_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps1 score1 (total ps1) score1_eq 769 384 w ws1_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps1 score1 (total ps1) score1_eq 1153 384 w ws1_3 (by omega) (by omega)
          · exact windowFn ps1 score1 (total ps1) score1_eq 1537 384 w ws1_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps1 score1 (total ps1) score1_eq 1921 384 w ws1_5 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 2305 384 w ws1_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps1 score1 (total ps1) score1_eq 2689 384 w ws1_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps1 score1 (total ps1) score1_eq 3073 384 w ws1_8 (by omega) (by omega)
          · exact windowFn ps1 score1 (total ps1) score1_eq 3457 384 w ws1_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps1 score1 (total ps1) score1_eq 3841 384 w ws1_10 (by omega) (by omega)
        · exact windowFn ps1 score1 (total ps1) score1_eq 4225 384 w ws1_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps1 score1 (total ps1) score1_eq 4609 384 w ws1_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps1 score1 (total ps1) score1_eq 4993 384 w ws1_13 (by omega) (by omega)
          · exact windowFn ps1 score1 (total ps1) score1_eq 5377 384 w ws1_14 (by omega) (by omega)
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps1 score1 (total ps1) score1_eq 5761 384 w ws1_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps1 score1 (total ps1) score1_eq 6145 384 w ws1_16 (by omega) (by omega)
          · exact windowFn ps1 score1 (total ps1) score1_eq 6529 384 w ws1_17 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · exact windowFn ps1 score1 (total ps1) score1_eq 6913 384 w ws1_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps1 score1 (total ps1) score1_eq 7297 384 w ws1_19 (by omega) (by omega)
          · exact windowFn ps1 score1 (total ps1) score1_eq 7681 84 w ws1_20 (by omega) (by omega)

private theorem group1 {M : Nat} (hlo : 756 ≤ M) (hhi : M ≤ 760) : Target M := by
  have hpieces : checkPieces 750 17 ps1 = true := by decide +kernel
  refine assemble (W := 7764) (by decide) (by decide +kernel) hpieces ?_ ?_ weights1 ?_
  · omega
  · omega
  · decide +kernel

private def ps2 : Pieces :=
  [(1201470, 1201812, 24012),
  (613012, 613282, 58549),
  (830262, 830951, 25491),
  (818353, 818848, 35450),
  (622739, 623177, 43750),
  (633419, 633769, 69419),
  (815106, 815546, 21861),
  (816166, 816624, 11828),
  (1214457, 1215057, 50424),
  (1006797, 1006999, 32344),
  (132625, 132773, 100932),
  (842314, 842890, 17721),
  (821600, 822151, 29064),
  (1005466, 1005688, 91327),
  (1212882, 1213450, 14424),
  (502156, 502423, 72221),
  (498219, 498505, 15326),
  (615406, 615719, 39113),
  (991046, 991262, 43243),
  (624359, 624825, 7072),
  (619497, 619879, 27917),
  (89579, 90620, 27749),
  (613808, 614093, 44336),
  (508090, 508303, 42550),
  (102824, 103590, 27829),
  (86267, 87377, 22875),
  (490431, 490603, 66071),
  (1209639, 1210143, 44164),
  (499523, 499825, 65423),
  (1216124, 1216757, 28639),
  (92890, 93863, 16863),
  (99513, 100348, 9577),
  (845617, 846132, 45886)]

private def score2 (w : Nat) : Nat :=
  Nat.add (share w 1201470 1201812 24012) (Nat.add (share w 613012 613282 58549) (Nat.add (share w 830262 830951 25491) (Nat.add (share w 818353 818848 35450) (Nat.add (share w 622739 623177 43750) (Nat.add (share w 633419 633769 69419) (Nat.add (share w 815106 815546 21861) (Nat.add (share w 816166 816624 11828) (Nat.add (share w 1214457 1215057 50424) (Nat.add (share w 1006797 1006999 32344) (Nat.add (share w 132625 132773 100932) (Nat.add (share w 842314 842890 17721) (Nat.add (share w 821600 822151 29064) (Nat.add (share w 1005466 1005688 91327) (Nat.add (share w 1212882 1213450 14424) (Nat.add (share w 502156 502423 72221) (Nat.add (share w 498219 498505 15326) (Nat.add (share w 615406 615719 39113) (Nat.add (share w 991046 991262 43243) (Nat.add (share w 624359 624825 7072) (Nat.add (share w 619497 619879 27917) (Nat.add (share w 89579 90620 27749) (Nat.add (share w 613808 614093 44336) (Nat.add (share w 508090 508303 42550) (Nat.add (share w 102824 103590 27829) (Nat.add (share w 86267 87377 22875) (Nat.add (share w 490431 490603 66071) (Nat.add (share w 1209639 1210143 44164) (Nat.add (share w 499523 499825 65423) (Nat.add (share w 1216124 1216757 28639) (Nat.add (share w 92890 93863 16863) (Nat.add (share w 99513 100348 9577) (Nat.add (share w 845617 846132 45886) (0)))))))))))))))))))))))))))))))))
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
private theorem ws2_15 : testFn score2 (19999 * 19 * total ps2) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_16 : testFn score2 (19999 * 19 * total ps2) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_17 : testFn score2 (19999 * 19 * total ps2) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_18 : testFn score2 (19999 * 19 * total ps2) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_19 : testFn score2 (19999 * 19 * total ps2) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws2_20 : testFn score2 (19999 * 19 * total ps2) 7681 138 = true := by
  decide +kernel

private theorem weights2 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7818) :
    100000 * partialSum w ps2 ≤ 19999 * (19 * w * total ps2) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps2 score2 (total ps2) score2_eq 1 384 w ws2_0 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 385 384 w ws2_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps2 score2 (total ps2) score2_eq 769 384 w ws2_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps2 score2 (total ps2) score2_eq 1153 384 w ws2_3 (by omega) (by omega)
          · exact windowFn ps2 score2 (total ps2) score2_eq 1537 384 w ws2_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps2 score2 (total ps2) score2_eq 1921 384 w ws2_5 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 2305 384 w ws2_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps2 score2 (total ps2) score2_eq 2689 384 w ws2_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps2 score2 (total ps2) score2_eq 3073 384 w ws2_8 (by omega) (by omega)
          · exact windowFn ps2 score2 (total ps2) score2_eq 3457 384 w ws2_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps2 score2 (total ps2) score2_eq 3841 384 w ws2_10 (by omega) (by omega)
        · exact windowFn ps2 score2 (total ps2) score2_eq 4225 384 w ws2_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps2 score2 (total ps2) score2_eq 4609 384 w ws2_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps2 score2 (total ps2) score2_eq 4993 384 w ws2_13 (by omega) (by omega)
          · exact windowFn ps2 score2 (total ps2) score2_eq 5377 384 w ws2_14 (by omega) (by omega)
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps2 score2 (total ps2) score2_eq 5761 384 w ws2_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps2 score2 (total ps2) score2_eq 6145 384 w ws2_16 (by omega) (by omega)
          · exact windowFn ps2 score2 (total ps2) score2_eq 6529 384 w ws2_17 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · exact windowFn ps2 score2 (total ps2) score2_eq 6913 384 w ws2_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps2 score2 (total ps2) score2_eq 7297 384 w ws2_19 (by omega) (by omega)
          · exact windowFn ps2 score2 (total ps2) score2_eq 7681 138 w ws2_20 (by omega) (by omega)

private theorem group2 {M : Nat} (hlo : 761 ≤ M) (hhi : M ≤ 765) : Target M := by
  have hpieces : checkPieces 755 17 ps2 = true := by decide +kernel
  refine assemble (W := 7818) (by decide) (by decide +kernel) hpieces ?_ ?_ weights2 ?_
  · omega
  · omega
  · decide +kernel

private def ps3 : Pieces :=
  [(820584, 821114, 27534),
  (95568, 96479, 31601),
  (511313, 511487, 35795),
  (849911, 850345, 21680),
  (69253, 70706, 25459),
  (994342, 994592, 63813),
  (1217954, 1218618, 14091),
  (619525, 619906, 39913),
  (501484, 501772, 53543),
  (615505, 615817, 58081),
  (504099, 504357, 13037),
  (837887, 838539, 24878),
  (490493, 490665, 67584),
  (1225977, 1226800, 14128),
  (1216299, 1216932, 44036),
  (498876, 499170, 43185),
  (1008715, 1008885, 78335),
  (817354, 817829, 28850),
  (625174, 625636, 32487),
  (629269, 629674, 33936),
  (1209848, 1210353, 34611),
  (852147, 852543, 26251),
  (821691, 822195, 26985),
  (131753, 131918, 127450),
  (851028, 851443, 27923),
  (79121, 80371, 11182),
  (829203, 829879, 15518),
  (1006753, 1006953, 78322),
  (635822, 636134, 54279),
  (499526, 499826, 19109),
  (1208289, 1208762, 71170),
  (85700, 86814, 18170)]

private def score3 (w : Nat) : Nat :=
  Nat.add (share w 820584 821114 27534) (Nat.add (share w 95568 96479 31601) (Nat.add (share w 511313 511487 35795) (Nat.add (share w 849911 850345 21680) (Nat.add (share w 69253 70706 25459) (Nat.add (share w 994342 994592 63813) (Nat.add (share w 1217954 1218618 14091) (Nat.add (share w 619525 619906 39913) (Nat.add (share w 501484 501772 53543) (Nat.add (share w 615505 615817 58081) (Nat.add (share w 504099 504357 13037) (Nat.add (share w 837887 838539 24878) (Nat.add (share w 490493 490665 67584) (Nat.add (share w 1225977 1226800 14128) (Nat.add (share w 1216299 1216932 44036) (Nat.add (share w 498876 499170 43185) (Nat.add (share w 1008715 1008885 78335) (Nat.add (share w 817354 817829 28850) (Nat.add (share w 625174 625636 32487) (Nat.add (share w 629269 629674 33936) (Nat.add (share w 1209848 1210353 34611) (Nat.add (share w 852147 852543 26251) (Nat.add (share w 821691 822195 26985) (Nat.add (share w 131753 131918 127450) (Nat.add (share w 851028 851443 27923) (Nat.add (share w 79121 80371 11182) (Nat.add (share w 829203 829879 15518) (Nat.add (share w 1006753 1006953 78322) (Nat.add (share w 635822 636134 54279) (Nat.add (share w 499526 499826 19109) (Nat.add (share w 1208289 1208762 71170) (Nat.add (share w 85700 86814 18170) (0))))))))))))))))))))))))))))))))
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
private theorem ws3_15 : testFn score3 (19999 * 19 * total ps3) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_16 : testFn score3 (19999 * 19 * total ps3) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_17 : testFn score3 (19999 * 19 * total ps3) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_18 : testFn score3 (19999 * 19 * total ps3) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_19 : testFn score3 (19999 * 19 * total ps3) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws3_20 : testFn score3 (19999 * 19 * total ps3) 7681 74 = true := by
  decide +kernel

private theorem weights3 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7754) :
    100000 * partialSum w ps3 ≤ 19999 * (19 * w * total ps3) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps3 score3 (total ps3) score3_eq 1 384 w ws3_0 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 385 384 w ws3_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps3 score3 (total ps3) score3_eq 769 384 w ws3_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps3 score3 (total ps3) score3_eq 1153 384 w ws3_3 (by omega) (by omega)
          · exact windowFn ps3 score3 (total ps3) score3_eq 1537 384 w ws3_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps3 score3 (total ps3) score3_eq 1921 384 w ws3_5 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 2305 384 w ws3_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps3 score3 (total ps3) score3_eq 2689 384 w ws3_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps3 score3 (total ps3) score3_eq 3073 384 w ws3_8 (by omega) (by omega)
          · exact windowFn ps3 score3 (total ps3) score3_eq 3457 384 w ws3_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps3 score3 (total ps3) score3_eq 3841 384 w ws3_10 (by omega) (by omega)
        · exact windowFn ps3 score3 (total ps3) score3_eq 4225 384 w ws3_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps3 score3 (total ps3) score3_eq 4609 384 w ws3_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps3 score3 (total ps3) score3_eq 4993 384 w ws3_13 (by omega) (by omega)
          · exact windowFn ps3 score3 (total ps3) score3_eq 5377 384 w ws3_14 (by omega) (by omega)
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps3 score3 (total ps3) score3_eq 5761 384 w ws3_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps3 score3 (total ps3) score3_eq 6145 384 w ws3_16 (by omega) (by omega)
          · exact windowFn ps3 score3 (total ps3) score3_eq 6529 384 w ws3_17 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · exact windowFn ps3 score3 (total ps3) score3_eq 6913 384 w ws3_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps3 score3 (total ps3) score3_eq 7297 384 w ws3_19 (by omega) (by omega)
          · exact windowFn ps3 score3 (total ps3) score3_eq 7681 74 w ws3_20 (by omega) (by omega)

private theorem group3 {M : Nat} (hlo : 766 ≤ M) (hhi : M ≤ 770) : Target M := by
  have hpieces : checkPieces 760 17 ps3 = true := by decide +kernel
  refine assemble (W := 7754) (by decide) (by decide +kernel) hpieces ?_ ?_ weights3 ?_
  · omega
  · omega
  · decide +kernel

private def ps4 : Pieces :=
  [(858527, 858805, 19976),
  (1216558, 1217191, 18655),
  (848736, 849190, 42363),
  (1002776, 1003036, 33678),
  (506708, 506891, 27991),
  (1007343, 1007533, 65149),
  (627623, 628036, 39127),
  (1195682, 1195906, 74219),
  (991161, 991376, 77573),
  (998244, 998522, 74742),
  (713997, 714114, 113211),
  (78604, 79857, 23271),
  (836774, 837443, 14524),
  (504729, 504978, 47693),
  (621964, 622383, 25505),
  (832435, 833161, 27407),
  (510575, 510756, 63441),
  (111284, 111867, 27913),
  (625987, 626437, 46351),
  (1073453, 1073549, 108796),
  (1211708, 1212246, 27207),
  (1205297, 1205710, 31254),
  (821736, 822282, 22930),
  (816430, 816821, 41665),
  (609144, 609346, 36279),
  (81872, 83058, 14544),
  (1219759, 1220454, 41728),
  (65532, 67053, 11144),
  (1210156, 1210663, 23966),
  (630068, 630433, 29824),
  (807861, 808172, 53985),
  (134159, 134274, 135260),
  (98212, 99063, 10423),
  (509976, 510100, 87583),
  (72068, 73455, 8291)]

private def score4 (w : Nat) : Nat :=
  Nat.add (share w 858527 858805 19976) (Nat.add (share w 1216558 1217191 18655) (Nat.add (share w 848736 849190 42363) (Nat.add (share w 1002776 1003036 33678) (Nat.add (share w 506708 506891 27991) (Nat.add (share w 1007343 1007533 65149) (Nat.add (share w 627623 628036 39127) (Nat.add (share w 1195682 1195906 74219) (Nat.add (share w 991161 991376 77573) (Nat.add (share w 998244 998522 74742) (Nat.add (share w 713997 714114 113211) (Nat.add (share w 78604 79857 23271) (Nat.add (share w 836774 837443 14524) (Nat.add (share w 504729 504978 47693) (Nat.add (share w 621964 622383 25505) (Nat.add (share w 832435 833161 27407) (Nat.add (share w 510575 510756 63441) (Nat.add (share w 111284 111867 27913) (Nat.add (share w 625987 626437 46351) (Nat.add (share w 1073453 1073549 108796) (Nat.add (share w 1211708 1212246 27207) (Nat.add (share w 1205297 1205710 31254) (Nat.add (share w 821736 822282 22930) (Nat.add (share w 816430 816821 41665) (Nat.add (share w 609144 609346 36279) (Nat.add (share w 81872 83058 14544) (Nat.add (share w 1219759 1220454 41728) (Nat.add (share w 65532 67053 11144) (Nat.add (share w 1210156 1210663 23966) (Nat.add (share w 630068 630433 29824) (Nat.add (share w 807861 808172 53985) (Nat.add (share w 134159 134274 135260) (Nat.add (share w 98212 99063 10423) (Nat.add (share w 509976 510100 87583) (Nat.add (share w 72068 73455 8291) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws4_15 : testFn score4 (19999 * 19 * total ps4) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_16 : testFn score4 (19999 * 19 * total ps4) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_17 : testFn score4 (19999 * 19 * total ps4) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_18 : testFn score4 (19999 * 19 * total ps4) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_19 : testFn score4 (19999 * 19 * total ps4) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_20 : testFn score4 (19999 * 19 * total ps4) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_21 : testFn score4 (19999 * 19 * total ps4) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_22 : testFn score4 (19999 * 19 * total ps4) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_23 : testFn score4 (19999 * 19 * total ps4) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws4_24 : testFn score4 (19999 * 19 * total ps4) 9217 283 = true := by
  decide +kernel

private theorem weights4 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9499) :
    100000 * partialSum w ps4 ≤ 19999 * (19 * w * total ps4) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps4 score4 (total ps4) score4_eq 1 384 w ws4_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps4 score4 (total ps4) score4_eq 385 384 w ws4_1 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 769 384 w ws4_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps4 score4 (total ps4) score4_eq 1153 384 w ws4_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps4 score4 (total ps4) score4_eq 1537 384 w ws4_4 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 1921 384 w ws4_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps4 score4 (total ps4) score4_eq 2305 384 w ws4_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps4 score4 (total ps4) score4_eq 2689 384 w ws4_7 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 3073 384 w ws4_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps4 score4 (total ps4) score4_eq 3457 384 w ws4_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps4 score4 (total ps4) score4_eq 3841 384 w ws4_10 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 4225 384 w ws4_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps4 score4 (total ps4) score4_eq 4609 384 w ws4_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps4 score4 (total ps4) score4_eq 4993 384 w ws4_13 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 5377 384 w ws4_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps4 score4 (total ps4) score4_eq 5761 384 w ws4_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps4 score4 (total ps4) score4_eq 6145 384 w ws4_16 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 6529 384 w ws4_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps4 score4 (total ps4) score4_eq 6913 384 w ws4_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps4 score4 (total ps4) score4_eq 7297 384 w ws4_19 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 7681 384 w ws4_20 (by omega) (by omega)
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps4 score4 (total ps4) score4_eq 8065 384 w ws4_21 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 8449 384 w ws4_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps4 score4 (total ps4) score4_eq 8833 384 w ws4_23 (by omega) (by omega)
          · exact windowFn ps4 score4 (total ps4) score4_eq 9217 283 w ws4_24 (by omega) (by omega)

private theorem group4 {M : Nat} (hlo : 771 ≤ M) (hhi : M ≤ 775) : Target M := by
  have hpieces : checkPieces 765 17 ps4 = true := by decide +kernel
  refine assemble (W := 9499) (by decide) (by decide +kernel) hpieces ?_ ?_ weights4 ?_
  · omega
  · omega
  · decide +kernel

private def ps5 : Pieces :=
  [(497617, 497889, 39510),
  (810117, 810464, 16164),
  (1009226, 1009386, 113421),
  (501464, 501749, 68681),
  (91080, 92071, 29003),
  (994414, 994662, 45825),
  (631648, 632015, 69870),
  (1205639, 1206055, 20868),
  (849717, 850150, 24530),
  (87834, 88891, 5325),
  (1213544, 1214114, 22362),
  (846475, 846966, 51581),
  (637299, 637587, 59426),
  (617216, 617552, 52767),
  (71600, 72987, 4278),
  (94327, 95252, 21423),
  (820779, 821257, 28532),
  (81340, 82529, 11646),
  (991217, 991432, 77729),
  (818639, 819130, 44460),
  (504046, 504301, 84259),
  (1208819, 1209297, 29879),
  (1212000, 1212540, 44343),
  (133288, 133420, 100706),
  (1215181, 1215782, 26537),
  (833504, 834227, 11498),
  (621187, 621591, 53560),
  (813306, 813707, 36564),
  (1210359, 1210868, 32504),
  (620397, 620787, 37360),
  (84587, 85710, 23182)]

private def score5 (w : Nat) : Nat :=
  Nat.add (share w 497617 497889 39510) (Nat.add (share w 810117 810464 16164) (Nat.add (share w 1009226 1009386 113421) (Nat.add (share w 501464 501749 68681) (Nat.add (share w 91080 92071 29003) (Nat.add (share w 994414 994662 45825) (Nat.add (share w 631648 632015 69870) (Nat.add (share w 1205639 1206055 20868) (Nat.add (share w 849717 850150 24530) (Nat.add (share w 87834 88891 5325) (Nat.add (share w 1213544 1214114 22362) (Nat.add (share w 846475 846966 51581) (Nat.add (share w 637299 637587 59426) (Nat.add (share w 617216 617552 52767) (Nat.add (share w 71600 72987 4278) (Nat.add (share w 94327 95252 21423) (Nat.add (share w 820779 821257 28532) (Nat.add (share w 81340 82529 11646) (Nat.add (share w 991217 991432 77729) (Nat.add (share w 818639 819130 44460) (Nat.add (share w 504046 504301 84259) (Nat.add (share w 1208819 1209297 29879) (Nat.add (share w 1212000 1212540 44343) (Nat.add (share w 133288 133420 100706) (Nat.add (share w 1215181 1215782 26537) (Nat.add (share w 833504 834227 11498) (Nat.add (share w 621187 621591 53560) (Nat.add (share w 813306 813707 36564) (Nat.add (share w 1210359 1210868 32504) (Nat.add (share w 620397 620787 37360) (Nat.add (share w 84587 85710 23182) (0)))))))))))))))))))))))))))))))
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
private theorem ws5_16 : testFn score5 (19999 * 19 * total ps5) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_17 : testFn score5 (19999 * 19 * total ps5) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_18 : testFn score5 (19999 * 19 * total ps5) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_19 : testFn score5 (19999 * 19 * total ps5) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws5_20 : testFn score5 (19999 * 19 * total ps5) 7681 225 = true := by
  decide +kernel

private theorem weights5 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 7905) :
    100000 * partialSum w ps5 ≤ 19999 * (19 * w * total ps5) := by
  by_cases hsplit : w < 3841
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps5 score5 (total ps5) score5_eq 1 384 w ws5_0 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 385 384 w ws5_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps5 score5 (total ps5) score5_eq 769 384 w ws5_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps5 score5 (total ps5) score5_eq 1153 384 w ws5_3 (by omega) (by omega)
          · exact windowFn ps5 score5 (total ps5) score5_eq 1537 384 w ws5_4 (by omega) (by omega)
    · by_cases hsplit : w < 2689
      · by_cases hsplit : w < 2305
        · exact windowFn ps5 score5 (total ps5) score5_eq 1921 384 w ws5_5 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 2305 384 w ws5_6 (by omega) (by omega)
      · by_cases hsplit : w < 3073
        · exact windowFn ps5 score5 (total ps5) score5_eq 2689 384 w ws5_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps5 score5 (total ps5) score5_eq 3073 384 w ws5_8 (by omega) (by omega)
          · exact windowFn ps5 score5 (total ps5) score5_eq 3457 384 w ws5_9 (by omega) (by omega)
  · by_cases hsplit : w < 5761
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 4225
        · exact windowFn ps5 score5 (total ps5) score5_eq 3841 384 w ws5_10 (by omega) (by omega)
        · exact windowFn ps5 score5 (total ps5) score5_eq 4225 384 w ws5_11 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · exact windowFn ps5 score5 (total ps5) score5_eq 4609 384 w ws5_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps5 score5 (total ps5) score5_eq 4993 384 w ws5_13 (by omega) (by omega)
          · exact windowFn ps5 score5 (total ps5) score5_eq 5377 384 w ws5_14 (by omega) (by omega)
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps5 score5 (total ps5) score5_eq 5761 384 w ws5_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps5 score5 (total ps5) score5_eq 6145 384 w ws5_16 (by omega) (by omega)
          · exact windowFn ps5 score5 (total ps5) score5_eq 6529 384 w ws5_17 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · exact windowFn ps5 score5 (total ps5) score5_eq 6913 384 w ws5_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps5 score5 (total ps5) score5_eq 7297 384 w ws5_19 (by omega) (by omega)
          · exact windowFn ps5 score5 (total ps5) score5_eq 7681 225 w ws5_20 (by omega) (by omega)

private theorem group5 {M : Nat} (hlo : 776 ≤ M) (hhi : M ≤ 780) : Target M := by
  have hpieces : checkPieces 770 17 ps5 = true := by decide +kernel
  refine assemble (W := 7905) (by decide) (by decide +kernel) hpieces ?_ ?_ weights5 ?_
  · omega
  · omega
  · decide +kernel

private def ps6 : Pieces :=
  [(135654, 135737, 77520),
  (808152, 808464, 27801),
  (622796, 623224, 26532),
  (1210660, 1211170, 31354),
  (1069330, 1069418, 58367),
  (510439, 510619, 25251),
  (487509, 487635, 128523),
  (845332, 845840, 38308),
  (1007248, 1007437, 103978),
  (1234344, 1235314, 17966),
  (109848, 110453, 22015),
  (416836, 417027, 47651),
  (497002, 497263, 39817),
  (93719, 94650, 15921),
  (616475, 616797, 47683),
  (819787, 820293, 54735),
  (87267, 88329, 27939),
  (834577, 835276, 20301),
  (90493, 91489, 17845),
  (809269, 809507, 37507),
  (999533, 999830, 92642),
  (1213820, 1214392, 28939),
  (621995, 622410, 40984),
  (629990, 630378, 31376),
  (823995, 824572, 16520),
  (495091, 495326, 62836),
  (1209028, 1209507, 28916),
  (1207499, 1207948, 48764),
  (1199534, 1199830, 48257),
  (637235, 637523, 43290),
  (495720, 495964, 27821),
  (631613, 631944, 34092),
  (803965, 804206, 47803),
  (67912, 69365, 16802)]

private def score6 (w : Nat) : Nat :=
  Nat.add (share w 135654 135737 77520) (Nat.add (share w 808152 808464 27801) (Nat.add (share w 622796 623224 26532) (Nat.add (share w 1210660 1211170 31354) (Nat.add (share w 1069330 1069418 58367) (Nat.add (share w 510439 510619 25251) (Nat.add (share w 487509 487635 128523) (Nat.add (share w 845332 845840 38308) (Nat.add (share w 1007248 1007437 103978) (Nat.add (share w 1234344 1235314 17966) (Nat.add (share w 109848 110453 22015) (Nat.add (share w 416836 417027 47651) (Nat.add (share w 497002 497263 39817) (Nat.add (share w 93719 94650 15921) (Nat.add (share w 616475 616797 47683) (Nat.add (share w 819787 820293 54735) (Nat.add (share w 87267 88329 27939) (Nat.add (share w 834577 835276 20301) (Nat.add (share w 90493 91489 17845) (Nat.add (share w 809269 809507 37507) (Nat.add (share w 999533 999830 92642) (Nat.add (share w 1213820 1214392 28939) (Nat.add (share w 621995 622410 40984) (Nat.add (share w 629990 630378 31376) (Nat.add (share w 823995 824572 16520) (Nat.add (share w 495091 495326 62836) (Nat.add (share w 1209028 1209507 28916) (Nat.add (share w 1207499 1207948 48764) (Nat.add (share w 1199534 1199830 48257) (Nat.add (share w 637235 637523 43290) (Nat.add (share w 495720 495964 27821) (Nat.add (share w 631613 631944 34092) (Nat.add (share w 803965 804206 47803) (Nat.add (share w 67912 69365 16802) (0))))))))))))))))))))))))))))))))))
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
private theorem ws6_16 : testFn score6 (19999 * 19 * total ps6) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_17 : testFn score6 (19999 * 19 * total ps6) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_18 : testFn score6 (19999 * 19 * total ps6) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_19 : testFn score6 (19999 * 19 * total ps6) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_20 : testFn score6 (19999 * 19 * total ps6) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_21 : testFn score6 (19999 * 19 * total ps6) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws6_22 : testFn score6 (19999 * 19 * total ps6) 8449 367 = true := by
  decide +kernel

private theorem weights6 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8815) :
    100000 * partialSum w ps6 ≤ 19999 * (19 * w * total ps6) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps6 score6 (total ps6) score6_eq 1 384 w ws6_0 (by omega) (by omega)
        · exact windowFn ps6 score6 (total ps6) score6_eq 385 384 w ws6_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps6 score6 (total ps6) score6_eq 769 384 w ws6_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps6 score6 (total ps6) score6_eq 1153 384 w ws6_3 (by omega) (by omega)
          · exact windowFn ps6 score6 (total ps6) score6_eq 1537 384 w ws6_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps6 score6 (total ps6) score6_eq 1921 384 w ws6_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps6 score6 (total ps6) score6_eq 2305 384 w ws6_6 (by omega) (by omega)
          · exact windowFn ps6 score6 (total ps6) score6_eq 2689 384 w ws6_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps6 score6 (total ps6) score6_eq 3073 384 w ws6_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps6 score6 (total ps6) score6_eq 3457 384 w ws6_9 (by omega) (by omega)
          · exact windowFn ps6 score6 (total ps6) score6_eq 3841 384 w ws6_10 (by omega) (by omega)
  · by_cases hsplit : w < 6529
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4609
        · exact windowFn ps6 score6 (total ps6) score6_eq 4225 384 w ws6_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps6 score6 (total ps6) score6_eq 4609 384 w ws6_12 (by omega) (by omega)
          · exact windowFn ps6 score6 (total ps6) score6_eq 4993 384 w ws6_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps6 score6 (total ps6) score6_eq 5377 384 w ws6_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps6 score6 (total ps6) score6_eq 5761 384 w ws6_15 (by omega) (by omega)
          · exact windowFn ps6 score6 (total ps6) score6_eq 6145 384 w ws6_16 (by omega) (by omega)
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · exact windowFn ps6 score6 (total ps6) score6_eq 6529 384 w ws6_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps6 score6 (total ps6) score6_eq 6913 384 w ws6_18 (by omega) (by omega)
          · exact windowFn ps6 score6 (total ps6) score6_eq 7297 384 w ws6_19 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · exact windowFn ps6 score6 (total ps6) score6_eq 7681 384 w ws6_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps6 score6 (total ps6) score6_eq 8065 384 w ws6_21 (by omega) (by omega)
          · exact windowFn ps6 score6 (total ps6) score6_eq 8449 367 w ws6_22 (by omega) (by omega)

private theorem group6 {M : Nat} (hlo : 781 ≤ M) (hhi : M ≤ 785) : Target M := by
  have hpieces : checkPieces 775 17 ps6 = true := by decide +kernel
  refine assemble (W := 8815) (by decide) (by decide +kernel) hpieces ?_ ?_ weights6 ?_
  · omega
  · omega
  · decide +kernel

private def ps7 : Pieces :=
  [(498275, 498552, 18303),
  (1072965, 1073066, 54302),
  (823030, 823549, 19353),
  (616518, 616839, 46904),
  (996383, 996626, 26887),
  (998277, 998551, 20203),
  (414739, 414902, 58231),
  (1214002, 1214574, 21715),
  (615744, 616051, 49024),
  (417898, 418073, 68348),
  (511024, 511197, 54328),
  (1223436, 1224190, 32720),
  (505284, 505487, 36336),
  (712192, 712300, 164142),
  (1206196, 1206617, 47590),
  (807327, 807523, 34932),
  (815657, 816092, 27909),
  (844159, 844683, 17616),
  (625967, 626408, 26962),
  (89913, 90915, 18921),
  (57861, 59508, 20474),
  (93118, 94055, 15253),
  (1004005, 1004242, 50570),
  (506579, 506761, 65188),
  (627570, 627975, 29664),
  (1203055, 1203416, 25355),
  (1005916, 1006123, 28018),
  (811487, 811852, 68553),
  (80297, 81492, 12876),
  (131579, 131744, 101519),
  (67477, 68930, 12141),
  (855938, 856257, 45787),
  (845239, 845746, 19863),
  (500806, 501095, 59911),
  (834568, 835261, 17374),
  (994485, 994730, 67273),
  (610997, 611227, 92691)]

private def score7 (w : Nat) : Nat :=
  Nat.add (share w 498275 498552 18303) (Nat.add (share w 1072965 1073066 54302) (Nat.add (share w 823030 823549 19353) (Nat.add (share w 616518 616839 46904) (Nat.add (share w 996383 996626 26887) (Nat.add (share w 998277 998551 20203) (Nat.add (share w 414739 414902 58231) (Nat.add (share w 1214002 1214574 21715) (Nat.add (share w 615744 616051 49024) (Nat.add (share w 417898 418073 68348) (Nat.add (share w 511024 511197 54328) (Nat.add (share w 1223436 1224190 32720) (Nat.add (share w 505284 505487 36336) (Nat.add (share w 712192 712300 164142) (Nat.add (share w 1206196 1206617 47590) (Nat.add (share w 807327 807523 34932) (Nat.add (share w 815657 816092 27909) (Nat.add (share w 844159 844683 17616) (Nat.add (share w 625967 626408 26962) (Nat.add (share w 89913 90915 18921) (Nat.add (share w 57861 59508 20474) (Nat.add (share w 93118 94055 15253) (Nat.add (share w 1004005 1004242 50570) (Nat.add (share w 506579 506761 65188) (Nat.add (share w 627570 627975 29664) (Nat.add (share w 1203055 1203416 25355) (Nat.add (share w 1005916 1006123 28018) (Nat.add (share w 811487 811852 68553) (Nat.add (share w 80297 81492 12876) (Nat.add (share w 131579 131744 101519) (Nat.add (share w 67477 68930 12141) (Nat.add (share w 855938 856257 45787) (Nat.add (share w 845239 845746 19863) (Nat.add (share w 500806 501095 59911) (Nat.add (share w 834568 835261 17374) (Nat.add (share w 994485 994730 67273) (Nat.add (share w 610997 611227 92691) (0)))))))))))))))))))))))))))))))))))))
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
private theorem ws7_15 : testFn score7 (19999 * 19 * total ps7) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_16 : testFn score7 (19999 * 19 * total ps7) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_17 : testFn score7 (19999 * 19 * total ps7) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_18 : testFn score7 (19999 * 19 * total ps7) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_19 : testFn score7 (19999 * 19 * total ps7) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_20 : testFn score7 (19999 * 19 * total ps7) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_21 : testFn score7 (19999 * 19 * total ps7) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_22 : testFn score7 (19999 * 19 * total ps7) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_23 : testFn score7 (19999 * 19 * total ps7) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_24 : testFn score7 (19999 * 19 * total ps7) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws7_25 : testFn score7 (19999 * 19 * total ps7) 9601 78 = true := by
  decide +kernel

private theorem weights7 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9678) :
    100000 * partialSum w ps7 ≤ 19999 * (19 * w * total ps7) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps7 score7 (total ps7) score7_eq 1 384 w ws7_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps7 score7 (total ps7) score7_eq 385 384 w ws7_1 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 769 384 w ws7_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps7 score7 (total ps7) score7_eq 1153 384 w ws7_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps7 score7 (total ps7) score7_eq 1537 384 w ws7_4 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 1921 384 w ws7_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps7 score7 (total ps7) score7_eq 2305 384 w ws7_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps7 score7 (total ps7) score7_eq 2689 384 w ws7_7 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 3073 384 w ws7_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps7 score7 (total ps7) score7_eq 3457 384 w ws7_9 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 3841 384 w ws7_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps7 score7 (total ps7) score7_eq 4225 384 w ws7_11 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 4609 384 w ws7_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps7 score7 (total ps7) score7_eq 4993 384 w ws7_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps7 score7 (total ps7) score7_eq 5377 384 w ws7_14 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 5761 384 w ws7_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps7 score7 (total ps7) score7_eq 6145 384 w ws7_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps7 score7 (total ps7) score7_eq 6529 384 w ws7_17 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 6913 384 w ws7_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps7 score7 (total ps7) score7_eq 7297 384 w ws7_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps7 score7 (total ps7) score7_eq 7681 384 w ws7_20 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 8065 384 w ws7_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps7 score7 (total ps7) score7_eq 8449 384 w ws7_22 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 8833 384 w ws7_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps7 score7 (total ps7) score7_eq 9217 384 w ws7_24 (by omega) (by omega)
          · exact windowFn ps7 score7 (total ps7) score7_eq 9601 78 w ws7_25 (by omega) (by omega)

private theorem group7 {M : Nat} (hlo : 786 ≤ M) (hhi : M ≤ 790) : Target M := by
  have hpieces : checkPieces 780 17 ps7 = true := by decide +kernel
  refine assemble (W := 9678) (by decide) (by decide +kernel) hpieces ?_ ?_ weights7 ?_
  · omega
  · omega
  · decide +kernel

private def ps8 : Pieces :=
  [(846224, 846710, 27903),
  (810553, 810901, 17285),
  (637858, 638133, 39832),
  (67047, 68499, 20437),
  (622040, 622450, 31689),
  (625962, 626401, 23823),
  (417889, 418062, 70750),
  (510307, 510486, 77790),
  (416835, 417024, 41049),
  (998288, 998560, 69735),
  (848325, 848774, 16717),
  (992674, 992853, 42265),
  (1209540, 1210023, 41843),
  (814772, 815119, 49667),
  (507138, 507353, 77711),
  (1212665, 1213208, 42473),
  (1225165, 1225947, 13485),
  (1208030, 1208483, 37910),
  (89340, 90347, 30993),
  (492637, 492835, 65654),
  (809540, 809870, 42372),
  (499541, 499832, 45335),
  (849405, 849835, 32171),
  (822040, 822577, 38568),
  (635492, 635800, 49126),
  (1003980, 1004215, 69935),
  (813682, 814081, 17936),
  (632315, 632667, 56025),
  (1214272, 1214845, 35093),
  (86155, 87226, 29325),
  (73417, 74742, 5818),
  (613432, 613700, 24415),
  (631513, 631875, 37722)]

private def score8 (w : Nat) : Nat :=
  Nat.add (share w 846224 846710 27903) (Nat.add (share w 810553 810901 17285) (Nat.add (share w 637858 638133 39832) (Nat.add (share w 67047 68499 20437) (Nat.add (share w 622040 622450 31689) (Nat.add (share w 625962 626401 23823) (Nat.add (share w 417889 418062 70750) (Nat.add (share w 510307 510486 77790) (Nat.add (share w 416835 417024 41049) (Nat.add (share w 998288 998560 69735) (Nat.add (share w 848325 848774 16717) (Nat.add (share w 992674 992853 42265) (Nat.add (share w 1209540 1210023 41843) (Nat.add (share w 814772 815119 49667) (Nat.add (share w 507138 507353 77711) (Nat.add (share w 1212665 1213208 42473) (Nat.add (share w 1225165 1225947 13485) (Nat.add (share w 1208030 1208483 37910) (Nat.add (share w 89340 90347 30993) (Nat.add (share w 492637 492835 65654) (Nat.add (share w 809540 809870 42372) (Nat.add (share w 499541 499832 45335) (Nat.add (share w 849405 849835 32171) (Nat.add (share w 822040 822577 38568) (Nat.add (share w 635492 635800 49126) (Nat.add (share w 1003980 1004215 69935) (Nat.add (share w 813682 814081 17936) (Nat.add (share w 632315 632667 56025) (Nat.add (share w 1214272 1214845 35093) (Nat.add (share w 86155 87226 29325) (Nat.add (share w 73417 74742 5818) (Nat.add (share w 613432 613700 24415) (Nat.add (share w 631513 631875 37722) (0)))))))))))))))))))))))))))))))))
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
private theorem ws8_16 : testFn score8 (19999 * 19 * total ps8) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_17 : testFn score8 (19999 * 19 * total ps8) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_18 : testFn score8 (19999 * 19 * total ps8) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_19 : testFn score8 (19999 * 19 * total ps8) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_20 : testFn score8 (19999 * 19 * total ps8) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws8_21 : testFn score8 (19999 * 19 * total ps8) 8065 54 = true := by
  decide +kernel

private theorem weights8 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8118) :
    100000 * partialSum w ps8 ≤ 19999 * (19 * w * total ps8) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps8 score8 (total ps8) score8_eq 1 384 w ws8_0 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 385 384 w ws8_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps8 score8 (total ps8) score8_eq 769 384 w ws8_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps8 score8 (total ps8) score8_eq 1153 384 w ws8_3 (by omega) (by omega)
          · exact windowFn ps8 score8 (total ps8) score8_eq 1537 384 w ws8_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps8 score8 (total ps8) score8_eq 1921 384 w ws8_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps8 score8 (total ps8) score8_eq 2305 384 w ws8_6 (by omega) (by omega)
          · exact windowFn ps8 score8 (total ps8) score8_eq 2689 384 w ws8_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps8 score8 (total ps8) score8_eq 3073 384 w ws8_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps8 score8 (total ps8) score8_eq 3457 384 w ws8_9 (by omega) (by omega)
          · exact windowFn ps8 score8 (total ps8) score8_eq 3841 384 w ws8_10 (by omega) (by omega)
  · by_cases hsplit : w < 6145
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps8 score8 (total ps8) score8_eq 4225 384 w ws8_11 (by omega) (by omega)
        · exact windowFn ps8 score8 (total ps8) score8_eq 4609 384 w ws8_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps8 score8 (total ps8) score8_eq 4993 384 w ws8_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps8 score8 (total ps8) score8_eq 5377 384 w ws8_14 (by omega) (by omega)
          · exact windowFn ps8 score8 (total ps8) score8_eq 5761 384 w ws8_15 (by omega) (by omega)
    · by_cases hsplit : w < 7297
      · by_cases hsplit : w < 6529
        · exact windowFn ps8 score8 (total ps8) score8_eq 6145 384 w ws8_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps8 score8 (total ps8) score8_eq 6529 384 w ws8_17 (by omega) (by omega)
          · exact windowFn ps8 score8 (total ps8) score8_eq 6913 384 w ws8_18 (by omega) (by omega)
      · by_cases hsplit : w < 7681
        · exact windowFn ps8 score8 (total ps8) score8_eq 7297 384 w ws8_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps8 score8 (total ps8) score8_eq 7681 384 w ws8_20 (by omega) (by omega)
          · exact windowFn ps8 score8 (total ps8) score8_eq 8065 54 w ws8_21 (by omega) (by omega)

private theorem group8 {M : Nat} (hlo : 791 ≤ M) (hhi : M ≤ 795) : Target M := by
  have hpieces : checkPieces 785 17 ps8 = true := by decide +kernel
  refine assemble (W := 8118) (by decide) (by decide +kernel) hpieces ?_ ?_ weights8 ?_
  · omega
  · omega
  · decide +kernel

private def ps9 : Pieces :=
  [(810723, 811071, 36447),
  (802403, 802614, 65134),
  (813829, 814227, 40650),
  (620511, 620893, 44247),
  (1214450, 1215023, 47938),
  (358206, 358314, 64335),
  (1003955, 1004189, 20090),
  (830388, 831059, 36750),
  (636243, 636482, 6400),
  (611206, 611435, 44689),
  (991436, 991647, 39339),
  (625167, 625614, 36610),
  (613489, 613757, 56469),
  (490847, 491018, 46607),
  (95104, 95990, 33056),
  (633836, 634164, 51393),
  (860927, 861154, 72783),
  (632278, 632591, 46351),
  (133078, 133211, 70279),
  (1008994, 1009153, 68643),
  (60294, 61871, 13883),
  (995821, 996050, 61030),
  (713563, 713670, 133219),
  (1211344, 1211858, 48201),
  (998923, 999203, 32725),
  (1009661, 1009810, 63123),
  (110927, 111499, 23337),
  (1216045, 1216647, 28888),
  (1229978, 1230846, 9760),
  (1007723, 1007901, 124987),
  (850356, 850768, 39354),
  (1005224, 1005440, 61679),
  (79281, 80481, 29558)]

private def score9 (w : Nat) : Nat :=
  Nat.add (share w 810723 811071 36447) (Nat.add (share w 802403 802614 65134) (Nat.add (share w 813829 814227 40650) (Nat.add (share w 620511 620893 44247) (Nat.add (share w 1214450 1215023 47938) (Nat.add (share w 358206 358314 64335) (Nat.add (share w 1003955 1004189 20090) (Nat.add (share w 830388 831059 36750) (Nat.add (share w 636243 636482 6400) (Nat.add (share w 611206 611435 44689) (Nat.add (share w 991436 991647 39339) (Nat.add (share w 625167 625614 36610) (Nat.add (share w 613489 613757 56469) (Nat.add (share w 490847 491018 46607) (Nat.add (share w 95104 95990 33056) (Nat.add (share w 633836 634164 51393) (Nat.add (share w 860927 861154 72783) (Nat.add (share w 632278 632591 46351) (Nat.add (share w 133078 133211 70279) (Nat.add (share w 1008994 1009153 68643) (Nat.add (share w 60294 61871 13883) (Nat.add (share w 995821 996050 61030) (Nat.add (share w 713563 713670 133219) (Nat.add (share w 1211344 1211858 48201) (Nat.add (share w 998923 999203 32725) (Nat.add (share w 1009661 1009810 63123) (Nat.add (share w 110927 111499 23337) (Nat.add (share w 1216045 1216647 28888) (Nat.add (share w 1229978 1230846 9760) (Nat.add (share w 1007723 1007901 124987) (Nat.add (share w 850356 850768 39354) (Nat.add (share w 1005224 1005440 61679) (Nat.add (share w 79281 80481 29558) (0)))))))))))))))))))))))))))))))))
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
private theorem ws9_16 : testFn score9 (19999 * 19 * total ps9) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_17 : testFn score9 (19999 * 19 * total ps9) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_18 : testFn score9 (19999 * 19 * total ps9) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_19 : testFn score9 (19999 * 19 * total ps9) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_20 : testFn score9 (19999 * 19 * total ps9) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_21 : testFn score9 (19999 * 19 * total ps9) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_22 : testFn score9 (19999 * 19 * total ps9) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_23 : testFn score9 (19999 * 19 * total ps9) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_24 : testFn score9 (19999 * 19 * total ps9) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws9_25 : testFn score9 (19999 * 19 * total ps9) 9601 209 = true := by
  decide +kernel

private theorem weights9 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9809) :
    100000 * partialSum w ps9 ≤ 19999 * (19 * w * total ps9) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps9 score9 (total ps9) score9_eq 1 384 w ws9_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps9 score9 (total ps9) score9_eq 385 384 w ws9_1 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 769 384 w ws9_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps9 score9 (total ps9) score9_eq 1153 384 w ws9_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps9 score9 (total ps9) score9_eq 1537 384 w ws9_4 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 1921 384 w ws9_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps9 score9 (total ps9) score9_eq 2305 384 w ws9_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps9 score9 (total ps9) score9_eq 2689 384 w ws9_7 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 3073 384 w ws9_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps9 score9 (total ps9) score9_eq 3457 384 w ws9_9 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 3841 384 w ws9_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps9 score9 (total ps9) score9_eq 4225 384 w ws9_11 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 4609 384 w ws9_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps9 score9 (total ps9) score9_eq 4993 384 w ws9_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps9 score9 (total ps9) score9_eq 5377 384 w ws9_14 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 5761 384 w ws9_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps9 score9 (total ps9) score9_eq 6145 384 w ws9_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps9 score9 (total ps9) score9_eq 6529 384 w ws9_17 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 6913 384 w ws9_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps9 score9 (total ps9) score9_eq 7297 384 w ws9_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps9 score9 (total ps9) score9_eq 7681 384 w ws9_20 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 8065 384 w ws9_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps9 score9 (total ps9) score9_eq 8449 384 w ws9_22 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 8833 384 w ws9_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps9 score9 (total ps9) score9_eq 9217 384 w ws9_24 (by omega) (by omega)
          · exact windowFn ps9 score9 (total ps9) score9_eq 9601 209 w ws9_25 (by omega) (by omega)

private theorem group9 {M : Nat} (hlo : 796 ≤ M) (hhi : M ≤ 800) : Target M := by
  have hpieces : checkPieces 790 17 ps9 = true := by decide +kernel
  refine assemble (W := 9809) (by decide) (by decide +kernel) hpieces ?_ ?_ weights9 ?_
  · omega
  · omega
  · decide +kernel

private def ps10 : Pieces :=
  [(812895, 813276, 21085),
  (843955, 844474, 43585),
  (501419, 501695, 54204),
  (633792, 634119, 38622),
  (817055, 817444, 40097),
  (994587, 994829, 53138),
  (507684, 507891, 56593),
  (849223, 849651, 41666),
  (132241, 132390, 61372),
  (91361, 92316, 16044),
  (839789, 840381, 31951),
  (78782, 79985, 12826),
  (1213126, 1213670, 36902),
  (625166, 625608, 42063),
  (1210039, 1210526, 26815),
  (608939, 609131, 64485),
  (636130, 636425, 72862),
  (103940, 104646, 34035),
  (487817, 487945, 101184),
  (625952, 626380, 30391),
  (614360, 614640, 23743),
  (714451, 714564, 144643),
  (1002050, 1002312, 47108),
  (814978, 815393, 40965),
  (985294, 985442, 31155),
  (1000793, 1001073, 46396),
  (1216212, 1216815, 38619),
  (620533, 620913, 40127),
  (75638, 76903, 29664),
  (1196217, 1196442, 81105),
  (489631, 489784, 114836),
  (110229, 110811, 13219)]

private def score10 (w : Nat) : Nat :=
  Nat.add (share w 812895 813276 21085) (Nat.add (share w 843955 844474 43585) (Nat.add (share w 501419 501695 54204) (Nat.add (share w 633792 634119 38622) (Nat.add (share w 817055 817444 40097) (Nat.add (share w 994587 994829 53138) (Nat.add (share w 507684 507891 56593) (Nat.add (share w 849223 849651 41666) (Nat.add (share w 132241 132390 61372) (Nat.add (share w 91361 92316 16044) (Nat.add (share w 839789 840381 31951) (Nat.add (share w 78782 79985 12826) (Nat.add (share w 1213126 1213670 36902) (Nat.add (share w 625166 625608 42063) (Nat.add (share w 1210039 1210526 26815) (Nat.add (share w 608939 609131 64485) (Nat.add (share w 636130 636425 72862) (Nat.add (share w 103940 104646 34035) (Nat.add (share w 487817 487945 101184) (Nat.add (share w 625952 626380 30391) (Nat.add (share w 614360 614640 23743) (Nat.add (share w 714451 714564 144643) (Nat.add (share w 1002050 1002312 47108) (Nat.add (share w 814978 815393 40965) (Nat.add (share w 985294 985442 31155) (Nat.add (share w 1000793 1001073 46396) (Nat.add (share w 1216212 1216815 38619) (Nat.add (share w 620533 620913 40127) (Nat.add (share w 75638 76903 29664) (Nat.add (share w 1196217 1196442 81105) (Nat.add (share w 489631 489784 114836) (Nat.add (share w 110229 110811 13219) (0))))))))))))))))))))))))))))))))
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
private theorem ws10_16 : testFn score10 (19999 * 19 * total ps10) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_17 : testFn score10 (19999 * 19 * total ps10) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_18 : testFn score10 (19999 * 19 * total ps10) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_19 : testFn score10 (19999 * 19 * total ps10) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_20 : testFn score10 (19999 * 19 * total ps10) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_21 : testFn score10 (19999 * 19 * total ps10) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_22 : testFn score10 (19999 * 19 * total ps10) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_23 : testFn score10 (19999 * 19 * total ps10) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws10_24 : testFn score10 (19999 * 19 * total ps10) 9217 185 = true := by
  decide +kernel

private theorem weights10 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9401) :
    100000 * partialSum w ps10 ≤ 19999 * (19 * w * total ps10) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps10 score10 (total ps10) score10_eq 1 384 w ws10_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps10 score10 (total ps10) score10_eq 385 384 w ws10_1 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 769 384 w ws10_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps10 score10 (total ps10) score10_eq 1153 384 w ws10_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps10 score10 (total ps10) score10_eq 1537 384 w ws10_4 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 1921 384 w ws10_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps10 score10 (total ps10) score10_eq 2305 384 w ws10_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps10 score10 (total ps10) score10_eq 2689 384 w ws10_7 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 3073 384 w ws10_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps10 score10 (total ps10) score10_eq 3457 384 w ws10_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps10 score10 (total ps10) score10_eq 3841 384 w ws10_10 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 4225 384 w ws10_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps10 score10 (total ps10) score10_eq 4609 384 w ws10_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps10 score10 (total ps10) score10_eq 4993 384 w ws10_13 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 5377 384 w ws10_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps10 score10 (total ps10) score10_eq 5761 384 w ws10_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps10 score10 (total ps10) score10_eq 6145 384 w ws10_16 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 6529 384 w ws10_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps10 score10 (total ps10) score10_eq 6913 384 w ws10_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps10 score10 (total ps10) score10_eq 7297 384 w ws10_19 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 7681 384 w ws10_20 (by omega) (by omega)
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps10 score10 (total ps10) score10_eq 8065 384 w ws10_21 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 8449 384 w ws10_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps10 score10 (total ps10) score10_eq 8833 384 w ws10_23 (by omega) (by omega)
          · exact windowFn ps10 score10 (total ps10) score10_eq 9217 185 w ws10_24 (by omega) (by omega)

private theorem group10 {M : Nat} (hlo : 801 ≤ M) (hhi : M ≤ 805) : Target M := by
  have hpieces : checkPieces 795 17 ps10 = true := by decide +kernel
  refine assemble (W := 9401) (by decide) (by decide +kernel) hpieces ?_ ?_ weights10 ?_
  · omega
  · omega
  · decide +kernel

private def ps11 : Pieces :=
  [(844928, 845426, 47433),
  (501410, 501685, 65664),
  (639192, 639444, 13894),
  (1205683, 1206085, 38546),
  (84540, 85623, 21500),
  (490959, 491129, 66852),
  (820187, 820684, 34683),
  (1005768, 1005973, 29546),
  (1225652, 1226427, 20956),
  (1010736, 1010868, 75387),
  (1227156, 1227960, 4132),
  (613659, 613925, 31690),
  (806910, 807192, 44476),
  (87665, 88686, 24845),
  (505783, 505973, 80939),
  (492773, 492969, 68962),
  (497705, 497968, 63848),
  (65790, 67240, 18697),
  (819180, 819661, 43207),
  (1004517, 1004740, 39832),
  (354227, 354313, 148731),
  (97040, 97877, 28957),
  (810973, 811321, 37837),
  (833498, 834194, 18173),
  (415291, 415460, 96783),
  (625943, 626373, 34143),
  (1211818, 1212335, 53589),
  (1213397, 1213943, 33716),
  (1217953, 1218585, 29791),
  (638396, 638658, 27373),
  (414272, 414424, 61535),
  (621319, 621710, 31542),
  (617484, 617813, 47090)]

private def score11 (w : Nat) : Nat :=
  Nat.add (share w 844928 845426 47433) (Nat.add (share w 501410 501685 65664) (Nat.add (share w 639192 639444 13894) (Nat.add (share w 1205683 1206085 38546) (Nat.add (share w 84540 85623 21500) (Nat.add (share w 490959 491129 66852) (Nat.add (share w 820187 820684 34683) (Nat.add (share w 1005768 1005973 29546) (Nat.add (share w 1225652 1226427 20956) (Nat.add (share w 1010736 1010868 75387) (Nat.add (share w 1227156 1227960 4132) (Nat.add (share w 613659 613925 31690) (Nat.add (share w 806910 807192 44476) (Nat.add (share w 87665 88686 24845) (Nat.add (share w 505783 505973 80939) (Nat.add (share w 492773 492969 68962) (Nat.add (share w 497705 497968 63848) (Nat.add (share w 65790 67240 18697) (Nat.add (share w 819180 819661 43207) (Nat.add (share w 1004517 1004740 39832) (Nat.add (share w 354227 354313 148731) (Nat.add (share w 97040 97877 28957) (Nat.add (share w 810973 811321 37837) (Nat.add (share w 833498 834194 18173) (Nat.add (share w 415291 415460 96783) (Nat.add (share w 625943 626373 34143) (Nat.add (share w 1211818 1212335 53589) (Nat.add (share w 1213397 1213943 33716) (Nat.add (share w 1217953 1218585 29791) (Nat.add (share w 638396 638658 27373) (Nat.add (share w 414272 414424 61535) (Nat.add (share w 621319 621710 31542) (Nat.add (share w 617484 617813 47090) (0)))))))))))))))))))))))))))))))))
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
private theorem ws11_16 : testFn score11 (19999 * 19 * total ps11) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_17 : testFn score11 (19999 * 19 * total ps11) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_18 : testFn score11 (19999 * 19 * total ps11) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_19 : testFn score11 (19999 * 19 * total ps11) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_20 : testFn score11 (19999 * 19 * total ps11) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_21 : testFn score11 (19999 * 19 * total ps11) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_22 : testFn score11 (19999 * 19 * total ps11) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws11_23 : testFn score11 (19999 * 19 * total ps11) 8833 281 = true := by
  decide +kernel

private theorem weights11 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9113) :
    100000 * partialSum w ps11 ≤ 19999 * (19 * w * total ps11) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps11 score11 (total ps11) score11_eq 1 384 w ws11_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps11 score11 (total ps11) score11_eq 385 384 w ws11_1 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 769 384 w ws11_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps11 score11 (total ps11) score11_eq 1153 384 w ws11_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps11 score11 (total ps11) score11_eq 1537 384 w ws11_4 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 1921 384 w ws11_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps11 score11 (total ps11) score11_eq 2305 384 w ws11_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps11 score11 (total ps11) score11_eq 2689 384 w ws11_7 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 3073 384 w ws11_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps11 score11 (total ps11) score11_eq 3457 384 w ws11_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps11 score11 (total ps11) score11_eq 3841 384 w ws11_10 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 4225 384 w ws11_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps11 score11 (total ps11) score11_eq 4609 384 w ws11_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps11 score11 (total ps11) score11_eq 4993 384 w ws11_13 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 5377 384 w ws11_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps11 score11 (total ps11) score11_eq 5761 384 w ws11_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps11 score11 (total ps11) score11_eq 6145 384 w ws11_16 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 6529 384 w ws11_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps11 score11 (total ps11) score11_eq 6913 384 w ws11_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps11 score11 (total ps11) score11_eq 7297 384 w ws11_19 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 7681 384 w ws11_20 (by omega) (by omega)
      · by_cases hsplit : w < 8449
        · exact windowFn ps11 score11 (total ps11) score11_eq 8065 384 w ws11_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps11 score11 (total ps11) score11_eq 8449 384 w ws11_22 (by omega) (by omega)
          · exact windowFn ps11 score11 (total ps11) score11_eq 8833 281 w ws11_23 (by omega) (by omega)

private theorem group11 {M : Nat} (hlo : 806 ≤ M) (hhi : M ≤ 810) : Target M := by
  have hpieces : checkPieces 800 17 ps11 = true := by decide +kernel
  refine assemble (W := 9113) (by decide) (by decide +kernel) hpieces ?_ ?_ weights11 ?_
  · omega
  · omega
  · decide +kernel

private def ps12 : Pieces :=
  [(510683, 510854, 81071),
  (507589, 507794, 39946),
  (415302, 415469, 32931),
  (616015, 616317, 29613),
  (505120, 505320, 50725),
  (497719, 497980, 66626),
  (505747, 505937, 18285),
  (616767, 617082, 32337),
  (1213576, 1214122, 16859),
  (612966, 613219, 70561),
  (1221233, 1221921, 24584),
  (619819, 620184, 41907),
  (491015, 491184, 50004),
  (80909, 82056, 24639),
  (1011921, 1012034, 102691),
  (714891, 714998, 128727),
  (856243, 856546, 22644),
  (833497, 834188, 8717),
  (622112, 622513, 13403),
  (613714, 613980, 38672),
  (629816, 630168, 18351),
  (1210527, 1211016, 28921),
  (77804, 79011, 27771),
  (1003881, 1004112, 60904),
  (1206007, 1206412, 34897),
  (994654, 994892, 53847),
  (852084, 852458, 51877),
  (102648, 103372, 24997),
  (1216624, 1217227, 39063),
  (87120, 88146, 18813),
  (847990, 848435, 52061),
  (357746, 357856, 137032),
  (1196872, 1197107, 60706),
  (822329, 822817, 59077),
  (834531, 835205, 23319)]

private def score12 (w : Nat) : Nat :=
  Nat.add (share w 510683 510854 81071) (Nat.add (share w 507589 507794 39946) (Nat.add (share w 415302 415469 32931) (Nat.add (share w 616015 616317 29613) (Nat.add (share w 505120 505320 50725) (Nat.add (share w 497719 497980 66626) (Nat.add (share w 505747 505937 18285) (Nat.add (share w 616767 617082 32337) (Nat.add (share w 1213576 1214122 16859) (Nat.add (share w 612966 613219 70561) (Nat.add (share w 1221233 1221921 24584) (Nat.add (share w 619819 620184 41907) (Nat.add (share w 491015 491184 50004) (Nat.add (share w 80909 82056 24639) (Nat.add (share w 1011921 1012034 102691) (Nat.add (share w 714891 714998 128727) (Nat.add (share w 856243 856546 22644) (Nat.add (share w 833497 834188 8717) (Nat.add (share w 622112 622513 13403) (Nat.add (share w 613714 613980 38672) (Nat.add (share w 629816 630168 18351) (Nat.add (share w 1210527 1211016 28921) (Nat.add (share w 77804 79011 27771) (Nat.add (share w 1003881 1004112 60904) (Nat.add (share w 1206007 1206412 34897) (Nat.add (share w 994654 994892 53847) (Nat.add (share w 852084 852458 51877) (Nat.add (share w 102648 103372 24997) (Nat.add (share w 1216624 1217227 39063) (Nat.add (share w 87120 88146 18813) (Nat.add (share w 847990 848435 52061) (Nat.add (share w 357746 357856 137032) (Nat.add (share w 1196872 1197107 60706) (Nat.add (share w 822329 822817 59077) (Nat.add (share w 834531 835205 23319) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws12_16 : testFn score12 (19999 * 19 * total ps12) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_17 : testFn score12 (19999 * 19 * total ps12) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_18 : testFn score12 (19999 * 19 * total ps12) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_19 : testFn score12 (19999 * 19 * total ps12) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_20 : testFn score12 (19999 * 19 * total ps12) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_21 : testFn score12 (19999 * 19 * total ps12) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_22 : testFn score12 (19999 * 19 * total ps12) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_23 : testFn score12 (19999 * 19 * total ps12) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_24 : testFn score12 (19999 * 19 * total ps12) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws12_25 : testFn score12 (19999 * 19 * total ps12) 9601 140 = true := by
  decide +kernel

private theorem weights12 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9740) :
    100000 * partialSum w ps12 ≤ 19999 * (19 * w * total ps12) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps12 score12 (total ps12) score12_eq 1 384 w ws12_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps12 score12 (total ps12) score12_eq 385 384 w ws12_1 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 769 384 w ws12_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps12 score12 (total ps12) score12_eq 1153 384 w ws12_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps12 score12 (total ps12) score12_eq 1537 384 w ws12_4 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 1921 384 w ws12_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps12 score12 (total ps12) score12_eq 2305 384 w ws12_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps12 score12 (total ps12) score12_eq 2689 384 w ws12_7 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 3073 384 w ws12_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps12 score12 (total ps12) score12_eq 3457 384 w ws12_9 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 3841 384 w ws12_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps12 score12 (total ps12) score12_eq 4225 384 w ws12_11 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 4609 384 w ws12_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps12 score12 (total ps12) score12_eq 4993 384 w ws12_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps12 score12 (total ps12) score12_eq 5377 384 w ws12_14 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 5761 384 w ws12_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps12 score12 (total ps12) score12_eq 6145 384 w ws12_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps12 score12 (total ps12) score12_eq 6529 384 w ws12_17 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 6913 384 w ws12_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps12 score12 (total ps12) score12_eq 7297 384 w ws12_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps12 score12 (total ps12) score12_eq 7681 384 w ws12_20 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 8065 384 w ws12_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps12 score12 (total ps12) score12_eq 8449 384 w ws12_22 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 8833 384 w ws12_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps12 score12 (total ps12) score12_eq 9217 384 w ws12_24 (by omega) (by omega)
          · exact windowFn ps12 score12 (total ps12) score12_eq 9601 140 w ws12_25 (by omega) (by omega)

private theorem group12 {M : Nat} (hlo : 811 ≤ M) (hhi : M ≤ 815) : Target M := by
  have hpieces : checkPieces 805 17 ps12 = true := by decide +kernel
  refine assemble (W := 9740) (by decide) (by decide +kernel) hpieces ?_ ?_ weights12 ?_
  · omega
  · omega
  · decide +kernel

private def ps13 : Pieces :=
  [(49546, 51293, 6653),
  (1072912, 1073010, 66112),
  (625163, 625599, 33352),
  (410745, 410881, 83906),
  (353389, 353466, 85161),
  (859153, 859404, 24104),
  (807199, 807482, 31252),
  (630544, 630908, 35707),
  (632879, 633173, 76384),
  (817351, 817738, 74718),
  (1003857, 1004087, 31070),
  (1212281, 1212800, 52327),
  (359499, 359595, 61330),
  (824402, 824961, 41395),
  (89669, 90639, 25120),
  (492861, 493056, 61072),
  (505089, 505288, 81047),
  (629016, 629380, 42454),
  (92756, 93666, 19638),
  (1206221, 1206627, 27848),
  (1221372, 1222059, 31853),
  (849916, 850324, 22085),
  (639769, 640010, 52566),
  (55718, 57346, 6011),
  (500163, 500447, 43665),
  (77323, 78533, 16086),
  (105101, 105772, 15841),
  (491069, 491238, 54612),
  (102015, 102746, 8564),
  (1213840, 1214387, 33353),
  (1010015, 1010155, 56181),
  (814324, 814652, 24277),
  (1008178, 1008345, 83760),
  (495300, 495527, 73913),
  (815312, 815724, 39021),
  (1000778, 1001053, 16562),
  (132879, 133012, 98933)]

private def score13 (w : Nat) : Nat :=
  Nat.add (share w 49546 51293 6653) (Nat.add (share w 1072912 1073010 66112) (Nat.add (share w 625163 625599 33352) (Nat.add (share w 410745 410881 83906) (Nat.add (share w 353389 353466 85161) (Nat.add (share w 859153 859404 24104) (Nat.add (share w 807199 807482 31252) (Nat.add (share w 630544 630908 35707) (Nat.add (share w 632879 633173 76384) (Nat.add (share w 817351 817738 74718) (Nat.add (share w 1003857 1004087 31070) (Nat.add (share w 1212281 1212800 52327) (Nat.add (share w 359499 359595 61330) (Nat.add (share w 824402 824961 41395) (Nat.add (share w 89669 90639 25120) (Nat.add (share w 492861 493056 61072) (Nat.add (share w 505089 505288 81047) (Nat.add (share w 629016 629380 42454) (Nat.add (share w 92756 93666 19638) (Nat.add (share w 1206221 1206627 27848) (Nat.add (share w 1221372 1222059 31853) (Nat.add (share w 849916 850324 22085) (Nat.add (share w 639769 640010 52566) (Nat.add (share w 55718 57346 6011) (Nat.add (share w 500163 500447 43665) (Nat.add (share w 77323 78533 16086) (Nat.add (share w 105101 105772 15841) (Nat.add (share w 491069 491238 54612) (Nat.add (share w 102015 102746 8564) (Nat.add (share w 1213840 1214387 33353) (Nat.add (share w 1010015 1010155 56181) (Nat.add (share w 814324 814652 24277) (Nat.add (share w 1008178 1008345 83760) (Nat.add (share w 495300 495527 73913) (Nat.add (share w 815312 815724 39021) (Nat.add (share w 1000778 1001053 16562) (Nat.add (share w 132879 133012 98933) (0)))))))))))))))))))))))))))))))))))))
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
private theorem ws13_17 : testFn score13 (19999 * 19 * total ps13) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_18 : testFn score13 (19999 * 19 * total ps13) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_19 : testFn score13 (19999 * 19 * total ps13) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_20 : testFn score13 (19999 * 19 * total ps13) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_21 : testFn score13 (19999 * 19 * total ps13) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_22 : testFn score13 (19999 * 19 * total ps13) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_23 : testFn score13 (19999 * 19 * total ps13) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_24 : testFn score13 (19999 * 19 * total ps13) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_25 : testFn score13 (19999 * 19 * total ps13) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws13_26 : testFn score13 (19999 * 19 * total ps13) 9985 70 = true := by
  decide +kernel

private theorem weights13 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10054) :
    100000 * partialSum w ps13 ≤ 19999 * (19 * w * total ps13) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps13 score13 (total ps13) score13_eq 1 384 w ws13_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps13 score13 (total ps13) score13_eq 385 384 w ws13_1 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 769 384 w ws13_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps13 score13 (total ps13) score13_eq 1153 384 w ws13_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps13 score13 (total ps13) score13_eq 1537 384 w ws13_4 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 1921 384 w ws13_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps13 score13 (total ps13) score13_eq 2305 384 w ws13_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps13 score13 (total ps13) score13_eq 2689 384 w ws13_7 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 3073 384 w ws13_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps13 score13 (total ps13) score13_eq 3457 384 w ws13_9 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 3841 384 w ws13_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps13 score13 (total ps13) score13_eq 4225 384 w ws13_11 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 4609 384 w ws13_12 (by omega) (by omega)
  · by_cases hsplit : w < 7681
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps13 score13 (total ps13) score13_eq 4993 384 w ws13_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps13 score13 (total ps13) score13_eq 5377 384 w ws13_14 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 5761 384 w ws13_15 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps13 score13 (total ps13) score13_eq 6145 384 w ws13_16 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 6529 384 w ws13_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps13 score13 (total ps13) score13_eq 6913 384 w ws13_18 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 7297 384 w ws13_19 (by omega) (by omega)
    · by_cases hsplit : w < 8833
      · by_cases hsplit : w < 8065
        · exact windowFn ps13 score13 (total ps13) score13_eq 7681 384 w ws13_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps13 score13 (total ps13) score13_eq 8065 384 w ws13_21 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 8449 384 w ws13_22 (by omega) (by omega)
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps13 score13 (total ps13) score13_eq 8833 384 w ws13_23 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 9217 384 w ws13_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps13 score13 (total ps13) score13_eq 9601 384 w ws13_25 (by omega) (by omega)
          · exact windowFn ps13 score13 (total ps13) score13_eq 9985 70 w ws13_26 (by omega) (by omega)

private theorem group13 {M : Nat} (hlo : 816 ≤ M) (hhi : M ≤ 820) : Target M := by
  have hpieces : checkPieces 810 17 ps13 = true := by decide +kernel
  refine assemble (W := 10054) (by decide) (by decide +kernel) hpieces ?_ ?_ weights13 ?_
  · omega
  · omega
  · decide +kernel

private def ps14 : Pieces :=
  [(845750, 846227, 19868),
  (1236621, 1237583, 1474),
  (628225, 628602, 15607),
  (848814, 849239, 4928),
  (67647, 69035, 25249),
  (844715, 845208, 36706),
  (132064, 132212, 87572),
  (1224587, 1225328, 13890),
  (846788, 847247, 36806),
  (807388, 807672, 43573),
  (501998, 502248, 63496),
  (1203528, 1203882, 26520),
  (635858, 636150, 64241),
  (841655, 842200, 21195),
  (495927, 496162, 71346),
  (104456, 105136, 17194),
  (1209545, 1210010, 42255),
  (1204978, 1205360, 42131),
  (1006893, 1007078, 103775),
  (636636, 636918, 39613),
  (633576, 633899, 41783),
  (621390, 621775, 45253),
  (629746, 630118, 25256),
  (1212554, 1213074, 33375),
  (821458, 821924, 29927),
  (494731, 494949, 67221),
  (86052, 87085, 18435),
  (1214014, 1214562, 47086),
  (995947, 996171, 89303),
  (510553, 510723, 73005),
  (820425, 820917, 31639),
  (632802, 633134, 36633),
  (76849, 78060, 28258)]

private def score14 (w : Nat) : Nat :=
  Nat.add (share w 845750 846227 19868) (Nat.add (share w 1236621 1237583 1474) (Nat.add (share w 628225 628602 15607) (Nat.add (share w 848814 849239 4928) (Nat.add (share w 67647 69035 25249) (Nat.add (share w 844715 845208 36706) (Nat.add (share w 132064 132212 87572) (Nat.add (share w 1224587 1225328 13890) (Nat.add (share w 846788 847247 36806) (Nat.add (share w 807388 807672 43573) (Nat.add (share w 501998 502248 63496) (Nat.add (share w 1203528 1203882 26520) (Nat.add (share w 635858 636150 64241) (Nat.add (share w 841655 842200 21195) (Nat.add (share w 495927 496162 71346) (Nat.add (share w 104456 105136 17194) (Nat.add (share w 1209545 1210010 42255) (Nat.add (share w 1204978 1205360 42131) (Nat.add (share w 1006893 1007078 103775) (Nat.add (share w 636636 636918 39613) (Nat.add (share w 633576 633899 41783) (Nat.add (share w 621390 621775 45253) (Nat.add (share w 629746 630118 25256) (Nat.add (share w 1212554 1213074 33375) (Nat.add (share w 821458 821924 29927) (Nat.add (share w 494731 494949 67221) (Nat.add (share w 86052 87085 18435) (Nat.add (share w 1214014 1214562 47086) (Nat.add (share w 995947 996171 89303) (Nat.add (share w 510553 510723 73005) (Nat.add (share w 820425 820917 31639) (Nat.add (share w 632802 633134 36633) (Nat.add (share w 76849 78060 28258) (0)))))))))))))))))))))))))))))))))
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
private theorem ws14_17 : testFn score14 (19999 * 19 * total ps14) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_18 : testFn score14 (19999 * 19 * total ps14) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_19 : testFn score14 (19999 * 19 * total ps14) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_20 : testFn score14 (19999 * 19 * total ps14) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws14_21 : testFn score14 (19999 * 19 * total ps14) 8065 190 = true := by
  decide +kernel

private theorem weights14 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8254) :
    100000 * partialSum w ps14 ≤ 19999 * (19 * w * total ps14) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps14 score14 (total ps14) score14_eq 1 384 w ws14_0 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 385 384 w ws14_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps14 score14 (total ps14) score14_eq 769 384 w ws14_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps14 score14 (total ps14) score14_eq 1153 384 w ws14_3 (by omega) (by omega)
          · exact windowFn ps14 score14 (total ps14) score14_eq 1537 384 w ws14_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps14 score14 (total ps14) score14_eq 1921 384 w ws14_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps14 score14 (total ps14) score14_eq 2305 384 w ws14_6 (by omega) (by omega)
          · exact windowFn ps14 score14 (total ps14) score14_eq 2689 384 w ws14_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps14 score14 (total ps14) score14_eq 3073 384 w ws14_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps14 score14 (total ps14) score14_eq 3457 384 w ws14_9 (by omega) (by omega)
          · exact windowFn ps14 score14 (total ps14) score14_eq 3841 384 w ws14_10 (by omega) (by omega)
  · by_cases hsplit : w < 6145
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps14 score14 (total ps14) score14_eq 4225 384 w ws14_11 (by omega) (by omega)
        · exact windowFn ps14 score14 (total ps14) score14_eq 4609 384 w ws14_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps14 score14 (total ps14) score14_eq 4993 384 w ws14_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps14 score14 (total ps14) score14_eq 5377 384 w ws14_14 (by omega) (by omega)
          · exact windowFn ps14 score14 (total ps14) score14_eq 5761 384 w ws14_15 (by omega) (by omega)
    · by_cases hsplit : w < 7297
      · by_cases hsplit : w < 6529
        · exact windowFn ps14 score14 (total ps14) score14_eq 6145 384 w ws14_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps14 score14 (total ps14) score14_eq 6529 384 w ws14_17 (by omega) (by omega)
          · exact windowFn ps14 score14 (total ps14) score14_eq 6913 384 w ws14_18 (by omega) (by omega)
      · by_cases hsplit : w < 7681
        · exact windowFn ps14 score14 (total ps14) score14_eq 7297 384 w ws14_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps14 score14 (total ps14) score14_eq 7681 384 w ws14_20 (by omega) (by omega)
          · exact windowFn ps14 score14 (total ps14) score14_eq 8065 190 w ws14_21 (by omega) (by omega)

private theorem group14 {M : Nat} (hlo : 821 ≤ M) (hhi : M ≤ 825) : Target M := by
  have hpieces : checkPieces 815 17 ps14 = true := by decide +kernel
  refine assemble (W := 8254) (by decide) (by decide +kernel) hpieces ?_ ?_ weights14 ?_
  · omega
  · omega
  · decide +kernel

private def ps15 : Pieces :=
  [(628210, 628584, 52622),
  (995971, 996194, 11222),
  (994170, 994365, 65704),
  (354300, 354385, 113258),
  (610937, 611153, 14643),
  (820517, 821007, 34666),
  (853819, 854158, 18211),
  (1206745, 1207156, 34921),
  (846689, 847147, 42327),
  (823511, 824049, 22311),
  (85527, 86565, 20088),
  (1226234, 1227001, 19397),
  (100771, 101517, 22547),
  (1209739, 1210205, 50855),
  (814529, 814925, 17467),
  (414324, 414473, 112168),
  (358170, 358275, 96300),
  (1008666, 1008824, 57586),
  (815506, 815917, 26858),
  (497760, 498017, 72698),
  (492947, 493140, 56446),
  (510488, 510659, 96180),
  (857825, 858096, 61672),
  (818504, 818962, 23542),
  (499560, 499839, 28574),
  (91624, 92545, 19304),
  (625920, 626341, 52140),
  (45893, 47689, 11983),
  (629723, 630094, 24700),
  (1214273, 1214821, 46625),
  (991745, 991951, 57020),
  (97722, 98526, 28643),
  (615405, 615693, 56195),
  (509307, 509434, 77512),
  (638847, 639097, 59922)]

private def score15 (w : Nat) : Nat :=
  Nat.add (share w 628210 628584 52622) (Nat.add (share w 995971 996194 11222) (Nat.add (share w 994170 994365 65704) (Nat.add (share w 354300 354385 113258) (Nat.add (share w 610937 611153 14643) (Nat.add (share w 820517 821007 34666) (Nat.add (share w 853819 854158 18211) (Nat.add (share w 1206745 1207156 34921) (Nat.add (share w 846689 847147 42327) (Nat.add (share w 823511 824049 22311) (Nat.add (share w 85527 86565 20088) (Nat.add (share w 1226234 1227001 19397) (Nat.add (share w 100771 101517 22547) (Nat.add (share w 1209739 1210205 50855) (Nat.add (share w 814529 814925 17467) (Nat.add (share w 414324 414473 112168) (Nat.add (share w 358170 358275 96300) (Nat.add (share w 1008666 1008824 57586) (Nat.add (share w 815506 815917 26858) (Nat.add (share w 497760 498017 72698) (Nat.add (share w 492947 493140 56446) (Nat.add (share w 510488 510659 96180) (Nat.add (share w 857825 858096 61672) (Nat.add (share w 818504 818962 23542) (Nat.add (share w 499560 499839 28574) (Nat.add (share w 91624 92545 19304) (Nat.add (share w 625920 626341 52140) (Nat.add (share w 45893 47689 11983) (Nat.add (share w 629723 630094 24700) (Nat.add (share w 1214273 1214821 46625) (Nat.add (share w 991745 991951 57020) (Nat.add (share w 97722 98526 28643) (Nat.add (share w 615405 615693 56195) (Nat.add (share w 509307 509434 77512) (Nat.add (share w 638847 639097 59922) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws15_17 : testFn score15 (19999 * 19 * total ps15) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_18 : testFn score15 (19999 * 19 * total ps15) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_19 : testFn score15 (19999 * 19 * total ps15) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_20 : testFn score15 (19999 * 19 * total ps15) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_21 : testFn score15 (19999 * 19 * total ps15) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_22 : testFn score15 (19999 * 19 * total ps15) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_23 : testFn score15 (19999 * 19 * total ps15) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_24 : testFn score15 (19999 * 19 * total ps15) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws15_25 : testFn score15 (19999 * 19 * total ps15) 9601 263 = true := by
  decide +kernel

private theorem weights15 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9863) :
    100000 * partialSum w ps15 ≤ 19999 * (19 * w * total ps15) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps15 score15 (total ps15) score15_eq 1 384 w ws15_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps15 score15 (total ps15) score15_eq 385 384 w ws15_1 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 769 384 w ws15_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps15 score15 (total ps15) score15_eq 1153 384 w ws15_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps15 score15 (total ps15) score15_eq 1537 384 w ws15_4 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 1921 384 w ws15_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps15 score15 (total ps15) score15_eq 2305 384 w ws15_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps15 score15 (total ps15) score15_eq 2689 384 w ws15_7 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 3073 384 w ws15_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps15 score15 (total ps15) score15_eq 3457 384 w ws15_9 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 3841 384 w ws15_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps15 score15 (total ps15) score15_eq 4225 384 w ws15_11 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 4609 384 w ws15_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps15 score15 (total ps15) score15_eq 4993 384 w ws15_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps15 score15 (total ps15) score15_eq 5377 384 w ws15_14 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 5761 384 w ws15_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps15 score15 (total ps15) score15_eq 6145 384 w ws15_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps15 score15 (total ps15) score15_eq 6529 384 w ws15_17 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 6913 384 w ws15_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps15 score15 (total ps15) score15_eq 7297 384 w ws15_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps15 score15 (total ps15) score15_eq 7681 384 w ws15_20 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 8065 384 w ws15_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps15 score15 (total ps15) score15_eq 8449 384 w ws15_22 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 8833 384 w ws15_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps15 score15 (total ps15) score15_eq 9217 384 w ws15_24 (by omega) (by omega)
          · exact windowFn ps15 score15 (total ps15) score15_eq 9601 263 w ws15_25 (by omega) (by omega)

private theorem group15 {M : Nat} (hlo : 826 ≤ M) (hhi : M ≤ 830) : Target M := by
  have hpieces : checkPieces 820 17 ps15 = true := by decide +kernel
  refine assemble (W := 9863) (by decide) (by decide +kernel) hpieces ?_ ?_ weights15 ?_
  · omega
  · omega
  · decide +kernel

private def ps16 : Pieces :=
  [(994781, 995016, 50175),
  (502581, 502819, 33943),
  (830514, 831158, 23054),
  (821586, 822089, 47836),
  (415828, 416005, 45388),
  (810646, 810978, 24198),
  (1226348, 1227113, 27786),
  (510425, 510595, 97509),
  (1211467, 1211961, 22988),
  (66827, 68214, 11278),
  (625159, 625588, 21107),
  (634217, 634527, 39063),
  (1208490, 1208931, 49414),
  (845615, 846088, 41075),
  (631961, 632301, 61994),
  (492989, 493182, 35077),
  (91069, 91995, 10531),
  (69857, 71187, 10527),
  (631198, 631547, 48966),
  (816605, 817031, 28319),
  (133493, 133612, 112298),
  (103190, 103886, 22147),
  (1212999, 1213521, 30599),
  (88039, 89023, 16624),
  (612523, 612763, 46357),
  (1207054, 1207467, 25314),
  (623666, 624082, 19919),
  (1008029, 1008196, 102659),
  (815633, 816044, 12946),
  (995995, 996217, 64692),
  (1000764, 1001035, 42448),
  (1000160, 1000440, 49197),
  (844591, 845081, 33152),
  (1215971, 1216547, 33279),
  (85008, 86050, 27670)]

private def score16 (w : Nat) : Nat :=
  Nat.add (share w 994781 995016 50175) (Nat.add (share w 502581 502819 33943) (Nat.add (share w 830514 831158 23054) (Nat.add (share w 821586 822089 47836) (Nat.add (share w 415828 416005 45388) (Nat.add (share w 810646 810978 24198) (Nat.add (share w 1226348 1227113 27786) (Nat.add (share w 510425 510595 97509) (Nat.add (share w 1211467 1211961 22988) (Nat.add (share w 66827 68214 11278) (Nat.add (share w 625159 625588 21107) (Nat.add (share w 634217 634527 39063) (Nat.add (share w 1208490 1208931 49414) (Nat.add (share w 845615 846088 41075) (Nat.add (share w 631961 632301 61994) (Nat.add (share w 492989 493182 35077) (Nat.add (share w 91069 91995 10531) (Nat.add (share w 69857 71187 10527) (Nat.add (share w 631198 631547 48966) (Nat.add (share w 816605 817031 28319) (Nat.add (share w 133493 133612 112298) (Nat.add (share w 103190 103886 22147) (Nat.add (share w 1212999 1213521 30599) (Nat.add (share w 88039 89023 16624) (Nat.add (share w 612523 612763 46357) (Nat.add (share w 1207054 1207467 25314) (Nat.add (share w 623666 624082 19919) (Nat.add (share w 1008029 1008196 102659) (Nat.add (share w 815633 816044 12946) (Nat.add (share w 995995 996217 64692) (Nat.add (share w 1000764 1001035 42448) (Nat.add (share w 1000160 1000440 49197) (Nat.add (share w 844591 845081 33152) (Nat.add (share w 1215971 1216547 33279) (Nat.add (share w 85008 86050 27670) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws16_17 : testFn score16 (19999 * 19 * total ps16) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_18 : testFn score16 (19999 * 19 * total ps16) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_19 : testFn score16 (19999 * 19 * total ps16) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_20 : testFn score16 (19999 * 19 * total ps16) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws16_21 : testFn score16 (19999 * 19 * total ps16) 8065 343 = true := by
  decide +kernel

private theorem weights16 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8407) :
    100000 * partialSum w ps16 ≤ 19999 * (19 * w * total ps16) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps16 score16 (total ps16) score16_eq 1 384 w ws16_0 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 385 384 w ws16_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps16 score16 (total ps16) score16_eq 769 384 w ws16_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps16 score16 (total ps16) score16_eq 1153 384 w ws16_3 (by omega) (by omega)
          · exact windowFn ps16 score16 (total ps16) score16_eq 1537 384 w ws16_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps16 score16 (total ps16) score16_eq 1921 384 w ws16_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps16 score16 (total ps16) score16_eq 2305 384 w ws16_6 (by omega) (by omega)
          · exact windowFn ps16 score16 (total ps16) score16_eq 2689 384 w ws16_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps16 score16 (total ps16) score16_eq 3073 384 w ws16_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps16 score16 (total ps16) score16_eq 3457 384 w ws16_9 (by omega) (by omega)
          · exact windowFn ps16 score16 (total ps16) score16_eq 3841 384 w ws16_10 (by omega) (by omega)
  · by_cases hsplit : w < 6145
    · by_cases hsplit : w < 4993
      · by_cases hsplit : w < 4609
        · exact windowFn ps16 score16 (total ps16) score16_eq 4225 384 w ws16_11 (by omega) (by omega)
        · exact windowFn ps16 score16 (total ps16) score16_eq 4609 384 w ws16_12 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · exact windowFn ps16 score16 (total ps16) score16_eq 4993 384 w ws16_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps16 score16 (total ps16) score16_eq 5377 384 w ws16_14 (by omega) (by omega)
          · exact windowFn ps16 score16 (total ps16) score16_eq 5761 384 w ws16_15 (by omega) (by omega)
    · by_cases hsplit : w < 7297
      · by_cases hsplit : w < 6529
        · exact windowFn ps16 score16 (total ps16) score16_eq 6145 384 w ws16_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps16 score16 (total ps16) score16_eq 6529 384 w ws16_17 (by omega) (by omega)
          · exact windowFn ps16 score16 (total ps16) score16_eq 6913 384 w ws16_18 (by omega) (by omega)
      · by_cases hsplit : w < 7681
        · exact windowFn ps16 score16 (total ps16) score16_eq 7297 384 w ws16_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps16 score16 (total ps16) score16_eq 7681 384 w ws16_20 (by omega) (by omega)
          · exact windowFn ps16 score16 (total ps16) score16_eq 8065 343 w ws16_21 (by omega) (by omega)

private theorem group16 {M : Nat} (hlo : 831 ≤ M) (hhi : M ≤ 835) : Target M := by
  have hpieces : checkPieces 825 17 ps16 = true := by decide +kernel
  refine assemble (W := 8407) (by decide) (by decide +kernel) hpieces ?_ ?_ weights16 ?_
  · omega
  · omega
  · decide +kernel

private def ps17 : Pieces :=
  [(1210215, 1210684, 27999),
  (842517, 843039, 11431),
  (622194, 622585, 39661),
  (81484, 82586, 11098),
  (1007353, 1007527, 85361),
  (1211740, 1212236, 42755),
  (848534, 848956, 40600),
  (1208785, 1209227, 16769),
  (1223560, 1224270, 13869),
  (87508, 88496, 32906),
  (818714, 819118, 24602),
  (102569, 103272, 32073),
  (1002559, 1002802, 61529),
  (1005561, 1005761, 43196),
  (1006769, 1006953, 105584),
  (849557, 849962, 24639),
  (1213174, 1213696, 45120),
  (356028, 356129, 119170),
  (844510, 844998, 45314),
  (611858, 612086, 46758),
  (621458, 621837, 42701),
  (1204298, 1204660, 34268),
  (622932, 623335, 39542),
  (494239, 494446, 57149),
  (619232, 619576, 25888),
  (1214695, 1215244, 22670),
  (617768, 618089, 36693),
  (636413, 636692, 40080),
  (820654, 821141, 25907),
  (829540, 830166, 35546),
  (509751, 509926, 115220),
  (999563, 999841, 28949),
  (66424, 67811, 23584)]

private def score17 (w : Nat) : Nat :=
  Nat.add (share w 1210215 1210684 27999) (Nat.add (share w 842517 843039 11431) (Nat.add (share w 622194 622585 39661) (Nat.add (share w 81484 82586 11098) (Nat.add (share w 1007353 1007527 85361) (Nat.add (share w 1211740 1212236 42755) (Nat.add (share w 848534 848956 40600) (Nat.add (share w 1208785 1209227 16769) (Nat.add (share w 1223560 1224270 13869) (Nat.add (share w 87508 88496 32906) (Nat.add (share w 818714 819118 24602) (Nat.add (share w 102569 103272 32073) (Nat.add (share w 1002559 1002802 61529) (Nat.add (share w 1005561 1005761 43196) (Nat.add (share w 1006769 1006953 105584) (Nat.add (share w 849557 849962 24639) (Nat.add (share w 1213174 1213696 45120) (Nat.add (share w 356028 356129 119170) (Nat.add (share w 844510 844998 45314) (Nat.add (share w 611858 612086 46758) (Nat.add (share w 621458 621837 42701) (Nat.add (share w 1204298 1204660 34268) (Nat.add (share w 622932 623335 39542) (Nat.add (share w 494239 494446 57149) (Nat.add (share w 619232 619576 25888) (Nat.add (share w 1214695 1215244 22670) (Nat.add (share w 617768 618089 36693) (Nat.add (share w 636413 636692 40080) (Nat.add (share w 820654 821141 25907) (Nat.add (share w 829540 830166 35546) (Nat.add (share w 509751 509926 115220) (Nat.add (share w 999563 999841 28949) (Nat.add (share w 66424 67811 23584) (0)))))))))))))))))))))))))))))))))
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
private theorem ws17_17 : testFn score17 (19999 * 19 * total ps17) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_18 : testFn score17 (19999 * 19 * total ps17) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_19 : testFn score17 (19999 * 19 * total ps17) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_20 : testFn score17 (19999 * 19 * total ps17) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_21 : testFn score17 (19999 * 19 * total ps17) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws17_22 : testFn score17 (19999 * 19 * total ps17) 8449 139 = true := by
  decide +kernel

private theorem weights17 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8587) :
    100000 * partialSum w ps17 ≤ 19999 * (19 * w * total ps17) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps17 score17 (total ps17) score17_eq 1 384 w ws17_0 (by omega) (by omega)
        · exact windowFn ps17 score17 (total ps17) score17_eq 385 384 w ws17_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps17 score17 (total ps17) score17_eq 769 384 w ws17_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps17 score17 (total ps17) score17_eq 1153 384 w ws17_3 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 1537 384 w ws17_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps17 score17 (total ps17) score17_eq 1921 384 w ws17_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps17 score17 (total ps17) score17_eq 2305 384 w ws17_6 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 2689 384 w ws17_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps17 score17 (total ps17) score17_eq 3073 384 w ws17_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps17 score17 (total ps17) score17_eq 3457 384 w ws17_9 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 3841 384 w ws17_10 (by omega) (by omega)
  · by_cases hsplit : w < 6529
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4609
        · exact windowFn ps17 score17 (total ps17) score17_eq 4225 384 w ws17_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps17 score17 (total ps17) score17_eq 4609 384 w ws17_12 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 4993 384 w ws17_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps17 score17 (total ps17) score17_eq 5377 384 w ws17_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps17 score17 (total ps17) score17_eq 5761 384 w ws17_15 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 6145 384 w ws17_16 (by omega) (by omega)
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · exact windowFn ps17 score17 (total ps17) score17_eq 6529 384 w ws17_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps17 score17 (total ps17) score17_eq 6913 384 w ws17_18 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 7297 384 w ws17_19 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · exact windowFn ps17 score17 (total ps17) score17_eq 7681 384 w ws17_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps17 score17 (total ps17) score17_eq 8065 384 w ws17_21 (by omega) (by omega)
          · exact windowFn ps17 score17 (total ps17) score17_eq 8449 139 w ws17_22 (by omega) (by omega)

private theorem group17 {M : Nat} (hlo : 836 ≤ M) (hhi : M ≤ 840) : Target M := by
  have hpieces : checkPieces 830 17 ps17 = true := by decide +kernel
  refine assemble (W := 8587) (by decide) (by decide +kernel) hpieces ?_ ?_ weights17 ?_
  · omega
  · omega
  · decide +kernel

private def ps18 : Pieces :=
  [(1233998, 1234890, 12914),
  (1216371, 1216947, 10224),
  (633372, 633689, 40498),
  (1201683, 1201995, 43298),
  (417321, 417492, 42275),
  (1208979, 1209423, 56278),
  (66026, 67412, 14100),
  (1225184, 1225919, 22310),
  (75008, 76226, 18719),
  (622208, 622596, 16349),
  (991891, 992095, 49120),
  (1206038, 1206429, 15644),
  (822717, 823195, 16299),
  (821710, 822211, 15434),
  (841475, 842012, 24017),
  (92972, 93852, 29105),
  (1207558, 1207976, 51629),
  (502550, 502786, 52355),
  (623685, 624096, 10184),
  (809932, 810249, 59141),
  (818766, 819220, 33834),
  (849440, 849845, 47199),
  (996042, 996263, 47336),
  (999566, 999842, 53137),
  (131895, 132042, 141815),
  (988940, 989116, 73279),
  (817802, 818241, 41813),
  (627398, 627792, 52959),
  (95966, 96790, 19365),
  (506713, 506920, 83981),
  (500753, 501024, 35213),
  (89978, 90914, 17189),
  (617802, 618122, 45493),
  (625907, 626315, 32580),
  (493072, 493263, 66350)]

private def score18 (w : Nat) : Nat :=
  Nat.add (share w 1233998 1234890 12914) (Nat.add (share w 1216371 1216947 10224) (Nat.add (share w 633372 633689 40498) (Nat.add (share w 1201683 1201995 43298) (Nat.add (share w 417321 417492 42275) (Nat.add (share w 1208979 1209423 56278) (Nat.add (share w 66026 67412 14100) (Nat.add (share w 1225184 1225919 22310) (Nat.add (share w 75008 76226 18719) (Nat.add (share w 622208 622596 16349) (Nat.add (share w 991891 992095 49120) (Nat.add (share w 1206038 1206429 15644) (Nat.add (share w 822717 823195 16299) (Nat.add (share w 821710 822211 15434) (Nat.add (share w 841475 842012 24017) (Nat.add (share w 92972 93852 29105) (Nat.add (share w 1207558 1207976 51629) (Nat.add (share w 502550 502786 52355) (Nat.add (share w 623685 624096 10184) (Nat.add (share w 809932 810249 59141) (Nat.add (share w 818766 819220 33834) (Nat.add (share w 849440 849845 47199) (Nat.add (share w 996042 996263 47336) (Nat.add (share w 999566 999842 53137) (Nat.add (share w 131895 132042 141815) (Nat.add (share w 988940 989116 73279) (Nat.add (share w 817802 818241 41813) (Nat.add (share w 627398 627792 52959) (Nat.add (share w 95966 96790 19365) (Nat.add (share w 506713 506920 83981) (Nat.add (share w 500753 501024 35213) (Nat.add (share w 89978 90914 17189) (Nat.add (share w 617802 618122 45493) (Nat.add (share w 625907 626315 32580) (Nat.add (share w 493072 493263 66350) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws18_17 : testFn score18 (19999 * 19 * total ps18) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_18 : testFn score18 (19999 * 19 * total ps18) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_19 : testFn score18 (19999 * 19 * total ps18) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_20 : testFn score18 (19999 * 19 * total ps18) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_21 : testFn score18 (19999 * 19 * total ps18) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws18_22 : testFn score18 (19999 * 19 * total ps18) 8449 94 = true := by
  decide +kernel

private theorem weights18 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8542) :
    100000 * partialSum w ps18 ≤ 19999 * (19 * w * total ps18) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps18 score18 (total ps18) score18_eq 1 384 w ws18_0 (by omega) (by omega)
        · exact windowFn ps18 score18 (total ps18) score18_eq 385 384 w ws18_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps18 score18 (total ps18) score18_eq 769 384 w ws18_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps18 score18 (total ps18) score18_eq 1153 384 w ws18_3 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 1537 384 w ws18_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps18 score18 (total ps18) score18_eq 1921 384 w ws18_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps18 score18 (total ps18) score18_eq 2305 384 w ws18_6 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 2689 384 w ws18_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps18 score18 (total ps18) score18_eq 3073 384 w ws18_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps18 score18 (total ps18) score18_eq 3457 384 w ws18_9 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 3841 384 w ws18_10 (by omega) (by omega)
  · by_cases hsplit : w < 6529
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4609
        · exact windowFn ps18 score18 (total ps18) score18_eq 4225 384 w ws18_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps18 score18 (total ps18) score18_eq 4609 384 w ws18_12 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 4993 384 w ws18_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps18 score18 (total ps18) score18_eq 5377 384 w ws18_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps18 score18 (total ps18) score18_eq 5761 384 w ws18_15 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 6145 384 w ws18_16 (by omega) (by omega)
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · exact windowFn ps18 score18 (total ps18) score18_eq 6529 384 w ws18_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps18 score18 (total ps18) score18_eq 6913 384 w ws18_18 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 7297 384 w ws18_19 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · exact windowFn ps18 score18 (total ps18) score18_eq 7681 384 w ws18_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps18 score18 (total ps18) score18_eq 8065 384 w ws18_21 (by omega) (by omega)
          · exact windowFn ps18 score18 (total ps18) score18_eq 8449 94 w ws18_22 (by omega) (by omega)

private theorem group18 {M : Nat} (hlo : 841 ≤ M) (hhi : M ≤ 845) : Target M := by
  have hpieces : checkPieces 835 17 ps18 = true := by decide +kernel
  refine assemble (W := 8542) (by decide) (by decide +kernel) hpieces ?_ ?_ weights18 ?_
  · omega
  · omega
  · decide +kernel

private def ps19 : Pieces :=
  [(996065, 996285, 56485),
  (1209266, 1209712, 42654),
  (507876, 508023, 35542),
  (989005, 989180, 54671),
  (1071586, 1071692, 138919),
  (991939, 992142, 83962),
  (850335, 850723, 51854),
  (504907, 505103, 105662),
  (818868, 819321, 33059),
  (623691, 624100, 33383),
  (1200505, 1200794, 14090),
  (620037, 620390, 48278),
  (1009086, 1009235, 122223),
  (614909, 615182, 83116),
  (101348, 102065, 24458),
  (65633, 67019, 18712),
  (846356, 846808, 41051),
  (1210681, 1211152, 30100),
  (808117, 808404, 20965),
  (1207757, 1208176, 57318),
  (820832, 821271, 43046),
  (113252, 113748, 12870),
  (71586, 72860, 22580),
  (89443, 90383, 7669),
  (512597, 512741, 57992),
  (622234, 622619, 41979),
  (828609, 829213, 14553),
  (134086, 134192, 187153),
  (832514, 833176, 19102),
  (1219453, 1220081, 32940),
  (499570, 499843, 31007),
  (1212187, 1212685, 28209),
  (104324, 104986, 21405)]

private def score19 (w : Nat) : Nat :=
  Nat.add (share w 996065 996285 56485) (Nat.add (share w 1209266 1209712 42654) (Nat.add (share w 507876 508023 35542) (Nat.add (share w 989005 989180 54671) (Nat.add (share w 1071586 1071692 138919) (Nat.add (share w 991939 992142 83962) (Nat.add (share w 850335 850723 51854) (Nat.add (share w 504907 505103 105662) (Nat.add (share w 818868 819321 33059) (Nat.add (share w 623691 624100 33383) (Nat.add (share w 1200505 1200794 14090) (Nat.add (share w 620037 620390 48278) (Nat.add (share w 1009086 1009235 122223) (Nat.add (share w 614909 615182 83116) (Nat.add (share w 101348 102065 24458) (Nat.add (share w 65633 67019 18712) (Nat.add (share w 846356 846808 41051) (Nat.add (share w 1210681 1211152 30100) (Nat.add (share w 808117 808404 20965) (Nat.add (share w 1207757 1208176 57318) (Nat.add (share w 820832 821271 43046) (Nat.add (share w 113252 113748 12870) (Nat.add (share w 71586 72860 22580) (Nat.add (share w 89443 90383 7669) (Nat.add (share w 512597 512741 57992) (Nat.add (share w 622234 622619 41979) (Nat.add (share w 828609 829213 14553) (Nat.add (share w 134086 134192 187153) (Nat.add (share w 832514 833176 19102) (Nat.add (share w 1219453 1220081 32940) (Nat.add (share w 499570 499843 31007) (Nat.add (share w 1212187 1212685 28209) (Nat.add (share w 104324 104986 21405) (0)))))))))))))))))))))))))))))))))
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
private theorem ws19_17 : testFn score19 (19999 * 19 * total ps19) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_18 : testFn score19 (19999 * 19 * total ps19) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_19 : testFn score19 (19999 * 19 * total ps19) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_20 : testFn score19 (19999 * 19 * total ps19) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_21 : testFn score19 (19999 * 19 * total ps19) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_22 : testFn score19 (19999 * 19 * total ps19) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_23 : testFn score19 (19999 * 19 * total ps19) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_24 : testFn score19 (19999 * 19 * total ps19) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws19_25 : testFn score19 (19999 * 19 * total ps19) 9601 327 = true := by
  decide +kernel

private theorem weights19 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9927) :
    100000 * partialSum w ps19 ≤ 19999 * (19 * w * total ps19) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps19 score19 (total ps19) score19_eq 1 384 w ws19_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps19 score19 (total ps19) score19_eq 385 384 w ws19_1 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 769 384 w ws19_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps19 score19 (total ps19) score19_eq 1153 384 w ws19_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps19 score19 (total ps19) score19_eq 1537 384 w ws19_4 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 1921 384 w ws19_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps19 score19 (total ps19) score19_eq 2305 384 w ws19_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps19 score19 (total ps19) score19_eq 2689 384 w ws19_7 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 3073 384 w ws19_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps19 score19 (total ps19) score19_eq 3457 384 w ws19_9 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 3841 384 w ws19_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps19 score19 (total ps19) score19_eq 4225 384 w ws19_11 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 4609 384 w ws19_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps19 score19 (total ps19) score19_eq 4993 384 w ws19_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps19 score19 (total ps19) score19_eq 5377 384 w ws19_14 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 5761 384 w ws19_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps19 score19 (total ps19) score19_eq 6145 384 w ws19_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps19 score19 (total ps19) score19_eq 6529 384 w ws19_17 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 6913 384 w ws19_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps19 score19 (total ps19) score19_eq 7297 384 w ws19_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps19 score19 (total ps19) score19_eq 7681 384 w ws19_20 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 8065 384 w ws19_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps19 score19 (total ps19) score19_eq 8449 384 w ws19_22 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 8833 384 w ws19_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps19 score19 (total ps19) score19_eq 9217 384 w ws19_24 (by omega) (by omega)
          · exact windowFn ps19 score19 (total ps19) score19_eq 9601 327 w ws19_25 (by omega) (by omega)

private theorem group19 {M : Nat} (hlo : 846 ≤ M) (hhi : M ≤ 850) : Target M := by
  have hpieces : checkPieces 840 17 ps19 = true := by decide +kernel
  refine assemble (W := 9927) (by decide) (by decide +kernel) hpieces ?_ ?_ weights19 ?_
  · omega
  · omega
  · decide +kernel

private def ps20 : Pieces :=
  [(1206549, 1206944, 16446),
  (1212363, 1212862, 31455),
  (852227, 852582, 33524),
  (501927, 502170, 38132),
  (617150, 617456, 88035),
  (109624, 110183, 33965),
  (133292, 133412, 59613),
  (991986, 992188, 42508),
  (849269, 849672, 38242),
  (80038, 81147, 6829),
  (1213858, 1214383, 54587),
  (634749, 635044, 60132),
  (818969, 819370, 30117),
  (112582, 113087, 32513),
  (997820, 998078, 16194),
  (619340, 619679, 57455),
  (1007839, 1008005, 77613),
  (1215270, 1215820, 24590),
  (848265, 848684, 18768),
  (850215, 850602, 43884),
  (844312, 844794, 46613),
  (506634, 506839, 51034),
  (493153, 493343, 91420),
  (620783, 621146, 80937),
  (998992, 999255, 51569),
  (994903, 995133, 63070),
  (819921, 820387, 28533),
  (1210955, 1211428, 31954),
  (1209456, 1209903, 44666),
  (88914, 89858, 31653),
  (85955, 86955, 27140),
  (495492, 495712, 41751)]

private def score20 (w : Nat) : Nat :=
  Nat.add (share w 1206549 1206944 16446) (Nat.add (share w 1212363 1212862 31455) (Nat.add (share w 852227 852582 33524) (Nat.add (share w 501927 502170 38132) (Nat.add (share w 617150 617456 88035) (Nat.add (share w 109624 110183 33965) (Nat.add (share w 133292 133412 59613) (Nat.add (share w 991986 992188 42508) (Nat.add (share w 849269 849672 38242) (Nat.add (share w 80038 81147 6829) (Nat.add (share w 1213858 1214383 54587) (Nat.add (share w 634749 635044 60132) (Nat.add (share w 818969 819370 30117) (Nat.add (share w 112582 113087 32513) (Nat.add (share w 997820 998078 16194) (Nat.add (share w 619340 619679 57455) (Nat.add (share w 1007839 1008005 77613) (Nat.add (share w 1215270 1215820 24590) (Nat.add (share w 848265 848684 18768) (Nat.add (share w 850215 850602 43884) (Nat.add (share w 844312 844794 46613) (Nat.add (share w 506634 506839 51034) (Nat.add (share w 493153 493343 91420) (Nat.add (share w 620783 621146 80937) (Nat.add (share w 998992 999255 51569) (Nat.add (share w 994903 995133 63070) (Nat.add (share w 819921 820387 28533) (Nat.add (share w 1210955 1211428 31954) (Nat.add (share w 1209456 1209903 44666) (Nat.add (share w 88914 89858 31653) (Nat.add (share w 85955 86955 27140) (Nat.add (share w 495492 495712 41751) (0))))))))))))))))))))))))))))))))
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
private theorem ws20_17 : testFn score20 (19999 * 19 * total ps20) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_18 : testFn score20 (19999 * 19 * total ps20) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_19 : testFn score20 (19999 * 19 * total ps20) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_20 : testFn score20 (19999 * 19 * total ps20) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_21 : testFn score20 (19999 * 19 * total ps20) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws20_22 : testFn score20 (19999 * 19 * total ps20) 8449 115 = true := by
  decide +kernel

private theorem weights20 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8563) :
    100000 * partialSum w ps20 ≤ 19999 * (19 * w * total ps20) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps20 score20 (total ps20) score20_eq 1 384 w ws20_0 (by omega) (by omega)
        · exact windowFn ps20 score20 (total ps20) score20_eq 385 384 w ws20_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps20 score20 (total ps20) score20_eq 769 384 w ws20_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps20 score20 (total ps20) score20_eq 1153 384 w ws20_3 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 1537 384 w ws20_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps20 score20 (total ps20) score20_eq 1921 384 w ws20_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps20 score20 (total ps20) score20_eq 2305 384 w ws20_6 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 2689 384 w ws20_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps20 score20 (total ps20) score20_eq 3073 384 w ws20_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps20 score20 (total ps20) score20_eq 3457 384 w ws20_9 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 3841 384 w ws20_10 (by omega) (by omega)
  · by_cases hsplit : w < 6529
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4609
        · exact windowFn ps20 score20 (total ps20) score20_eq 4225 384 w ws20_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps20 score20 (total ps20) score20_eq 4609 384 w ws20_12 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 4993 384 w ws20_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps20 score20 (total ps20) score20_eq 5377 384 w ws20_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps20 score20 (total ps20) score20_eq 5761 384 w ws20_15 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 6145 384 w ws20_16 (by omega) (by omega)
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · exact windowFn ps20 score20 (total ps20) score20_eq 6529 384 w ws20_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps20 score20 (total ps20) score20_eq 6913 384 w ws20_18 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 7297 384 w ws20_19 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · exact windowFn ps20 score20 (total ps20) score20_eq 7681 384 w ws20_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps20 score20 (total ps20) score20_eq 8065 384 w ws20_21 (by omega) (by omega)
          · exact windowFn ps20 score20 (total ps20) score20_eq 8449 115 w ws20_22 (by omega) (by omega)

private theorem group20 {M : Nat} (hlo : 851 ≤ M) (hhi : M ≤ 855) : Target M := by
  have hpieces : checkPieces 845 17 ps20 = true := by decide +kernel
  refine assemble (W := 8563) (by decide) (by decide +kernel) hpieces ?_ ?_ weights20 ?_
  · omega
  · omega
  · decide +kernel

private def ps21 : Pieces :=
  [(510120, 510288, 33502),
  (819019, 819469, 50655),
  (633215, 633528, 22064),
  (85449, 86453, 23498),
  (1225586, 1226315, 18609),
  (993224, 993397, 49444),
  (617935, 618251, 38273),
  (1214025, 1214551, 36710),
  (1212624, 1213123, 68393),
  (132508, 132642, 101603),
  (622259, 622642, 53127),
  (504850, 505044, 80263),
  (827699, 828282, 16444),
  (992032, 992234, 98350),
  (111920, 112434, 27614),
  (509522, 509696, 79167),
  (850155, 850542, 20219),
  (82508, 83566, 28472),
  (843281, 843778, 21728),
  (1202465, 1202786, 40920),
  (627353, 627741, 19039),
  (1205355, 1205727, 28812),
  (820962, 821441, 19594),
  (823852, 824376, 28413),
  (505443, 505628, 49259),
  (636145, 636421, 84996),
  (998998, 999259, 42567),
  (67802, 69132, 24129),
  (821912, 822407, 36010),
  (629567, 629905, 48048),
  (1206850, 1207248, 22972),
  (844273, 844755, 14306),
  (1007793, 1007958, 99287)]

private def score21 (w : Nat) : Nat :=
  Nat.add (share w 510120 510288 33502) (Nat.add (share w 819019 819469 50655) (Nat.add (share w 633215 633528 22064) (Nat.add (share w 85449 86453 23498) (Nat.add (share w 1225586 1226315 18609) (Nat.add (share w 993224 993397 49444) (Nat.add (share w 617935 618251 38273) (Nat.add (share w 1214025 1214551 36710) (Nat.add (share w 1212624 1213123 68393) (Nat.add (share w 132508 132642 101603) (Nat.add (share w 622259 622642 53127) (Nat.add (share w 504850 505044 80263) (Nat.add (share w 827699 828282 16444) (Nat.add (share w 992032 992234 98350) (Nat.add (share w 111920 112434 27614) (Nat.add (share w 509522 509696 79167) (Nat.add (share w 850155 850542 20219) (Nat.add (share w 82508 83566 28472) (Nat.add (share w 843281 843778 21728) (Nat.add (share w 1202465 1202786 40920) (Nat.add (share w 627353 627741 19039) (Nat.add (share w 1205355 1205727 28812) (Nat.add (share w 820962 821441 19594) (Nat.add (share w 823852 824376 28413) (Nat.add (share w 505443 505628 49259) (Nat.add (share w 636145 636421 84996) (Nat.add (share w 998998 999259 42567) (Nat.add (share w 67802 69132 24129) (Nat.add (share w 821912 822407 36010) (Nat.add (share w 629567 629905 48048) (Nat.add (share w 1206850 1207248 22972) (Nat.add (share w 844273 844755 14306) (Nat.add (share w 1007793 1007958 99287) (0)))))))))))))))))))))))))))))))))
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
private theorem ws21_18 : testFn score21 (19999 * 19 * total ps21) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_19 : testFn score21 (19999 * 19 * total ps21) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_20 : testFn score21 (19999 * 19 * total ps21) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_21 : testFn score21 (19999 * 19 * total ps21) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws21_22 : testFn score21 (19999 * 19 * total ps21) 8449 311 = true := by
  decide +kernel

private theorem weights21 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8759) :
    100000 * partialSum w ps21 ≤ 19999 * (19 * w * total ps21) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps21 score21 (total ps21) score21_eq 1 384 w ws21_0 (by omega) (by omega)
        · exact windowFn ps21 score21 (total ps21) score21_eq 385 384 w ws21_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps21 score21 (total ps21) score21_eq 769 384 w ws21_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps21 score21 (total ps21) score21_eq 1153 384 w ws21_3 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 1537 384 w ws21_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps21 score21 (total ps21) score21_eq 1921 384 w ws21_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps21 score21 (total ps21) score21_eq 2305 384 w ws21_6 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 2689 384 w ws21_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps21 score21 (total ps21) score21_eq 3073 384 w ws21_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps21 score21 (total ps21) score21_eq 3457 384 w ws21_9 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 3841 384 w ws21_10 (by omega) (by omega)
  · by_cases hsplit : w < 6529
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4609
        · exact windowFn ps21 score21 (total ps21) score21_eq 4225 384 w ws21_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps21 score21 (total ps21) score21_eq 4609 384 w ws21_12 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 4993 384 w ws21_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps21 score21 (total ps21) score21_eq 5377 384 w ws21_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps21 score21 (total ps21) score21_eq 5761 384 w ws21_15 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 6145 384 w ws21_16 (by omega) (by omega)
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · exact windowFn ps21 score21 (total ps21) score21_eq 6529 384 w ws21_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps21 score21 (total ps21) score21_eq 6913 384 w ws21_18 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 7297 384 w ws21_19 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · exact windowFn ps21 score21 (total ps21) score21_eq 7681 384 w ws21_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps21 score21 (total ps21) score21_eq 8065 384 w ws21_21 (by omega) (by omega)
          · exact windowFn ps21 score21 (total ps21) score21_eq 8449 311 w ws21_22 (by omega) (by omega)

private theorem group21 {M : Nat} (hlo : 856 ≤ M) (hhi : M ≤ 860) : Target M := by
  have hpieces : checkPieces 850 17 ps21 = true := by decide +kernel
  refine assemble (W := 8759) (by decide) (by decide +kernel) hpieces ?_ ?_ weights21 ?_
  · omega
  · omega
  · decide +kernel

private def ps22 : Pieces :=
  [(833488, 834140, 14541),
  (627342, 627728, 26908),
  (508332, 508469, 46303),
  (489783, 489928, 16995),
  (498999, 499262, 32672),
  (99570, 100308, 8488),
  (986311, 986459, 55396),
  (996696, 996922, 41144),
  (131733, 131881, 81499),
  (1202792, 1203117, 60069),
  (96646, 97437, 13171),
  (355233, 355324, 116723),
  (639011, 639249, 57976),
  (830612, 831235, 38834),
  (854880, 855187, 17122),
  (1212795, 1213296, 51273),
  (87874, 88827, 17915),
  (79102, 80216, 29742),
  (1199922, 1200196, 64169),
  (1008926, 1009075, 127260),
  (852958, 853297, 34535),
  (354007, 354086, 236776),
  (494405, 494608, 105183),
  (814306, 814682, 55539),
  (1224290, 1224992, 12797),
  (108342, 108918, 34797),
  (1238657, 1239612, 12572),
  (850037, 850423, 42675),
  (995549, 995757, 15401),
  (70330, 71605, 10250),
  (629524, 629883, 39648),
  (994962, 995190, 76909),
  (807623, 807897, 43820),
  (1225754, 1226481, 22307),
  (625154, 625566, 37374),
  (633176, 633488, 28770)]

private def score22 (w : Nat) : Nat :=
  Nat.add (share w 833488 834140 14541) (Nat.add (share w 627342 627728 26908) (Nat.add (share w 508332 508469 46303) (Nat.add (share w 489783 489928 16995) (Nat.add (share w 498999 499262 32672) (Nat.add (share w 99570 100308 8488) (Nat.add (share w 986311 986459 55396) (Nat.add (share w 996696 996922 41144) (Nat.add (share w 131733 131881 81499) (Nat.add (share w 1202792 1203117 60069) (Nat.add (share w 96646 97437 13171) (Nat.add (share w 355233 355324 116723) (Nat.add (share w 639011 639249 57976) (Nat.add (share w 830612 831235 38834) (Nat.add (share w 854880 855187 17122) (Nat.add (share w 1212795 1213296 51273) (Nat.add (share w 87874 88827 17915) (Nat.add (share w 79102 80216 29742) (Nat.add (share w 1199922 1200196 64169) (Nat.add (share w 1008926 1009075 127260) (Nat.add (share w 852958 853297 34535) (Nat.add (share w 354007 354086 236776) (Nat.add (share w 494405 494608 105183) (Nat.add (share w 814306 814682 55539) (Nat.add (share w 1224290 1224992 12797) (Nat.add (share w 108342 108918 34797) (Nat.add (share w 1238657 1239612 12572) (Nat.add (share w 850037 850423 42675) (Nat.add (share w 995549 995757 15401) (Nat.add (share w 70330 71605 10250) (Nat.add (share w 629524 629883 39648) (Nat.add (share w 994962 995190 76909) (Nat.add (share w 807623 807897 43820) (Nat.add (share w 1225754 1226481 22307) (Nat.add (share w 625154 625566 37374) (Nat.add (share w 633176 633488 28770) (0))))))))))))))))))))))))))))))))))))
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
private theorem ws22_18 : testFn score22 (19999 * 19 * total ps22) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_19 : testFn score22 (19999 * 19 * total ps22) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_20 : testFn score22 (19999 * 19 * total ps22) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_21 : testFn score22 (19999 * 19 * total ps22) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_22 : testFn score22 (19999 * 19 * total ps22) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_23 : testFn score22 (19999 * 19 * total ps22) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_24 : testFn score22 (19999 * 19 * total ps22) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_25 : testFn score22 (19999 * 19 * total ps22) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_26 : testFn score22 (19999 * 19 * total ps22) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws22_27 : testFn score22 (19999 * 19 * total ps22) 10369 238 = true := by
  decide +kernel

private theorem weights22 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10606) :
    100000 * partialSum w ps22 ≤ 19999 * (19 * w * total ps22) := by
  by_cases hsplit : w < 5377
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps22 score22 (total ps22) score22_eq 1 384 w ws22_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps22 score22 (total ps22) score22_eq 385 384 w ws22_1 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 769 384 w ws22_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps22 score22 (total ps22) score22_eq 1153 384 w ws22_3 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 1537 384 w ws22_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps22 score22 (total ps22) score22_eq 1921 384 w ws22_5 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 2305 384 w ws22_6 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3073
        · exact windowFn ps22 score22 (total ps22) score22_eq 2689 384 w ws22_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps22 score22 (total ps22) score22_eq 3073 384 w ws22_8 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 3457 384 w ws22_9 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · by_cases hsplit : w < 4225
          · exact windowFn ps22 score22 (total ps22) score22_eq 3841 384 w ws22_10 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 4225 384 w ws22_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps22 score22 (total ps22) score22_eq 4609 384 w ws22_12 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 4993 384 w ws22_13 (by omega) (by omega)
  · by_cases hsplit : w < 8065
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 5761
        · exact windowFn ps22 score22 (total ps22) score22_eq 5377 384 w ws22_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps22 score22 (total ps22) score22_eq 5761 384 w ws22_15 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 6145 384 w ws22_16 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · by_cases hsplit : w < 6913
          · exact windowFn ps22 score22 (total ps22) score22_eq 6529 384 w ws22_17 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 6913 384 w ws22_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps22 score22 (total ps22) score22_eq 7297 384 w ws22_19 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 7681 384 w ws22_20 (by omega) (by omega)
    · by_cases hsplit : w < 9217
      · by_cases hsplit : w < 8449
        · exact windowFn ps22 score22 (total ps22) score22_eq 8065 384 w ws22_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps22 score22 (total ps22) score22_eq 8449 384 w ws22_22 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 8833 384 w ws22_23 (by omega) (by omega)
      · by_cases hsplit : w < 9985
        · by_cases hsplit : w < 9601
          · exact windowFn ps22 score22 (total ps22) score22_eq 9217 384 w ws22_24 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 9601 384 w ws22_25 (by omega) (by omega)
        · by_cases hsplit : w < 10369
          · exact windowFn ps22 score22 (total ps22) score22_eq 9985 384 w ws22_26 (by omega) (by omega)
          · exact windowFn ps22 score22 (total ps22) score22_eq 10369 238 w ws22_27 (by omega) (by omega)

private theorem group22 {M : Nat} (hlo : 861 ≤ M) (hhi : M ≤ 865) : Target M := by
  have hpieces : checkPieces 855 17 ps22 = true := by decide +kernel
  refine assemble (W := 10606) (by decide) (by decide +kernel) hpieces ?_ ?_ weights22 ?_
  · omega
  · omega
  · decide +kernel

private def ps23 : Pieces :=
  [(1230174, 1230973, 17194),
  (989257, 989431, 35967),
  (1224466, 1225166, 16980),
  (412995, 413142, 74529),
  (806787, 807048, 37231),
  (416819, 416992, 83839),
  (504794, 504986, 121716),
  (93177, 94027, 33981),
  (1002470, 1002706, 27861),
  (494437, 494639, 68562),
  (1207342, 1207744, 62469),
  (1211579, 1212056, 43035),
  (72828, 74050, 16742),
  (633138, 633411, 58551),
  (613735, 613984, 65052),
  (87363, 88320, 13308),
  (509412, 509585, 94091),
  (78642, 79758, 19249),
  (98991, 99735, 22097),
  (827776, 828335, 18910),
  (499580, 499847, 76266),
  (355249, 355339, 138319),
  (819215, 819614, 47580),
  (849921, 850306, 48324),
  (133874, 133982, 157559),
  (809648, 809951, 76437),
  (631671, 632000, 30230),
  (1218758, 1219359, 16160),
  (858622, 858868, 25692),
  (626603, 626997, 41644),
  (823008, 823513, 25034),
  (1001895, 1002140, 54314),
  (630967, 631278, 19704)]

private def score23 (w : Nat) : Nat :=
  Nat.add (share w 1230174 1230973 17194) (Nat.add (share w 989257 989431 35967) (Nat.add (share w 1224466 1225166 16980) (Nat.add (share w 412995 413142 74529) (Nat.add (share w 806787 807048 37231) (Nat.add (share w 416819 416992 83839) (Nat.add (share w 504794 504986 121716) (Nat.add (share w 93177 94027 33981) (Nat.add (share w 1002470 1002706 27861) (Nat.add (share w 494437 494639 68562) (Nat.add (share w 1207342 1207744 62469) (Nat.add (share w 1211579 1212056 43035) (Nat.add (share w 72828 74050 16742) (Nat.add (share w 633138 633411 58551) (Nat.add (share w 613735 613984 65052) (Nat.add (share w 87363 88320 13308) (Nat.add (share w 509412 509585 94091) (Nat.add (share w 78642 79758 19249) (Nat.add (share w 98991 99735 22097) (Nat.add (share w 827776 828335 18910) (Nat.add (share w 499580 499847 76266) (Nat.add (share w 355249 355339 138319) (Nat.add (share w 819215 819614 47580) (Nat.add (share w 849921 850306 48324) (Nat.add (share w 133874 133982 157559) (Nat.add (share w 809648 809951 76437) (Nat.add (share w 631671 632000 30230) (Nat.add (share w 1218758 1219359 16160) (Nat.add (share w 858622 858868 25692) (Nat.add (share w 626603 626997 41644) (Nat.add (share w 823008 823513 25034) (Nat.add (share w 1001895 1002140 54314) (Nat.add (share w 630967 631278 19704) (0)))))))))))))))))))))))))))))))))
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
private theorem ws23_18 : testFn score23 (19999 * 19 * total ps23) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_19 : testFn score23 (19999 * 19 * total ps23) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_20 : testFn score23 (19999 * 19 * total ps23) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_21 : testFn score23 (19999 * 19 * total ps23) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_22 : testFn score23 (19999 * 19 * total ps23) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_23 : testFn score23 (19999 * 19 * total ps23) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_24 : testFn score23 (19999 * 19 * total ps23) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_25 : testFn score23 (19999 * 19 * total ps23) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws23_26 : testFn score23 (19999 * 19 * total ps23) 9985 374 = true := by
  decide +kernel

private theorem weights23 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10358) :
    100000 * partialSum w ps23 ≤ 19999 * (19 * w * total ps23) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps23 score23 (total ps23) score23_eq 1 384 w ws23_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps23 score23 (total ps23) score23_eq 385 384 w ws23_1 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 769 384 w ws23_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps23 score23 (total ps23) score23_eq 1153 384 w ws23_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps23 score23 (total ps23) score23_eq 1537 384 w ws23_4 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 1921 384 w ws23_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps23 score23 (total ps23) score23_eq 2305 384 w ws23_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps23 score23 (total ps23) score23_eq 2689 384 w ws23_7 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 3073 384 w ws23_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps23 score23 (total ps23) score23_eq 3457 384 w ws23_9 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 3841 384 w ws23_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps23 score23 (total ps23) score23_eq 4225 384 w ws23_11 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 4609 384 w ws23_12 (by omega) (by omega)
  · by_cases hsplit : w < 7681
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps23 score23 (total ps23) score23_eq 4993 384 w ws23_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps23 score23 (total ps23) score23_eq 5377 384 w ws23_14 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 5761 384 w ws23_15 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps23 score23 (total ps23) score23_eq 6145 384 w ws23_16 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 6529 384 w ws23_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps23 score23 (total ps23) score23_eq 6913 384 w ws23_18 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 7297 384 w ws23_19 (by omega) (by omega)
    · by_cases hsplit : w < 8833
      · by_cases hsplit : w < 8065
        · exact windowFn ps23 score23 (total ps23) score23_eq 7681 384 w ws23_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps23 score23 (total ps23) score23_eq 8065 384 w ws23_21 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 8449 384 w ws23_22 (by omega) (by omega)
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps23 score23 (total ps23) score23_eq 8833 384 w ws23_23 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 9217 384 w ws23_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps23 score23 (total ps23) score23_eq 9601 384 w ws23_25 (by omega) (by omega)
          · exact windowFn ps23 score23 (total ps23) score23_eq 9985 374 w ws23_26 (by omega) (by omega)

private theorem group23 {M : Nat} (hlo : 866 ≤ M) (hhi : M ≤ 870) : Target M := by
  have hpieces : checkPieces 860 17 ps23 = true := by decide +kernel
  refine assemble (W := 10358) (by decide) (by decide +kernel) hpieces ?_ ?_ weights23 ?_
  · omega
  · omega
  · decide +kernel

private def ps24 : Pieces :=
  [(104199, 104844, 11278),
  (1207536, 1207940, 44036),
  (815491, 815880, 34117),
  (89748, 90656, 30170),
  (614485, 614744, 65249),
  (507065, 507261, 80656),
  (622309, 622685, 40706),
  (1211841, 1212319, 15726),
  (500153, 500419, 71656),
  (625152, 625561, 48119),
  (992169, 992368, 59344),
  (1209003, 1209432, 35679),
  (615185, 615454, 41702),
  (822107, 822596, 37719),
  (86858, 87818, 12056),
  (78187, 79305, 11701),
  (496160, 496383, 43024),
  (825916, 826437, 14117),
  (69517, 70792, 14935),
  (1216059, 1216610, 46908),
  (995019, 995245, 65162),
  (613090, 613327, 49586),
  (92638, 93494, 25273),
  (820241, 820657, 27382),
  (491627, 491793, 79330),
  (824014, 824531, 40537),
  (1226030, 1226753, 15398),
  (849864, 850248, 13660),
  (816419, 816822, 33336),
  (1004180, 1004390, 40367),
  (1213218, 1213720, 44635),
  (612337, 612564, 45416),
  (133101, 133221, 124576),
  (509358, 509531, 42513),
  (814565, 814876, 31836)]

private def score24 (w : Nat) : Nat :=
  Nat.add (share w 104199 104844 11278) (Nat.add (share w 1207536 1207940 44036) (Nat.add (share w 815491 815880 34117) (Nat.add (share w 89748 90656 30170) (Nat.add (share w 614485 614744 65249) (Nat.add (share w 507065 507261 80656) (Nat.add (share w 622309 622685 40706) (Nat.add (share w 1211841 1212319 15726) (Nat.add (share w 500153 500419 71656) (Nat.add (share w 625152 625561 48119) (Nat.add (share w 992169 992368 59344) (Nat.add (share w 1209003 1209432 35679) (Nat.add (share w 615185 615454 41702) (Nat.add (share w 822107 822596 37719) (Nat.add (share w 86858 87818 12056) (Nat.add (share w 78187 79305 11701) (Nat.add (share w 496160 496383 43024) (Nat.add (share w 825916 826437 14117) (Nat.add (share w 69517 70792 14935) (Nat.add (share w 1216059 1216610 46908) (Nat.add (share w 995019 995245 65162) (Nat.add (share w 613090 613327 49586) (Nat.add (share w 92638 93494 25273) (Nat.add (share w 820241 820657 27382) (Nat.add (share w 491627 491793 79330) (Nat.add (share w 824014 824531 40537) (Nat.add (share w 1226030 1226753 15398) (Nat.add (share w 849864 850248 13660) (Nat.add (share w 816419 816822 33336) (Nat.add (share w 1004180 1004390 40367) (Nat.add (share w 1213218 1213720 44635) (Nat.add (share w 612337 612564 45416) (Nat.add (share w 133101 133221 124576) (Nat.add (share w 509358 509531 42513) (Nat.add (share w 814565 814876 31836) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws24_18 : testFn score24 (19999 * 19 * total ps24) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_19 : testFn score24 (19999 * 19 * total ps24) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_20 : testFn score24 (19999 * 19 * total ps24) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_21 : testFn score24 (19999 * 19 * total ps24) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws24_22 : testFn score24 (19999 * 19 * total ps24) 8449 380 = true := by
  decide +kernel

private theorem weights24 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8828) :
    100000 * partialSum w ps24 ≤ 19999 * (19 * w * total ps24) := by
  by_cases hsplit : w < 4225
  · by_cases hsplit : w < 1921
    · by_cases hsplit : w < 769
      · by_cases hsplit : w < 385
        · exact windowFn ps24 score24 (total ps24) score24_eq 1 384 w ws24_0 (by omega) (by omega)
        · exact windowFn ps24 score24 (total ps24) score24_eq 385 384 w ws24_1 (by omega) (by omega)
      · by_cases hsplit : w < 1153
        · exact windowFn ps24 score24 (total ps24) score24_eq 769 384 w ws24_2 (by omega) (by omega)
        · by_cases hsplit : w < 1537
          · exact windowFn ps24 score24 (total ps24) score24_eq 1153 384 w ws24_3 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 1537 384 w ws24_4 (by omega) (by omega)
    · by_cases hsplit : w < 3073
      · by_cases hsplit : w < 2305
        · exact windowFn ps24 score24 (total ps24) score24_eq 1921 384 w ws24_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps24 score24 (total ps24) score24_eq 2305 384 w ws24_6 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 2689 384 w ws24_7 (by omega) (by omega)
      · by_cases hsplit : w < 3457
        · exact windowFn ps24 score24 (total ps24) score24_eq 3073 384 w ws24_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps24 score24 (total ps24) score24_eq 3457 384 w ws24_9 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 3841 384 w ws24_10 (by omega) (by omega)
  · by_cases hsplit : w < 6529
    · by_cases hsplit : w < 5377
      · by_cases hsplit : w < 4609
        · exact windowFn ps24 score24 (total ps24) score24_eq 4225 384 w ws24_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps24 score24 (total ps24) score24_eq 4609 384 w ws24_12 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 4993 384 w ws24_13 (by omega) (by omega)
      · by_cases hsplit : w < 5761
        · exact windowFn ps24 score24 (total ps24) score24_eq 5377 384 w ws24_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps24 score24 (total ps24) score24_eq 5761 384 w ws24_15 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 6145 384 w ws24_16 (by omega) (by omega)
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · exact windowFn ps24 score24 (total ps24) score24_eq 6529 384 w ws24_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps24 score24 (total ps24) score24_eq 6913 384 w ws24_18 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 7297 384 w ws24_19 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · exact windowFn ps24 score24 (total ps24) score24_eq 7681 384 w ws24_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps24 score24 (total ps24) score24_eq 8065 384 w ws24_21 (by omega) (by omega)
          · exact windowFn ps24 score24 (total ps24) score24_eq 8449 380 w ws24_22 (by omega) (by omega)

private theorem group24 {M : Nat} (hlo : 871 ≤ M) (hhi : M ≤ 875) : Target M := by
  have hpieces : checkPieces 865 17 ps24 = true := by decide +kernel
  refine assemble (W := 8828) (by decide) (by decide +kernel) hpieces ?_ ?_ weights24 ?_
  · omega
  · omega
  · decide +kernel

private def ps25 : Pieces :=
  [(633752, 634052, 27102),
  (490512, 490664, 38630),
  (509888, 510054, 27728),
  (618793, 619115, 39960),
  (509304, 509477, 71805),
  (115094, 115539, 28356),
  (628739, 629083, 32390),
  (844009, 844484, 15735),
  (997882, 998133, 63931),
  (132336, 132470, 139186),
  (822183, 822670, 34911),
  (849750, 850133, 62411),
  (1004744, 1004947, 53469),
  (613144, 613381, 51373),
  (1213467, 1213970, 28839),
  (66244, 67571, 17463),
  (838269, 838834, 11982),
  (507024, 507220, 61101),
  (1209189, 1209618, 20615),
  (89232, 90144, 13874),
  (1207824, 1208230, 38654),
  (1212014, 1212492, 16387),
  (843041, 843530, 44045),
  (1003592, 1003810, 65816),
  (627299, 627679, 35568),
  (992213, 992412, 68386),
  (74864, 76036, 26935),
  (1219111, 1219711, 30764),
  (626589, 626969, 28833),
  (112221, 112718, 40215),
  (821255, 821687, 53965),
  (999020, 999276, 40116),
  (636619, 636883, 48310),
  (1214838, 1215366, 34823),
  (1206364, 1206745, 42726)]

private def score25 (w : Nat) : Nat :=
  Nat.add (share w 633752 634052 27102) (Nat.add (share w 490512 490664 38630) (Nat.add (share w 509888 510054 27728) (Nat.add (share w 618793 619115 39960) (Nat.add (share w 509304 509477 71805) (Nat.add (share w 115094 115539 28356) (Nat.add (share w 628739 629083 32390) (Nat.add (share w 844009 844484 15735) (Nat.add (share w 997882 998133 63931) (Nat.add (share w 132336 132470 139186) (Nat.add (share w 822183 822670 34911) (Nat.add (share w 849750 850133 62411) (Nat.add (share w 1004744 1004947 53469) (Nat.add (share w 613144 613381 51373) (Nat.add (share w 1213467 1213970 28839) (Nat.add (share w 66244 67571 17463) (Nat.add (share w 838269 838834 11982) (Nat.add (share w 507024 507220 61101) (Nat.add (share w 1209189 1209618 20615) (Nat.add (share w 89232 90144 13874) (Nat.add (share w 1207824 1208230 38654) (Nat.add (share w 1212014 1212492 16387) (Nat.add (share w 843041 843530 44045) (Nat.add (share w 1003592 1003810 65816) (Nat.add (share w 627299 627679 35568) (Nat.add (share w 992213 992412 68386) (Nat.add (share w 74864 76036 26935) (Nat.add (share w 1219111 1219711 30764) (Nat.add (share w 626589 626969 28833) (Nat.add (share w 112221 112718 40215) (Nat.add (share w 821255 821687 53965) (Nat.add (share w 999020 999276 40116) (Nat.add (share w 636619 636883 48310) (Nat.add (share w 1214838 1215366 34823) (Nat.add (share w 1206364 1206745 42726) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws25_18 : testFn score25 (19999 * 19 * total ps25) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_19 : testFn score25 (19999 * 19 * total ps25) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_20 : testFn score25 (19999 * 19 * total ps25) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_21 : testFn score25 (19999 * 19 * total ps25) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_22 : testFn score25 (19999 * 19 * total ps25) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws25_23 : testFn score25 (19999 * 19 * total ps25) 8833 108 = true := by
  decide +kernel

private theorem weights25 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8940) :
    100000 * partialSum w ps25 ≤ 19999 * (19 * w * total ps25) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps25 score25 (total ps25) score25_eq 1 384 w ws25_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps25 score25 (total ps25) score25_eq 385 384 w ws25_1 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 769 384 w ws25_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps25 score25 (total ps25) score25_eq 1153 384 w ws25_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps25 score25 (total ps25) score25_eq 1537 384 w ws25_4 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 1921 384 w ws25_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps25 score25 (total ps25) score25_eq 2305 384 w ws25_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps25 score25 (total ps25) score25_eq 2689 384 w ws25_7 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 3073 384 w ws25_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps25 score25 (total ps25) score25_eq 3457 384 w ws25_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps25 score25 (total ps25) score25_eq 3841 384 w ws25_10 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 4225 384 w ws25_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps25 score25 (total ps25) score25_eq 4609 384 w ws25_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps25 score25 (total ps25) score25_eq 4993 384 w ws25_13 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 5377 384 w ws25_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps25 score25 (total ps25) score25_eq 5761 384 w ws25_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps25 score25 (total ps25) score25_eq 6145 384 w ws25_16 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 6529 384 w ws25_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps25 score25 (total ps25) score25_eq 6913 384 w ws25_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps25 score25 (total ps25) score25_eq 7297 384 w ws25_19 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 7681 384 w ws25_20 (by omega) (by omega)
      · by_cases hsplit : w < 8449
        · exact windowFn ps25 score25 (total ps25) score25_eq 8065 384 w ws25_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps25 score25 (total ps25) score25_eq 8449 384 w ws25_22 (by omega) (by omega)
          · exact windowFn ps25 score25 (total ps25) score25_eq 8833 108 w ws25_23 (by omega) (by omega)

private theorem group25 {M : Nat} (hlo : 876 ≤ M) (hhi : M ≤ 880) : Target M := by
  have hpieces : checkPieces 870 17 ps25 = true := by decide +kernel
  refine assemble (W := 8940) (by decide) (by decide +kernel) hpieces ?_ ?_ weights25 ?_
  · omega
  · omega
  · decide +kernel

private def ps26 : Pieces :=
  [(83008, 84027, 17007),
  (847753, 848166, 40183),
  (77294, 78415, 18397),
  (850607, 850975, 34598),
  (622333, 622706, 37521),
  (500151, 500414, 46809),
  (635840, 636113, 65799),
  (853461, 853784, 34595),
  (509251, 509423, 63807),
  (97294, 98056, 31469),
  (1238912, 1239849, 7705),
  (88722, 89639, 24853),
  (1206658, 1207041, 62190),
  (824108, 824621, 30124),
  (1213631, 1214135, 27484),
  (1007571, 1007734, 39757),
  (992257, 992455, 103909),
  (637964, 638209, 85822),
  (848722, 849120, 23096),
  (631579, 631874, 25389),
  (1202396, 1202706, 25251),
  (845865, 846308, 19012),
  (628005, 628359, 45298),
  (1215075, 1215603, 33991),
  (1208014, 1208421, 15022),
  (995076, 995299, 48823),
  (996770, 996992, 64074),
  (621633, 621995, 44946),
  (506984, 507179, 88864),
  (131579, 131726, 116282),
  (1216440, 1216992, 37506),
  (74437, 75609, 13035),
  (807235, 807498, 27451),
  (817564, 817979, 24894),
  (833484, 834121, 13940)]

private def score26 (w : Nat) : Nat :=
  Nat.add (share w 83008 84027 17007) (Nat.add (share w 847753 848166 40183) (Nat.add (share w 77294 78415 18397) (Nat.add (share w 850607 850975 34598) (Nat.add (share w 622333 622706 37521) (Nat.add (share w 500151 500414 46809) (Nat.add (share w 635840 636113 65799) (Nat.add (share w 853461 853784 34595) (Nat.add (share w 509251 509423 63807) (Nat.add (share w 97294 98056 31469) (Nat.add (share w 1238912 1239849 7705) (Nat.add (share w 88722 89639 24853) (Nat.add (share w 1206658 1207041 62190) (Nat.add (share w 824108 824621 30124) (Nat.add (share w 1213631 1214135 27484) (Nat.add (share w 1007571 1007734 39757) (Nat.add (share w 992257 992455 103909) (Nat.add (share w 637964 638209 85822) (Nat.add (share w 848722 849120 23096) (Nat.add (share w 631579 631874 25389) (Nat.add (share w 1202396 1202706 25251) (Nat.add (share w 845865 846308 19012) (Nat.add (share w 628005 628359 45298) (Nat.add (share w 1215075 1215603 33991) (Nat.add (share w 1208014 1208421 15022) (Nat.add (share w 995076 995299 48823) (Nat.add (share w 996770 996992 64074) (Nat.add (share w 621633 621995 44946) (Nat.add (share w 506984 507179 88864) (Nat.add (share w 131579 131726 116282) (Nat.add (share w 1216440 1216992 37506) (Nat.add (share w 74437 75609 13035) (Nat.add (share w 807235 807498 27451) (Nat.add (share w 817564 817979 24894) (Nat.add (share w 833484 834121 13940) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws26_18 : testFn score26 (19999 * 19 * total ps26) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_19 : testFn score26 (19999 * 19 * total ps26) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_20 : testFn score26 (19999 * 19 * total ps26) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_21 : testFn score26 (19999 * 19 * total ps26) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_22 : testFn score26 (19999 * 19 * total ps26) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws26_23 : testFn score26 (19999 * 19 * total ps26) 8833 1 = true := by
  decide +kernel

private theorem weights26 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 8833) :
    100000 * partialSum w ps26 ≤ 19999 * (19 * w * total ps26) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps26 score26 (total ps26) score26_eq 1 384 w ws26_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps26 score26 (total ps26) score26_eq 385 384 w ws26_1 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 769 384 w ws26_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps26 score26 (total ps26) score26_eq 1153 384 w ws26_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps26 score26 (total ps26) score26_eq 1537 384 w ws26_4 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 1921 384 w ws26_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps26 score26 (total ps26) score26_eq 2305 384 w ws26_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps26 score26 (total ps26) score26_eq 2689 384 w ws26_7 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 3073 384 w ws26_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps26 score26 (total ps26) score26_eq 3457 384 w ws26_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps26 score26 (total ps26) score26_eq 3841 384 w ws26_10 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 4225 384 w ws26_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps26 score26 (total ps26) score26_eq 4609 384 w ws26_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps26 score26 (total ps26) score26_eq 4993 384 w ws26_13 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 5377 384 w ws26_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps26 score26 (total ps26) score26_eq 5761 384 w ws26_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps26 score26 (total ps26) score26_eq 6145 384 w ws26_16 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 6529 384 w ws26_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps26 score26 (total ps26) score26_eq 6913 384 w ws26_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps26 score26 (total ps26) score26_eq 7297 384 w ws26_19 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 7681 384 w ws26_20 (by omega) (by omega)
      · by_cases hsplit : w < 8449
        · exact windowFn ps26 score26 (total ps26) score26_eq 8065 384 w ws26_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps26 score26 (total ps26) score26_eq 8449 384 w ws26_22 (by omega) (by omega)
          · exact windowFn ps26 score26 (total ps26) score26_eq 8833 1 w ws26_23 (by omega) (by omega)

private theorem group26 {M : Nat} (hlo : 881 ≤ M) (hhi : M ≤ 885) : Target M := by
  have hpieces : checkPieces 875 17 ps26 = true := by decide +kernel
  refine assemble (W := 8833) (by decide) (by decide +kernel) hpieces ?_ ?_ weights26 ?_
  · omega
  · omega
  · decide +kernel

private def ps27 : Pieces :=
  [(839152, 839696, 11308),
  (612564, 612790, 29612),
  (497354, 497588, 31645),
  (93900, 94719, 28773),
  (823250, 823714, 27385),
  (85377, 86348, 26820),
  (815790, 816177, 53530),
  (632953, 633223, 58549),
  (1208295, 1208704, 30196),
  (420127, 420256, 84291),
  (509776, 509942, 58644),
  (496224, 496445, 58721),
  (133673, 133781, 128770),
  (501282, 501534, 71532),
  (844821, 845277, 62814),
  (855264, 855557, 43537),
  (1069980, 1070066, 198949),
  (500150, 500412, 70242),
  (108105, 108670, 28348),
  (512027, 512170, 38400),
  (1226404, 1227123, 27954),
  (1209645, 1210077, 38154),
  (848618, 849014, 19580),
  (1213875, 1214379, 28367),
  (805517, 805753, 47764),
  (623053, 623433, 49861),
  (990661, 990790, 105602),
  (635791, 636013, 59254),
  (48445, 50076, 12359),
  (633673, 633931, 53672),
  (1201265, 1201555, 57291),
  (88218, 89138, 15455),
  (620259, 620599, 33413),
  (995103, 995326, 57760)]

private def score27 (w : Nat) : Nat :=
  Nat.add (share w 839152 839696 11308) (Nat.add (share w 612564 612790 29612) (Nat.add (share w 497354 497588 31645) (Nat.add (share w 93900 94719 28773) (Nat.add (share w 823250 823714 27385) (Nat.add (share w 85377 86348 26820) (Nat.add (share w 815790 816177 53530) (Nat.add (share w 632953 633223 58549) (Nat.add (share w 1208295 1208704 30196) (Nat.add (share w 420127 420256 84291) (Nat.add (share w 509776 509942 58644) (Nat.add (share w 496224 496445 58721) (Nat.add (share w 133673 133781 128770) (Nat.add (share w 501282 501534 71532) (Nat.add (share w 844821 845277 62814) (Nat.add (share w 855264 855557 43537) (Nat.add (share w 1069980 1070066 198949) (Nat.add (share w 500150 500412 70242) (Nat.add (share w 108105 108670 28348) (Nat.add (share w 512027 512170 38400) (Nat.add (share w 1226404 1227123 27954) (Nat.add (share w 1209645 1210077 38154) (Nat.add (share w 848618 849014 19580) (Nat.add (share w 1213875 1214379 28367) (Nat.add (share w 805517 805753 47764) (Nat.add (share w 623053 623433 49861) (Nat.add (share w 990661 990790 105602) (Nat.add (share w 635791 636013 59254) (Nat.add (share w 48445 50076 12359) (Nat.add (share w 633673 633931 53672) (Nat.add (share w 1201265 1201555 57291) (Nat.add (share w 88218 89138 15455) (Nat.add (share w 620259 620599 33413) (Nat.add (share w 995103 995326 57760) (0))))))))))))))))))))))))))))))))))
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
private theorem ws27_18 : testFn score27 (19999 * 19 * total ps27) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_19 : testFn score27 (19999 * 19 * total ps27) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_20 : testFn score27 (19999 * 19 * total ps27) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_21 : testFn score27 (19999 * 19 * total ps27) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_22 : testFn score27 (19999 * 19 * total ps27) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_23 : testFn score27 (19999 * 19 * total ps27) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_24 : testFn score27 (19999 * 19 * total ps27) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_25 : testFn score27 (19999 * 19 * total ps27) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_26 : testFn score27 (19999 * 19 * total ps27) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws27_27 : testFn score27 (19999 * 19 * total ps27) 10369 368 = true := by
  decide +kernel

private theorem weights27 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10736) :
    100000 * partialSum w ps27 ≤ 19999 * (19 * w * total ps27) := by
  by_cases hsplit : w < 5377
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps27 score27 (total ps27) score27_eq 1 384 w ws27_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps27 score27 (total ps27) score27_eq 385 384 w ws27_1 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 769 384 w ws27_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps27 score27 (total ps27) score27_eq 1153 384 w ws27_3 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 1537 384 w ws27_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps27 score27 (total ps27) score27_eq 1921 384 w ws27_5 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 2305 384 w ws27_6 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3073
        · exact windowFn ps27 score27 (total ps27) score27_eq 2689 384 w ws27_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps27 score27 (total ps27) score27_eq 3073 384 w ws27_8 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 3457 384 w ws27_9 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · by_cases hsplit : w < 4225
          · exact windowFn ps27 score27 (total ps27) score27_eq 3841 384 w ws27_10 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 4225 384 w ws27_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps27 score27 (total ps27) score27_eq 4609 384 w ws27_12 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 4993 384 w ws27_13 (by omega) (by omega)
  · by_cases hsplit : w < 8065
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 5761
        · exact windowFn ps27 score27 (total ps27) score27_eq 5377 384 w ws27_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps27 score27 (total ps27) score27_eq 5761 384 w ws27_15 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 6145 384 w ws27_16 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · by_cases hsplit : w < 6913
          · exact windowFn ps27 score27 (total ps27) score27_eq 6529 384 w ws27_17 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 6913 384 w ws27_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps27 score27 (total ps27) score27_eq 7297 384 w ws27_19 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 7681 384 w ws27_20 (by omega) (by omega)
    · by_cases hsplit : w < 9217
      · by_cases hsplit : w < 8449
        · exact windowFn ps27 score27 (total ps27) score27_eq 8065 384 w ws27_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps27 score27 (total ps27) score27_eq 8449 384 w ws27_22 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 8833 384 w ws27_23 (by omega) (by omega)
      · by_cases hsplit : w < 9985
        · by_cases hsplit : w < 9601
          · exact windowFn ps27 score27 (total ps27) score27_eq 9217 384 w ws27_24 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 9601 384 w ws27_25 (by omega) (by omega)
        · by_cases hsplit : w < 10369
          · exact windowFn ps27 score27 (total ps27) score27_eq 9985 384 w ws27_26 (by omega) (by omega)
          · exact windowFn ps27 score27 (total ps27) score27_eq 10369 368 w ws27_27 (by omega) (by omega)

private theorem group27 {M : Nat} (hlo : 886 ≤ M) (hhi : M ≤ 890) : Target M := by
  have hpieces : checkPieces 880 17 ps27 = true := by decide +kernel
  refine assemble (W := 10736) (by decide) (by decide +kernel) hpieces ?_ ?_ weights27 ?_
  · omega
  · omega
  · decide +kernel

private def ps28 : Pieces :=
  [(1004086, 1004293, 60573),
  (1218238, 1218813, 32784),
  (630779, 631110, 42033),
  (817722, 818135, 32605),
  (852293, 852631, 36479),
  (847607, 848018, 34477),
  (132918, 133039, 153921),
  (712438, 712534, 168141),
  (509147, 509318, 76576),
  (1209913, 1210348, 49376),
  (82070, 83094, 14585),
  (986769, 986916, 127896),
  (1202924, 1203241, 40558),
  (67946, 69221, 34860),
  (627964, 628329, 49494),
  (500711, 500967, 38345),
  (1004664, 1004864, 39499),
  (630093, 630409, 33815),
  (354500, 354581, 111987),
  (502974, 503190, 32884),
  (815907, 816235, 58543),
  (631490, 631813, 35784),
  (625149, 625548, 11351),
  (635742, 635964, 75305),
  (835363, 835964, 40817),
  (1204364, 1204704, 45748),
  (87720, 88644, 23281),
  (53821, 55347, 11530),
  (497369, 497602, 24929),
  (1008032, 1008187, 77819),
  (991238, 991376, 93310),
  (814036, 814395, 45406),
  (1208480, 1208890, 33327)]

private def score28 (w : Nat) : Nat :=
  Nat.add (share w 1004086 1004293 60573) (Nat.add (share w 1218238 1218813 32784) (Nat.add (share w 630779 631110 42033) (Nat.add (share w 817722 818135 32605) (Nat.add (share w 852293 852631 36479) (Nat.add (share w 847607 848018 34477) (Nat.add (share w 132918 133039 153921) (Nat.add (share w 712438 712534 168141) (Nat.add (share w 509147 509318 76576) (Nat.add (share w 1209913 1210348 49376) (Nat.add (share w 82070 83094 14585) (Nat.add (share w 986769 986916 127896) (Nat.add (share w 1202924 1203241 40558) (Nat.add (share w 67946 69221 34860) (Nat.add (share w 627964 628329 49494) (Nat.add (share w 500711 500967 38345) (Nat.add (share w 1004664 1004864 39499) (Nat.add (share w 630093 630409 33815) (Nat.add (share w 354500 354581 111987) (Nat.add (share w 502974 503190 32884) (Nat.add (share w 815907 816235 58543) (Nat.add (share w 631490 631813 35784) (Nat.add (share w 625149 625548 11351) (Nat.add (share w 635742 635964 75305) (Nat.add (share w 835363 835964 40817) (Nat.add (share w 1204364 1204704 45748) (Nat.add (share w 87720 88644 23281) (Nat.add (share w 53821 55347 11530) (Nat.add (share w 497369 497602 24929) (Nat.add (share w 1008032 1008187 77819) (Nat.add (share w 991238 991376 93310) (Nat.add (share w 814036 814395 45406) (Nat.add (share w 1208480 1208890 33327) (0)))))))))))))))))))))))))))))))))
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
private theorem ws28_22 : testFn score28 (19999 * 19 * total ps28) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_23 : testFn score28 (19999 * 19 * total ps28) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_24 : testFn score28 (19999 * 19 * total ps28) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_25 : testFn score28 (19999 * 19 * total ps28) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_26 : testFn score28 (19999 * 19 * total ps28) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_27 : testFn score28 (19999 * 19 * total ps28) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws28_28 : testFn score28 (19999 * 19 * total ps28) 10753 223 = true := by
  decide +kernel

private theorem weights28 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10975) :
    100000 * partialSum w ps28 ≤ 19999 * (19 * w * total ps28) := by
  by_cases hsplit : w < 5377
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps28 score28 (total ps28) score28_eq 1 384 w ws28_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps28 score28 (total ps28) score28_eq 385 384 w ws28_1 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 769 384 w ws28_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps28 score28 (total ps28) score28_eq 1153 384 w ws28_3 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 1537 384 w ws28_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps28 score28 (total ps28) score28_eq 1921 384 w ws28_5 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 2305 384 w ws28_6 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3073
        · exact windowFn ps28 score28 (total ps28) score28_eq 2689 384 w ws28_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps28 score28 (total ps28) score28_eq 3073 384 w ws28_8 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 3457 384 w ws28_9 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · by_cases hsplit : w < 4225
          · exact windowFn ps28 score28 (total ps28) score28_eq 3841 384 w ws28_10 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 4225 384 w ws28_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps28 score28 (total ps28) score28_eq 4609 384 w ws28_12 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 4993 384 w ws28_13 (by omega) (by omega)
  · by_cases hsplit : w < 8065
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 5761
        · exact windowFn ps28 score28 (total ps28) score28_eq 5377 384 w ws28_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps28 score28 (total ps28) score28_eq 5761 384 w ws28_15 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 6145 384 w ws28_16 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · by_cases hsplit : w < 6913
          · exact windowFn ps28 score28 (total ps28) score28_eq 6529 384 w ws28_17 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 6913 384 w ws28_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps28 score28 (total ps28) score28_eq 7297 384 w ws28_19 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 7681 384 w ws28_20 (by omega) (by omega)
    · by_cases hsplit : w < 9601
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps28 score28 (total ps28) score28_eq 8065 384 w ws28_21 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 8449 384 w ws28_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps28 score28 (total ps28) score28_eq 8833 384 w ws28_23 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 9217 384 w ws28_24 (by omega) (by omega)
      · by_cases hsplit : w < 10369
        · by_cases hsplit : w < 9985
          · exact windowFn ps28 score28 (total ps28) score28_eq 9601 384 w ws28_25 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 9985 384 w ws28_26 (by omega) (by omega)
        · by_cases hsplit : w < 10753
          · exact windowFn ps28 score28 (total ps28) score28_eq 10369 384 w ws28_27 (by omega) (by omega)
          · exact windowFn ps28 score28 (total ps28) score28_eq 10753 223 w ws28_28 (by omega) (by omega)

private theorem group28 {M : Nat} (hlo : 891 ≤ M) (hhi : M ≤ 895) : Target M := by
  have hpieces : checkPieces 885 17 ps28 = true := by decide +kernel
  refine assemble (W := 10975) (by decide) (by decide +kernel) hpieces ?_ ?_ weights28 ?_
  · omega
  · omega
  · decide +kernel

private def ps29 : Pieces :=
  [(846561, 846985, 32639),
  (1005766, 1005951, 80519),
  (989614, 989785, 26378),
  (830720, 831312, 17419),
  (854081, 854389, 23832),
  (418218, 418368, 41961),
  (834418, 835031, 22961),
  (414053, 414186, 67513),
  (627248, 627619, 39694),
  (1214274, 1214779, 24101),
  (714036, 714138, 132002),
  (855928, 856208, 54548),
  (630753, 631083, 27570),
  (64755, 66079, 11201),
  (618930, 619247, 35045),
  (512466, 512603, 49086),
  (1006859, 1007029, 100638),
  (1201803, 1202099, 26448),
  (850317, 850683, 35814),
  (638446, 638681, 76030),
  (618247, 618553, 45208),
  (1215616, 1216144, 51114),
  (1208755, 1209167, 42347),
  (993523, 993693, 116402),
  (845654, 846093, 41072),
  (132171, 132305, 51375),
  (92845, 93673, 34066),
  (986843, 986989, 111784),
  (90036, 90914, 23809),
  (87227, 88154, 24437),
  (818730, 819156, 18831),
  (118126, 118508, 35093),
  (1223903, 1224571, 35896),
  (617533, 617829, 31712),
  (997929, 998174, 84290)]

private def score29 (w : Nat) : Nat :=
  Nat.add (share w 846561 846985 32639) (Nat.add (share w 1005766 1005951 80519) (Nat.add (share w 989614 989785 26378) (Nat.add (share w 830720 831312 17419) (Nat.add (share w 854081 854389 23832) (Nat.add (share w 418218 418368 41961) (Nat.add (share w 834418 835031 22961) (Nat.add (share w 414053 414186 67513) (Nat.add (share w 627248 627619 39694) (Nat.add (share w 1214274 1214779 24101) (Nat.add (share w 714036 714138 132002) (Nat.add (share w 855928 856208 54548) (Nat.add (share w 630753 631083 27570) (Nat.add (share w 64755 66079 11201) (Nat.add (share w 618930 619247 35045) (Nat.add (share w 512466 512603 49086) (Nat.add (share w 1006859 1007029 100638) (Nat.add (share w 1201803 1202099 26448) (Nat.add (share w 850317 850683 35814) (Nat.add (share w 638446 638681 76030) (Nat.add (share w 618247 618553 45208) (Nat.add (share w 1215616 1216144 51114) (Nat.add (share w 1208755 1209167 42347) (Nat.add (share w 993523 993693 116402) (Nat.add (share w 845654 846093 41072) (Nat.add (share w 132171 132305 51375) (Nat.add (share w 92845 93673 34066) (Nat.add (share w 986843 986989 111784) (Nat.add (share w 90036 90914 23809) (Nat.add (share w 87227 88154 24437) (Nat.add (share w 818730 819156 18831) (Nat.add (share w 118126 118508 35093) (Nat.add (share w 1223903 1224571 35896) (Nat.add (share w 617533 617829 31712) (Nat.add (share w 997929 998174 84290) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws29_19 : testFn score29 (19999 * 19 * total ps29) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_20 : testFn score29 (19999 * 19 * total ps29) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_21 : testFn score29 (19999 * 19 * total ps29) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_22 : testFn score29 (19999 * 19 * total ps29) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_23 : testFn score29 (19999 * 19 * total ps29) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_24 : testFn score29 (19999 * 19 * total ps29) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_25 : testFn score29 (19999 * 19 * total ps29) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws29_26 : testFn score29 (19999 * 19 * total ps29) 9985 287 = true := by
  decide +kernel

private theorem weights29 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10271) :
    100000 * partialSum w ps29 ≤ 19999 * (19 * w * total ps29) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps29 score29 (total ps29) score29_eq 1 384 w ws29_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps29 score29 (total ps29) score29_eq 385 384 w ws29_1 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 769 384 w ws29_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps29 score29 (total ps29) score29_eq 1153 384 w ws29_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps29 score29 (total ps29) score29_eq 1537 384 w ws29_4 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 1921 384 w ws29_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps29 score29 (total ps29) score29_eq 2305 384 w ws29_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps29 score29 (total ps29) score29_eq 2689 384 w ws29_7 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 3073 384 w ws29_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps29 score29 (total ps29) score29_eq 3457 384 w ws29_9 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 3841 384 w ws29_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps29 score29 (total ps29) score29_eq 4225 384 w ws29_11 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 4609 384 w ws29_12 (by omega) (by omega)
  · by_cases hsplit : w < 7681
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps29 score29 (total ps29) score29_eq 4993 384 w ws29_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps29 score29 (total ps29) score29_eq 5377 384 w ws29_14 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 5761 384 w ws29_15 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps29 score29 (total ps29) score29_eq 6145 384 w ws29_16 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 6529 384 w ws29_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps29 score29 (total ps29) score29_eq 6913 384 w ws29_18 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 7297 384 w ws29_19 (by omega) (by omega)
    · by_cases hsplit : w < 8833
      · by_cases hsplit : w < 8065
        · exact windowFn ps29 score29 (total ps29) score29_eq 7681 384 w ws29_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps29 score29 (total ps29) score29_eq 8065 384 w ws29_21 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 8449 384 w ws29_22 (by omega) (by omega)
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps29 score29 (total ps29) score29_eq 8833 384 w ws29_23 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 9217 384 w ws29_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps29 score29 (total ps29) score29_eq 9601 384 w ws29_25 (by omega) (by omega)
          · exact windowFn ps29 score29 (total ps29) score29_eq 9985 287 w ws29_26 (by omega) (by omega)

private theorem group29 {M : Nat} (hlo : 896 ≤ M) (hhi : M ≤ 900) : Target M := by
  have hpieces : checkPieces 890 17 ps29 = true := by decide +kernel
  refine assemble (W := 10271) (by decide) (by decide +kernel) hpieces ?_ ?_ weights29 ?_
  · omega
  · omega
  · decide +kernel

private def ps30 : Pieces :=
  [(92326, 93159, 12083),
  (857689, 857941, 43327),
  (1005158, 1005349, 54742),
  (637675, 637919, 77442),
  (134226, 134323, 91000),
  (1203442, 1203763, 44252),
  (114673, 115113, 20464),
  (712853, 712950, 107104),
  (1005734, 1005918, 60996),
  (832563, 833186, 7379),
  (1071576, 1071677, 128664),
  (414525, 414664, 57781),
  (1226819, 1227531, 12295),
  (817928, 818288, 18301),
  (117466, 117857, 35898),
  (72773, 73949, 13277),
  (86740, 87671, 15173),
  (842781, 843262, 39244),
  (625147, 625541, 22783),
  (613457, 613692, 63777),
  (89533, 90415, 14806),
  (67187, 68461, 18914),
  (495740, 495951, 46065),
  (995745, 995946, 64310),
  (1211684, 1212143, 41734),
  (1207609, 1208000, 52852),
  (986915, 987061, 83985),
  (505734, 505905, 52084),
  (990815, 990944, 106120),
  (805976, 806214, 52900),
  (1003492, 1003705, 22028),
  (856732, 856998, 42330),
  (1206189, 1206556, 41499),
  (836268, 836847, 38305),
  (995184, 995404, 69550),
  (627938, 628285, 51293),
  (1232307, 1233112, 27316),
  (811476, 811795, 40726)]

private def score30 (w : Nat) : Nat :=
  Nat.add (share w 92326 93159 12083) (Nat.add (share w 857689 857941 43327) (Nat.add (share w 1005158 1005349 54742) (Nat.add (share w 637675 637919 77442) (Nat.add (share w 134226 134323 91000) (Nat.add (share w 1203442 1203763 44252) (Nat.add (share w 114673 115113 20464) (Nat.add (share w 712853 712950 107104) (Nat.add (share w 1005734 1005918 60996) (Nat.add (share w 832563 833186 7379) (Nat.add (share w 1071576 1071677 128664) (Nat.add (share w 414525 414664 57781) (Nat.add (share w 1226819 1227531 12295) (Nat.add (share w 817928 818288 18301) (Nat.add (share w 117466 117857 35898) (Nat.add (share w 72773 73949 13277) (Nat.add (share w 86740 87671 15173) (Nat.add (share w 842781 843262 39244) (Nat.add (share w 625147 625541 22783) (Nat.add (share w 613457 613692 63777) (Nat.add (share w 89533 90415 14806) (Nat.add (share w 67187 68461 18914) (Nat.add (share w 495740 495951 46065) (Nat.add (share w 995745 995946 64310) (Nat.add (share w 1211684 1212143 41734) (Nat.add (share w 1207609 1208000 52852) (Nat.add (share w 986915 987061 83985) (Nat.add (share w 505734 505905 52084) (Nat.add (share w 990815 990944 106120) (Nat.add (share w 805976 806214 52900) (Nat.add (share w 1003492 1003705 22028) (Nat.add (share w 856732 856998 42330) (Nat.add (share w 1206189 1206556 41499) (Nat.add (share w 836268 836847 38305) (Nat.add (share w 995184 995404 69550) (Nat.add (share w 627938 628285 51293) (Nat.add (share w 1232307 1233112 27316) (Nat.add (share w 811476 811795 40726) (0))))))))))))))))))))))))))))))))))))))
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
private theorem ws30_23 : testFn score30 (19999 * 19 * total ps30) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_24 : testFn score30 (19999 * 19 * total ps30) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_25 : testFn score30 (19999 * 19 * total ps30) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_26 : testFn score30 (19999 * 19 * total ps30) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_27 : testFn score30 (19999 * 19 * total ps30) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws30_28 : testFn score30 (19999 * 19 * total ps30) 10753 255 = true := by
  decide +kernel

private theorem weights30 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11007) :
    100000 * partialSum w ps30 ≤ 19999 * (19 * w * total ps30) := by
  by_cases hsplit : w < 5377
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps30 score30 (total ps30) score30_eq 1 384 w ws30_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps30 score30 (total ps30) score30_eq 385 384 w ws30_1 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 769 384 w ws30_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps30 score30 (total ps30) score30_eq 1153 384 w ws30_3 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 1537 384 w ws30_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps30 score30 (total ps30) score30_eq 1921 384 w ws30_5 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 2305 384 w ws30_6 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3073
        · exact windowFn ps30 score30 (total ps30) score30_eq 2689 384 w ws30_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps30 score30 (total ps30) score30_eq 3073 384 w ws30_8 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 3457 384 w ws30_9 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · by_cases hsplit : w < 4225
          · exact windowFn ps30 score30 (total ps30) score30_eq 3841 384 w ws30_10 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 4225 384 w ws30_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps30 score30 (total ps30) score30_eq 4609 384 w ws30_12 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 4993 384 w ws30_13 (by omega) (by omega)
  · by_cases hsplit : w < 8065
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 5761
        · exact windowFn ps30 score30 (total ps30) score30_eq 5377 384 w ws30_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps30 score30 (total ps30) score30_eq 5761 384 w ws30_15 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 6145 384 w ws30_16 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · by_cases hsplit : w < 6913
          · exact windowFn ps30 score30 (total ps30) score30_eq 6529 384 w ws30_17 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 6913 384 w ws30_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps30 score30 (total ps30) score30_eq 7297 384 w ws30_19 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 7681 384 w ws30_20 (by omega) (by omega)
    · by_cases hsplit : w < 9601
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps30 score30 (total ps30) score30_eq 8065 384 w ws30_21 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 8449 384 w ws30_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps30 score30 (total ps30) score30_eq 8833 384 w ws30_23 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 9217 384 w ws30_24 (by omega) (by omega)
      · by_cases hsplit : w < 10369
        · by_cases hsplit : w < 9985
          · exact windowFn ps30 score30 (total ps30) score30_eq 9601 384 w ws30_25 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 9985 384 w ws30_26 (by omega) (by omega)
        · by_cases hsplit : w < 10753
          · exact windowFn ps30 score30 (total ps30) score30_eq 10369 384 w ws30_27 (by omega) (by omega)
          · exact windowFn ps30 score30 (total ps30) score30_eq 10753 255 w ws30_28 (by omega) (by omega)

private theorem group30 {M : Nat} (hlo : 901 ≤ M) (hhi : M ≤ 905) : Target M := by
  have hpieces : checkPieces 895 17 ps30 = true := by decide +kernel
  refine assemble (W := 11007) (by decide) (by decide +kernel) hpieces ?_ ?_ weights30 ?_
  · omega
  · omega
  · decide +kernel

private def ps31 : Pieces :=
  [(1218724, 1219298, 23221),
  (619686, 620009, 44680),
  (504581, 504769, 19833),
  (808887, 809166, 25950),
  (820713, 821163, 36671),
  (1214664, 1215170, 40245),
  (863077, 863244, 19232),
  (72369, 73546, 10498),
  (417273, 417432, 56684),
  (711684, 711775, 89236),
  (614227, 614472, 68136),
  (1205062, 1205409, 25199),
  (817084, 817481, 25209),
  (89036, 89921, 30809),
  (119591, 119943, 18625),
  (819816, 820253, 42580),
  (834404, 835009, 7256),
  (1225581, 1226269, 38794),
  (986987, 987133, 41563),
  (1010135, 1010261, 80035),
  (511761, 511904, 89369),
  (114036, 114485, 36076),
  (358480, 358563, 159278),
  (1209205, 1209620, 46261),
  (1005130, 1005320, 43843),
  (827109, 827631, 46098),
  (501809, 502039, 16003),
  (77924, 79004, 34836),
  (995211, 995429, 73698),
  (622415, 622777, 37751),
  (620363, 620696, 45616),
  (1011258, 1011368, 93648),
  (496307, 496524, 36012),
  (989728, 989898, 62412),
  (848262, 848655, 40656),
  (1203747, 1204071, 36033),
  (1071969, 1072066, 100802),
  (1000147, 1000403, 41158)]

private def score31 (w : Nat) : Nat :=
  Nat.add (share w 1218724 1219298 23221) (Nat.add (share w 619686 620009 44680) (Nat.add (share w 504581 504769 19833) (Nat.add (share w 808887 809166 25950) (Nat.add (share w 820713 821163 36671) (Nat.add (share w 1214664 1215170 40245) (Nat.add (share w 863077 863244 19232) (Nat.add (share w 72369 73546 10498) (Nat.add (share w 417273 417432 56684) (Nat.add (share w 711684 711775 89236) (Nat.add (share w 614227 614472 68136) (Nat.add (share w 1205062 1205409 25199) (Nat.add (share w 817084 817481 25209) (Nat.add (share w 89036 89921 30809) (Nat.add (share w 119591 119943 18625) (Nat.add (share w 819816 820253 42580) (Nat.add (share w 834404 835009 7256) (Nat.add (share w 1225581 1226269 38794) (Nat.add (share w 986987 987133 41563) (Nat.add (share w 1010135 1010261 80035) (Nat.add (share w 511761 511904 89369) (Nat.add (share w 114036 114485 36076) (Nat.add (share w 358480 358563 159278) (Nat.add (share w 1209205 1209620 46261) (Nat.add (share w 1005130 1005320 43843) (Nat.add (share w 827109 827631 46098) (Nat.add (share w 501809 502039 16003) (Nat.add (share w 77924 79004 34836) (Nat.add (share w 995211 995429 73698) (Nat.add (share w 622415 622777 37751) (Nat.add (share w 620363 620696 45616) (Nat.add (share w 1011258 1011368 93648) (Nat.add (share w 496307 496524 36012) (Nat.add (share w 989728 989898 62412) (Nat.add (share w 848262 848655 40656) (Nat.add (share w 1203747 1204071 36033) (Nat.add (share w 1071969 1072066 100802) (Nat.add (share w 1000147 1000403 41158) (0))))))))))))))))))))))))))))))))))))))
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
private theorem ws31_22 : testFn score31 (19999 * 19 * total ps31) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_23 : testFn score31 (19999 * 19 * total ps31) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_24 : testFn score31 (19999 * 19 * total ps31) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_25 : testFn score31 (19999 * 19 * total ps31) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_26 : testFn score31 (19999 * 19 * total ps31) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_27 : testFn score31 (19999 * 19 * total ps31) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws31_28 : testFn score31 (19999 * 19 * total ps31) 10753 201 = true := by
  decide +kernel

private theorem weights31 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10953) :
    100000 * partialSum w ps31 ≤ 19999 * (19 * w * total ps31) := by
  by_cases hsplit : w < 5377
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps31 score31 (total ps31) score31_eq 1 384 w ws31_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps31 score31 (total ps31) score31_eq 385 384 w ws31_1 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 769 384 w ws31_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps31 score31 (total ps31) score31_eq 1153 384 w ws31_3 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 1537 384 w ws31_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps31 score31 (total ps31) score31_eq 1921 384 w ws31_5 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 2305 384 w ws31_6 (by omega) (by omega)
    · by_cases hsplit : w < 3841
      · by_cases hsplit : w < 3073
        · exact windowFn ps31 score31 (total ps31) score31_eq 2689 384 w ws31_7 (by omega) (by omega)
        · by_cases hsplit : w < 3457
          · exact windowFn ps31 score31 (total ps31) score31_eq 3073 384 w ws31_8 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 3457 384 w ws31_9 (by omega) (by omega)
      · by_cases hsplit : w < 4609
        · by_cases hsplit : w < 4225
          · exact windowFn ps31 score31 (total ps31) score31_eq 3841 384 w ws31_10 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 4225 384 w ws31_11 (by omega) (by omega)
        · by_cases hsplit : w < 4993
          · exact windowFn ps31 score31 (total ps31) score31_eq 4609 384 w ws31_12 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 4993 384 w ws31_13 (by omega) (by omega)
  · by_cases hsplit : w < 8065
    · by_cases hsplit : w < 6529
      · by_cases hsplit : w < 5761
        · exact windowFn ps31 score31 (total ps31) score31_eq 5377 384 w ws31_14 (by omega) (by omega)
        · by_cases hsplit : w < 6145
          · exact windowFn ps31 score31 (total ps31) score31_eq 5761 384 w ws31_15 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 6145 384 w ws31_16 (by omega) (by omega)
      · by_cases hsplit : w < 7297
        · by_cases hsplit : w < 6913
          · exact windowFn ps31 score31 (total ps31) score31_eq 6529 384 w ws31_17 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 6913 384 w ws31_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps31 score31 (total ps31) score31_eq 7297 384 w ws31_19 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 7681 384 w ws31_20 (by omega) (by omega)
    · by_cases hsplit : w < 9601
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps31 score31 (total ps31) score31_eq 8065 384 w ws31_21 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 8449 384 w ws31_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps31 score31 (total ps31) score31_eq 8833 384 w ws31_23 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 9217 384 w ws31_24 (by omega) (by omega)
      · by_cases hsplit : w < 10369
        · by_cases hsplit : w < 9985
          · exact windowFn ps31 score31 (total ps31) score31_eq 9601 384 w ws31_25 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 9985 384 w ws31_26 (by omega) (by omega)
        · by_cases hsplit : w < 10753
          · exact windowFn ps31 score31 (total ps31) score31_eq 10369 384 w ws31_27 (by omega) (by omega)
          · exact windowFn ps31 score31 (total ps31) score31_eq 10753 201 w ws31_28 (by omega) (by omega)

private theorem group31 {M : Nat} (hlo : 906 ≤ M) (hhi : M ≤ 910) : Target M := by
  have hpieces : checkPieces 900 17 ps31 = true := by decide +kernel
  refine assemble (W := 10953) (by decide) (by decide +kernel) hpieces ?_ ?_ weights31 ?_
  · omega
  · omega
  · decide +kernel

private def ps32 : Pieces :=
  [(989784, 989954, 122808),
  (1210784, 1211223, 45832),
  (639616, 639834, 14301),
  (1209383, 1209799, 32925),
  (826230, 826756, 25118),
  (1213498, 1213982, 19173),
  (495247, 495449, 74528),
  (801774, 801949, 41652),
  (96831, 97577, 23689),
  (627899, 628257, 37900),
  (838998, 839530, 27106),
  (819904, 820296, 72788),
  (132743, 132864, 121697),
  (623782, 624164, 35550),
  (1216213, 1216742, 41489),
  (493063, 493239, 93162),
  (992510, 992704, 41718),
  (1233839, 1234661, 13188),
  (996343, 996551, 52709),
  (497426, 497655, 46377),
  (835316, 835904, 16784),
  (623103, 623475, 42611),
  (94069, 94862, 26611),
  (612889, 613114, 64069),
  (91306, 92148, 28295),
  (627218, 627574, 54771),
  (844517, 844965, 51616),
  (1214817, 1215324, 47241),
  (987058, 987203, 67417),
  (83019, 84004, 24384),
  (636159, 636418, 35244),
  (110643, 111149, 26447),
  (509507, 509671, 50115)]

private def score32 (w : Nat) : Nat :=
  Nat.add (share w 989784 989954 122808) (Nat.add (share w 1210784 1211223 45832) (Nat.add (share w 639616 639834 14301) (Nat.add (share w 1209383 1209799 32925) (Nat.add (share w 826230 826756 25118) (Nat.add (share w 1213498 1213982 19173) (Nat.add (share w 495247 495449 74528) (Nat.add (share w 801774 801949 41652) (Nat.add (share w 96831 97577 23689) (Nat.add (share w 627899 628257 37900) (Nat.add (share w 838998 839530 27106) (Nat.add (share w 819904 820296 72788) (Nat.add (share w 132743 132864 121697) (Nat.add (share w 623782 624164 35550) (Nat.add (share w 1216213 1216742 41489) (Nat.add (share w 493063 493239 93162) (Nat.add (share w 992510 992704 41718) (Nat.add (share w 1233839 1234661 13188) (Nat.add (share w 996343 996551 52709) (Nat.add (share w 497426 497655 46377) (Nat.add (share w 835316 835904 16784) (Nat.add (share w 623103 623475 42611) (Nat.add (share w 94069 94862 26611) (Nat.add (share w 612889 613114 64069) (Nat.add (share w 91306 92148 28295) (Nat.add (share w 627218 627574 54771) (Nat.add (share w 844517 844965 51616) (Nat.add (share w 1214817 1215324 47241) (Nat.add (share w 987058 987203 67417) (Nat.add (share w 83019 84004 24384) (Nat.add (share w 636159 636418 35244) (Nat.add (share w 110643 111149 26447) (Nat.add (share w 509507 509671 50115) (0)))))))))))))))))))))))))))))))))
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
private theorem ws32_19 : testFn score32 (19999 * 19 * total ps32) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_20 : testFn score32 (19999 * 19 * total ps32) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_21 : testFn score32 (19999 * 19 * total ps32) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_22 : testFn score32 (19999 * 19 * total ps32) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_23 : testFn score32 (19999 * 19 * total ps32) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws32_24 : testFn score32 (19999 * 19 * total ps32) 9217 110 = true := by
  decide +kernel

private theorem weights32 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9326) :
    100000 * partialSum w ps32 ≤ 19999 * (19 * w * total ps32) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps32 score32 (total ps32) score32_eq 1 384 w ws32_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps32 score32 (total ps32) score32_eq 385 384 w ws32_1 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 769 384 w ws32_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps32 score32 (total ps32) score32_eq 1153 384 w ws32_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps32 score32 (total ps32) score32_eq 1537 384 w ws32_4 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 1921 384 w ws32_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps32 score32 (total ps32) score32_eq 2305 384 w ws32_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps32 score32 (total ps32) score32_eq 2689 384 w ws32_7 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 3073 384 w ws32_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps32 score32 (total ps32) score32_eq 3457 384 w ws32_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps32 score32 (total ps32) score32_eq 3841 384 w ws32_10 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 4225 384 w ws32_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps32 score32 (total ps32) score32_eq 4609 384 w ws32_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps32 score32 (total ps32) score32_eq 4993 384 w ws32_13 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 5377 384 w ws32_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps32 score32 (total ps32) score32_eq 5761 384 w ws32_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps32 score32 (total ps32) score32_eq 6145 384 w ws32_16 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 6529 384 w ws32_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps32 score32 (total ps32) score32_eq 6913 384 w ws32_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps32 score32 (total ps32) score32_eq 7297 384 w ws32_19 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 7681 384 w ws32_20 (by omega) (by omega)
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps32 score32 (total ps32) score32_eq 8065 384 w ws32_21 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 8449 384 w ws32_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps32 score32 (total ps32) score32_eq 8833 384 w ws32_23 (by omega) (by omega)
          · exact windowFn ps32 score32 (total ps32) score32_eq 9217 110 w ws32_24 (by omega) (by omega)

private theorem group32 {M : Nat} (hlo : 911 ≤ M) (hhi : M ≤ 915) : Target M := by
  have hpieces : checkPieces 905 17 ps32 = true := by decide +kernel
  refine assemble (W := 9326) (by decide) (by decide +kernel) hpieces ?_ ?_ weights32 ?_
  · omega
  · omega
  · decide +kernel

private def ps33 : Pieces :=
  [(617026, 617308, 37162),
  (488213, 488329, 39996),
  (132013, 132147, 154593),
  (101793, 102449, 18919),
  (1002892, 1003111, 49751),
  (833478, 834091, 27187),
  (1216359, 1216888, 53630),
  (492035, 492197, 87820),
  (619732, 620053, 31489),
  (623793, 624171, 43108),
  (68826, 70052, 14363),
  (843552, 844013, 34153),
  (845370, 845803, 35846),
  (85310, 86250, 18977),
  (820877, 821283, 15900),
  (1213656, 1214141, 35344),
  (494737, 494932, 71471),
  (93552, 94350, 23921),
  (1208251, 1208646, 40387),
  (88057, 88950, 9156),
  (619062, 619373, 55198),
  (997974, 998214, 37247),
  (1209646, 1210064, 50235),
  (848114, 848506, 37802),
  (809126, 809405, 53714),
  (992551, 992744, 94778),
  (638151, 638385, 58614),
  (849046, 849424, 41821),
  (620403, 620734, 16964),
  (77068, 78151, 22970),
  (1001791, 1002024, 25514),
  (634064, 634307, 32614),
  (509455, 509618, 64735),
  (999601, 999855, 43696),
  (1227170, 1227877, 24804)]

private def score33 (w : Nat) : Nat :=
  Nat.add (share w 617026 617308 37162) (Nat.add (share w 488213 488329 39996) (Nat.add (share w 132013 132147 154593) (Nat.add (share w 101793 102449 18919) (Nat.add (share w 1002892 1003111 49751) (Nat.add (share w 833478 834091 27187) (Nat.add (share w 1216359 1216888 53630) (Nat.add (share w 492035 492197 87820) (Nat.add (share w 619732 620053 31489) (Nat.add (share w 623793 624171 43108) (Nat.add (share w 68826 70052 14363) (Nat.add (share w 843552 844013 34153) (Nat.add (share w 845370 845803 35846) (Nat.add (share w 85310 86250 18977) (Nat.add (share w 820877 821283 15900) (Nat.add (share w 1213656 1214141 35344) (Nat.add (share w 494737 494932 71471) (Nat.add (share w 93552 94350 23921) (Nat.add (share w 1208251 1208646 40387) (Nat.add (share w 88057 88950 9156) (Nat.add (share w 619062 619373 55198) (Nat.add (share w 997974 998214 37247) (Nat.add (share w 1209646 1210064 50235) (Nat.add (share w 848114 848506 37802) (Nat.add (share w 809126 809405 53714) (Nat.add (share w 992551 992744 94778) (Nat.add (share w 638151 638385 58614) (Nat.add (share w 849046 849424 41821) (Nat.add (share w 620403 620734 16964) (Nat.add (share w 77068 78151 22970) (Nat.add (share w 1001791 1002024 25514) (Nat.add (share w 634064 634307 32614) (Nat.add (share w 509455 509618 64735) (Nat.add (share w 999601 999855 43696) (Nat.add (share w 1227170 1227877 24804) (0)))))))))))))))))))))))))))))))))))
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
private theorem ws33_19 : testFn score33 (19999 * 19 * total ps33) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_20 : testFn score33 (19999 * 19 * total ps33) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_21 : testFn score33 (19999 * 19 * total ps33) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_22 : testFn score33 (19999 * 19 * total ps33) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_23 : testFn score33 (19999 * 19 * total ps33) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws33_24 : testFn score33 (19999 * 19 * total ps33) 9217 9 = true := by
  decide +kernel

private theorem weights33 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9225) :
    100000 * partialSum w ps33 ≤ 19999 * (19 * w * total ps33) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps33 score33 (total ps33) score33_eq 1 384 w ws33_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps33 score33 (total ps33) score33_eq 385 384 w ws33_1 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 769 384 w ws33_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps33 score33 (total ps33) score33_eq 1153 384 w ws33_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps33 score33 (total ps33) score33_eq 1537 384 w ws33_4 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 1921 384 w ws33_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps33 score33 (total ps33) score33_eq 2305 384 w ws33_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps33 score33 (total ps33) score33_eq 2689 384 w ws33_7 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 3073 384 w ws33_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps33 score33 (total ps33) score33_eq 3457 384 w ws33_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps33 score33 (total ps33) score33_eq 3841 384 w ws33_10 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 4225 384 w ws33_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps33 score33 (total ps33) score33_eq 4609 384 w ws33_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps33 score33 (total ps33) score33_eq 4993 384 w ws33_13 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 5377 384 w ws33_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps33 score33 (total ps33) score33_eq 5761 384 w ws33_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps33 score33 (total ps33) score33_eq 6145 384 w ws33_16 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 6529 384 w ws33_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps33 score33 (total ps33) score33_eq 6913 384 w ws33_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps33 score33 (total ps33) score33_eq 7297 384 w ws33_19 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 7681 384 w ws33_20 (by omega) (by omega)
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps33 score33 (total ps33) score33_eq 8065 384 w ws33_21 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 8449 384 w ws33_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps33 score33 (total ps33) score33_eq 8833 384 w ws33_23 (by omega) (by omega)
          · exact windowFn ps33 score33 (total ps33) score33_eq 9217 9 w ws33_24 (by omega) (by omega)

private theorem group33 {M : Nat} (hlo : 916 ≤ M) (hhi : M ≤ 920) : Target M := by
  have hpieces : checkPieces 910 17 ps33 = true := by decide +kernel
  refine assemble (W := 9225) (by decide) (by decide +kernel) hpieces ?_ ?_ weights33 ?_
  · omega
  · omega
  · decide +kernel

private def ps34 : Pieces :=
  [(820917, 821362, 8596),
  (999068, 999312, 30990),
  (625827, 626202, 25481),
  (838942, 839470, 13947),
  (844407, 844852, 28309),
  (818226, 818633, 23316),
  (708251, 708326, 73896),
  (501233, 501476, 65112),
  (84844, 85787, 46021),
  (1215196, 1215703, 36581),
  (637399, 637640, 41403),
  (134024, 134122, 69590),
  (1208520, 1208917, 19683),
  (492607, 492776, 57043),
  (823608, 824092, 27840),
  (809282, 809562, 49231),
  (861649, 861835, 42329),
  (417265, 417422, 79665),
  (854402, 854697, 9096),
  (43860, 45508, 18980),
  (417721, 417873, 60200),
  (493670, 493851, 20037),
  (993697, 993865, 49854),
  (1073513, 1073593, 108983),
  (995288, 995504, 52521),
  (821839, 822260, 26542),
  (1213890, 1214376, 37531),
  (614366, 614610, 40446),
  (1216576, 1217105, 32356),
  (488276, 488393, 105493),
  (612387, 612601, 99289),
  (811970, 812288, 55767),
  (619754, 620074, 56266),
  (507232, 507377, 54200),
  (1203149, 1203458, 22664),
  (629229, 629567, 42597),
  (502877, 503087, 53862),
  (987197, 987343, 82990),
  (114898, 115325, 59304),
  (617060, 617342, 20129)]

private def score34 (w : Nat) : Nat :=
  Nat.add (share w 820917 821362 8596) (Nat.add (share w 999068 999312 30990) (Nat.add (share w 625827 626202 25481) (Nat.add (share w 838942 839470 13947) (Nat.add (share w 844407 844852 28309) (Nat.add (share w 818226 818633 23316) (Nat.add (share w 708251 708326 73896) (Nat.add (share w 501233 501476 65112) (Nat.add (share w 84844 85787 46021) (Nat.add (share w 1215196 1215703 36581) (Nat.add (share w 637399 637640 41403) (Nat.add (share w 134024 134122 69590) (Nat.add (share w 1208520 1208917 19683) (Nat.add (share w 492607 492776 57043) (Nat.add (share w 823608 824092 27840) (Nat.add (share w 809282 809562 49231) (Nat.add (share w 861649 861835 42329) (Nat.add (share w 417265 417422 79665) (Nat.add (share w 854402 854697 9096) (Nat.add (share w 43860 45508 18980) (Nat.add (share w 417721 417873 60200) (Nat.add (share w 493670 493851 20037) (Nat.add (share w 993697 993865 49854) (Nat.add (share w 1073513 1073593 108983) (Nat.add (share w 995288 995504 52521) (Nat.add (share w 821839 822260 26542) (Nat.add (share w 1213890 1214376 37531) (Nat.add (share w 614366 614610 40446) (Nat.add (share w 1216576 1217105 32356) (Nat.add (share w 488276 488393 105493) (Nat.add (share w 612387 612601 99289) (Nat.add (share w 811970 812288 55767) (Nat.add (share w 619754 620074 56266) (Nat.add (share w 507232 507377 54200) (Nat.add (share w 1203149 1203458 22664) (Nat.add (share w 629229 629567 42597) (Nat.add (share w 502877 503087 53862) (Nat.add (share w 987197 987343 82990) (Nat.add (share w 114898 115325 59304) (Nat.add (share w 617060 617342 20129) (0))))))))))))))))))))))))))))))))))))))))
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
private theorem ws34_19 : testFn score34 (19999 * 19 * total ps34) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_20 : testFn score34 (19999 * 19 * total ps34) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_21 : testFn score34 (19999 * 19 * total ps34) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_22 : testFn score34 (19999 * 19 * total ps34) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_23 : testFn score34 (19999 * 19 * total ps34) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_24 : testFn score34 (19999 * 19 * total ps34) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_25 : testFn score34 (19999 * 19 * total ps34) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_26 : testFn score34 (19999 * 19 * total ps34) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_27 : testFn score34 (19999 * 19 * total ps34) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_28 : testFn score34 (19999 * 19 * total ps34) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws34_29 : testFn score34 (19999 * 19 * total ps34) 11137 209 = true := by
  decide +kernel

private theorem weights34 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11345) :
    100000 * partialSum w ps34 ≤ 19999 * (19 * w * total ps34) := by
  by_cases hsplit : w < 5761
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps34 score34 (total ps34) score34_eq 1 384 w ws34_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps34 score34 (total ps34) score34_eq 385 384 w ws34_1 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 769 384 w ws34_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps34 score34 (total ps34) score34_eq 1153 384 w ws34_3 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 1537 384 w ws34_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps34 score34 (total ps34) score34_eq 1921 384 w ws34_5 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 2305 384 w ws34_6 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3457
        · by_cases hsplit : w < 3073
          · exact windowFn ps34 score34 (total ps34) score34_eq 2689 384 w ws34_7 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 3073 384 w ws34_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps34 score34 (total ps34) score34_eq 3457 384 w ws34_9 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 3841 384 w ws34_10 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · by_cases hsplit : w < 4609
          · exact windowFn ps34 score34 (total ps34) score34_eq 4225 384 w ws34_11 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 4609 384 w ws34_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps34 score34 (total ps34) score34_eq 4993 384 w ws34_13 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 5377 384 w ws34_14 (by omega) (by omega)
  · by_cases hsplit : w < 8449
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps34 score34 (total ps34) score34_eq 5761 384 w ws34_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps34 score34 (total ps34) score34_eq 6145 384 w ws34_16 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 6529 384 w ws34_17 (by omega) (by omega)
      · by_cases hsplit : w < 7681
        · by_cases hsplit : w < 7297
          · exact windowFn ps34 score34 (total ps34) score34_eq 6913 384 w ws34_18 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 7297 384 w ws34_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps34 score34 (total ps34) score34_eq 7681 384 w ws34_20 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 8065 384 w ws34_21 (by omega) (by omega)
    · by_cases hsplit : w < 9985
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps34 score34 (total ps34) score34_eq 8449 384 w ws34_22 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 8833 384 w ws34_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps34 score34 (total ps34) score34_eq 9217 384 w ws34_24 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 9601 384 w ws34_25 (by omega) (by omega)
      · by_cases hsplit : w < 10753
        · by_cases hsplit : w < 10369
          · exact windowFn ps34 score34 (total ps34) score34_eq 9985 384 w ws34_26 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 10369 384 w ws34_27 (by omega) (by omega)
        · by_cases hsplit : w < 11137
          · exact windowFn ps34 score34 (total ps34) score34_eq 10753 384 w ws34_28 (by omega) (by omega)
          · exact windowFn ps34 score34 (total ps34) score34_eq 11137 209 w ws34_29 (by omega) (by omega)

private theorem group34 {M : Nat} (hlo : 921 ≤ M) (hhi : M ≤ 925) : Target M := by
  have hpieces : checkPieces 915 17 ps34 = true := by decide +kernel
  refine assemble (W := 11345) (by decide) (by decide +kernel) hpieces ?_ ?_ weights34 ?_
  · omega
  · omega
  · decide +kernel

private def ps35 : Pieces :=
  [(1222066, 1222683, 19110),
  (501226, 501468, 30815),
  (70796, 71974, 7799),
  (844334, 844779, 27724),
  (633946, 634227, 80665),
  (65361, 66632, 20463),
  (1207406, 1207783, 27576),
  (78948, 79987, 28409),
  (617128, 617408, 60092),
  (989949, 990117, 88060),
  (95252, 96013, 16420),
  (499607, 499856, 45680),
  (821876, 822332, 37964),
  (627861, 628201, 44171),
  (498000, 498232, 67742),
  (133296, 133406, 189436),
  (509352, 509515, 91513),
  (502315, 502533, 60292),
  (818323, 818729, 24830),
  (636654, 636904, 43589),
  (817449, 817791, 46823),
  (631922, 632227, 38212),
  (845252, 845683, 31135),
  (491022, 491170, 63275),
  (846130, 846547, 29661),
  (1005018, 1005206, 70388),
  (628529, 628874, 32308),
  (1208697, 1209096, 64971),
  (1212748, 1213212, 47321),
  (1215419, 1215926, 41744),
  (84383, 85329, 24093),
  (828133, 828661, 34979)]

private def score35 (w : Nat) : Nat :=
  Nat.add (share w 1222066 1222683 19110) (Nat.add (share w 501226 501468 30815) (Nat.add (share w 70796 71974 7799) (Nat.add (share w 844334 844779 27724) (Nat.add (share w 633946 634227 80665) (Nat.add (share w 65361 66632 20463) (Nat.add (share w 1207406 1207783 27576) (Nat.add (share w 78948 79987 28409) (Nat.add (share w 617128 617408 60092) (Nat.add (share w 989949 990117 88060) (Nat.add (share w 95252 96013 16420) (Nat.add (share w 499607 499856 45680) (Nat.add (share w 821876 822332 37964) (Nat.add (share w 627861 628201 44171) (Nat.add (share w 498000 498232 67742) (Nat.add (share w 133296 133406 189436) (Nat.add (share w 509352 509515 91513) (Nat.add (share w 502315 502533 60292) (Nat.add (share w 818323 818729 24830) (Nat.add (share w 636654 636904 43589) (Nat.add (share w 817449 817791 46823) (Nat.add (share w 631922 632227 38212) (Nat.add (share w 845252 845683 31135) (Nat.add (share w 491022 491170 63275) (Nat.add (share w 846130 846547 29661) (Nat.add (share w 1005018 1005206 70388) (Nat.add (share w 628529 628874 32308) (Nat.add (share w 1208697 1209096 64971) (Nat.add (share w 1212748 1213212 47321) (Nat.add (share w 1215419 1215926 41744) (Nat.add (share w 84383 85329 24093) (Nat.add (share w 828133 828661 34979) (0))))))))))))))))))))))))))))))))
private theorem score35_eq (w : Nat) : score35 w = partialSum w ps35 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_0 : testFn score35 (19999 * 19 * total ps35) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_1 : testFn score35 (19999 * 19 * total ps35) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_2 : testFn score35 (19999 * 19 * total ps35) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_3 : testFn score35 (19999 * 19 * total ps35) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_4 : testFn score35 (19999 * 19 * total ps35) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_5 : testFn score35 (19999 * 19 * total ps35) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_6 : testFn score35 (19999 * 19 * total ps35) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_7 : testFn score35 (19999 * 19 * total ps35) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_8 : testFn score35 (19999 * 19 * total ps35) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_9 : testFn score35 (19999 * 19 * total ps35) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_10 : testFn score35 (19999 * 19 * total ps35) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_11 : testFn score35 (19999 * 19 * total ps35) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_12 : testFn score35 (19999 * 19 * total ps35) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_13 : testFn score35 (19999 * 19 * total ps35) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_14 : testFn score35 (19999 * 19 * total ps35) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_15 : testFn score35 (19999 * 19 * total ps35) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_16 : testFn score35 (19999 * 19 * total ps35) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_17 : testFn score35 (19999 * 19 * total ps35) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_18 : testFn score35 (19999 * 19 * total ps35) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_19 : testFn score35 (19999 * 19 * total ps35) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_20 : testFn score35 (19999 * 19 * total ps35) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_21 : testFn score35 (19999 * 19 * total ps35) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_22 : testFn score35 (19999 * 19 * total ps35) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_23 : testFn score35 (19999 * 19 * total ps35) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws35_24 : testFn score35 (19999 * 19 * total ps35) 9217 219 = true := by
  decide +kernel

private theorem weights35 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9435) :
    100000 * partialSum w ps35 ≤ 19999 * (19 * w * total ps35) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps35 score35 (total ps35) score35_eq 1 384 w ws35_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps35 score35 (total ps35) score35_eq 385 384 w ws35_1 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 769 384 w ws35_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps35 score35 (total ps35) score35_eq 1153 384 w ws35_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps35 score35 (total ps35) score35_eq 1537 384 w ws35_4 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 1921 384 w ws35_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps35 score35 (total ps35) score35_eq 2305 384 w ws35_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps35 score35 (total ps35) score35_eq 2689 384 w ws35_7 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 3073 384 w ws35_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps35 score35 (total ps35) score35_eq 3457 384 w ws35_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps35 score35 (total ps35) score35_eq 3841 384 w ws35_10 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 4225 384 w ws35_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps35 score35 (total ps35) score35_eq 4609 384 w ws35_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps35 score35 (total ps35) score35_eq 4993 384 w ws35_13 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 5377 384 w ws35_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps35 score35 (total ps35) score35_eq 5761 384 w ws35_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps35 score35 (total ps35) score35_eq 6145 384 w ws35_16 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 6529 384 w ws35_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps35 score35 (total ps35) score35_eq 6913 384 w ws35_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps35 score35 (total ps35) score35_eq 7297 384 w ws35_19 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 7681 384 w ws35_20 (by omega) (by omega)
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps35 score35 (total ps35) score35_eq 8065 384 w ws35_21 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 8449 384 w ws35_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps35 score35 (total ps35) score35_eq 8833 384 w ws35_23 (by omega) (by omega)
          · exact windowFn ps35 score35 (total ps35) score35_eq 9217 219 w ws35_24 (by omega) (by omega)

private theorem group35 {M : Nat} (hlo : 926 ≤ M) (hhi : M ≤ 930) : Target M := by
  have hpieces : checkPieces 920 17 ps35 = true := by decide +kernel
  refine assemble (W := 9435) (by decide) (by decide +kernel) hpieces ?_ ?_ weights35 ?_
  · omega
  · omega
  · decide +kernel

private def ps36 : Pieces :=
  [(110954, 111443, 4492),
  (1216931, 1217460, 37233),
  (89332, 90189, 17828),
  (1010379, 1010498, 112963),
  (813105, 813371, 51926),
  (625817, 626192, 14778),
  (845175, 845604, 45147),
  (1068517, 1068601, 143155),
  (626492, 626852, 39836),
  (625142, 625525, 46815),
  (503914, 504128, 40536),
  (805992, 806222, 41296),
  (1006601, 1006767, 98138),
  (615812, 616073, 60829),
  (94737, 95503, 20139),
  (619163, 619470, 63049),
  (1210247, 1210668, 50971),
  (494295, 494452, 102372),
  (849657, 850019, 49600),
  (819289, 819707, 30177),
  (714813, 714907, 85828),
  (113656, 114100, 58106),
  (1207587, 1207965, 52036),
  (984666, 984788, 141947),
  (615157, 615408, 45146),
  (1208961, 1209361, 28810),
  (821949, 822403, 39555),
  (65008, 66278, 10448),
  (1214274, 1214760, 28987),
  (808651, 808919, 32815),
  (70413, 71592, 23774),
  (414593, 414728, 68235),
  (995881, 996078, 68776),
  (489502, 489632, 112716)]

private def score36 (w : Nat) : Nat :=
  Nat.add (share w 110954 111443 4492) (Nat.add (share w 1216931 1217460 37233) (Nat.add (share w 89332 90189 17828) (Nat.add (share w 1010379 1010498 112963) (Nat.add (share w 813105 813371 51926) (Nat.add (share w 625817 626192 14778) (Nat.add (share w 845175 845604 45147) (Nat.add (share w 1068517 1068601 143155) (Nat.add (share w 626492 626852 39836) (Nat.add (share w 625142 625525 46815) (Nat.add (share w 503914 504128 40536) (Nat.add (share w 805992 806222 41296) (Nat.add (share w 1006601 1006767 98138) (Nat.add (share w 615812 616073 60829) (Nat.add (share w 94737 95503 20139) (Nat.add (share w 619163 619470 63049) (Nat.add (share w 1210247 1210668 50971) (Nat.add (share w 494295 494452 102372) (Nat.add (share w 849657 850019 49600) (Nat.add (share w 819289 819707 30177) (Nat.add (share w 714813 714907 85828) (Nat.add (share w 113656 114100 58106) (Nat.add (share w 1207587 1207965 52036) (Nat.add (share w 984666 984788 141947) (Nat.add (share w 615157 615408 45146) (Nat.add (share w 1208961 1209361 28810) (Nat.add (share w 821949 822403 39555) (Nat.add (share w 65008 66278 10448) (Nat.add (share w 1214274 1214760 28987) (Nat.add (share w 808651 808919 32815) (Nat.add (share w 70413 71592 23774) (Nat.add (share w 414593 414728 68235) (Nat.add (share w 995881 996078 68776) (Nat.add (share w 489502 489632 112716) (0))))))))))))))))))))))))))))))))))
private theorem score36_eq (w : Nat) : score36 w = partialSum w ps36 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_0 : testFn score36 (19999 * 19 * total ps36) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_1 : testFn score36 (19999 * 19 * total ps36) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_2 : testFn score36 (19999 * 19 * total ps36) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_3 : testFn score36 (19999 * 19 * total ps36) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_4 : testFn score36 (19999 * 19 * total ps36) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_5 : testFn score36 (19999 * 19 * total ps36) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_6 : testFn score36 (19999 * 19 * total ps36) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_7 : testFn score36 (19999 * 19 * total ps36) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_8 : testFn score36 (19999 * 19 * total ps36) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_9 : testFn score36 (19999 * 19 * total ps36) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_10 : testFn score36 (19999 * 19 * total ps36) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_11 : testFn score36 (19999 * 19 * total ps36) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_12 : testFn score36 (19999 * 19 * total ps36) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_13 : testFn score36 (19999 * 19 * total ps36) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_14 : testFn score36 (19999 * 19 * total ps36) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_15 : testFn score36 (19999 * 19 * total ps36) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_16 : testFn score36 (19999 * 19 * total ps36) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_17 : testFn score36 (19999 * 19 * total ps36) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_18 : testFn score36 (19999 * 19 * total ps36) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_19 : testFn score36 (19999 * 19 * total ps36) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_20 : testFn score36 (19999 * 19 * total ps36) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_21 : testFn score36 (19999 * 19 * total ps36) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_22 : testFn score36 (19999 * 19 * total ps36) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_23 : testFn score36 (19999 * 19 * total ps36) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_24 : testFn score36 (19999 * 19 * total ps36) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_25 : testFn score36 (19999 * 19 * total ps36) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_26 : testFn score36 (19999 * 19 * total ps36) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_27 : testFn score36 (19999 * 19 * total ps36) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_28 : testFn score36 (19999 * 19 * total ps36) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws36_29 : testFn score36 (19999 * 19 * total ps36) 11137 335 = true := by
  decide +kernel

private theorem weights36 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11471) :
    100000 * partialSum w ps36 ≤ 19999 * (19 * w * total ps36) := by
  by_cases hsplit : w < 5761
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps36 score36 (total ps36) score36_eq 1 384 w ws36_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps36 score36 (total ps36) score36_eq 385 384 w ws36_1 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 769 384 w ws36_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps36 score36 (total ps36) score36_eq 1153 384 w ws36_3 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 1537 384 w ws36_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps36 score36 (total ps36) score36_eq 1921 384 w ws36_5 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 2305 384 w ws36_6 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3457
        · by_cases hsplit : w < 3073
          · exact windowFn ps36 score36 (total ps36) score36_eq 2689 384 w ws36_7 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 3073 384 w ws36_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps36 score36 (total ps36) score36_eq 3457 384 w ws36_9 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 3841 384 w ws36_10 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · by_cases hsplit : w < 4609
          · exact windowFn ps36 score36 (total ps36) score36_eq 4225 384 w ws36_11 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 4609 384 w ws36_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps36 score36 (total ps36) score36_eq 4993 384 w ws36_13 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 5377 384 w ws36_14 (by omega) (by omega)
  · by_cases hsplit : w < 8449
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps36 score36 (total ps36) score36_eq 5761 384 w ws36_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps36 score36 (total ps36) score36_eq 6145 384 w ws36_16 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 6529 384 w ws36_17 (by omega) (by omega)
      · by_cases hsplit : w < 7681
        · by_cases hsplit : w < 7297
          · exact windowFn ps36 score36 (total ps36) score36_eq 6913 384 w ws36_18 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 7297 384 w ws36_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps36 score36 (total ps36) score36_eq 7681 384 w ws36_20 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 8065 384 w ws36_21 (by omega) (by omega)
    · by_cases hsplit : w < 9985
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps36 score36 (total ps36) score36_eq 8449 384 w ws36_22 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 8833 384 w ws36_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps36 score36 (total ps36) score36_eq 9217 384 w ws36_24 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 9601 384 w ws36_25 (by omega) (by omega)
      · by_cases hsplit : w < 10753
        · by_cases hsplit : w < 10369
          · exact windowFn ps36 score36 (total ps36) score36_eq 9985 384 w ws36_26 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 10369 384 w ws36_27 (by omega) (by omega)
        · by_cases hsplit : w < 11137
          · exact windowFn ps36 score36 (total ps36) score36_eq 10753 384 w ws36_28 (by omega) (by omega)
          · exact windowFn ps36 score36 (total ps36) score36_eq 11137 335 w ws36_29 (by omega) (by omega)

private theorem group36 {M : Nat} (hlo : 931 ≤ M) (hhi : M ≤ 935) : Target M := by
  have hpieces : checkPieces 925 17 ps36 = true := by decide +kernel
  refine assemble (W := 11471) (by decide) (by decide +kernel) hpieces ?_ ?_ weights36 ?_
  · omega
  · omega
  · decide +kernel

private def ps37 : Pieces :=
  [(1232944, 1233729, 5594),
  (1211780, 1212224, 44893),
  (848692, 849067, 38735),
  (819378, 819750, 17752),
  (492725, 492892, 57207),
  (992709, 992899, 80500),
  (999083, 999323, 61936),
  (809664, 809944, 15880),
  (841540, 842021, 24392),
  (822021, 822439, 29083),
  (629174, 629490, 41311),
  (75411, 76499, 17838),
  (501751, 501975, 25286),
  (506572, 506760, 62459),
  (1198552, 1198783, 89005),
  (1001753, 1001981, 30130),
  (850464, 850812, 21029),
  (845099, 845526, 28485),
  (1226355, 1227033, 14405),
  (635190, 635453, 39385),
  (637869, 638102, 55921),
  (622492, 622844, 72204),
  (842416, 842884, 24239),
  (815818, 816185, 18491),
  (1214425, 1214912, 41006),
  (624478, 624858, 37676),
  (131862, 131996, 106918),
  (492203, 492364, 95268),
  (86163, 87070, 30478),
  (80787, 81784, 28993),
  (987401, 987546, 70795),
  (615198, 615449, 38516),
  (509252, 509414, 26250),
  (1210499, 1210922, 59998),
  (99604, 100283, 35409),
  (1002285, 1002506, 27851),
  (844228, 844669, 29305)]

private def score37 (w : Nat) : Nat :=
  Nat.add (share w 1232944 1233729 5594) (Nat.add (share w 1211780 1212224 44893) (Nat.add (share w 848692 849067 38735) (Nat.add (share w 819378 819750 17752) (Nat.add (share w 492725 492892 57207) (Nat.add (share w 992709 992899 80500) (Nat.add (share w 999083 999323 61936) (Nat.add (share w 809664 809944 15880) (Nat.add (share w 841540 842021 24392) (Nat.add (share w 822021 822439 29083) (Nat.add (share w 629174 629490 41311) (Nat.add (share w 75411 76499 17838) (Nat.add (share w 501751 501975 25286) (Nat.add (share w 506572 506760 62459) (Nat.add (share w 1198552 1198783 89005) (Nat.add (share w 1001753 1001981 30130) (Nat.add (share w 850464 850812 21029) (Nat.add (share w 845099 845526 28485) (Nat.add (share w 1226355 1227033 14405) (Nat.add (share w 635190 635453 39385) (Nat.add (share w 637869 638102 55921) (Nat.add (share w 622492 622844 72204) (Nat.add (share w 842416 842884 24239) (Nat.add (share w 815818 816185 18491) (Nat.add (share w 1214425 1214912 41006) (Nat.add (share w 624478 624858 37676) (Nat.add (share w 131862 131996 106918) (Nat.add (share w 492203 492364 95268) (Nat.add (share w 86163 87070 30478) (Nat.add (share w 80787 81784 28993) (Nat.add (share w 987401 987546 70795) (Nat.add (share w 615198 615449 38516) (Nat.add (share w 509252 509414 26250) (Nat.add (share w 1210499 1210922 59998) (Nat.add (share w 99604 100283 35409) (Nat.add (share w 1002285 1002506 27851) (Nat.add (share w 844228 844669 29305) (0)))))))))))))))))))))))))))))))))))))
private theorem score37_eq (w : Nat) : score37 w = partialSum w ps37 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_0 : testFn score37 (19999 * 19 * total ps37) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_1 : testFn score37 (19999 * 19 * total ps37) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_2 : testFn score37 (19999 * 19 * total ps37) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_3 : testFn score37 (19999 * 19 * total ps37) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_4 : testFn score37 (19999 * 19 * total ps37) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_5 : testFn score37 (19999 * 19 * total ps37) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_6 : testFn score37 (19999 * 19 * total ps37) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_7 : testFn score37 (19999 * 19 * total ps37) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_8 : testFn score37 (19999 * 19 * total ps37) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_9 : testFn score37 (19999 * 19 * total ps37) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_10 : testFn score37 (19999 * 19 * total ps37) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_11 : testFn score37 (19999 * 19 * total ps37) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_12 : testFn score37 (19999 * 19 * total ps37) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_13 : testFn score37 (19999 * 19 * total ps37) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_14 : testFn score37 (19999 * 19 * total ps37) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_15 : testFn score37 (19999 * 19 * total ps37) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_16 : testFn score37 (19999 * 19 * total ps37) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_17 : testFn score37 (19999 * 19 * total ps37) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_18 : testFn score37 (19999 * 19 * total ps37) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_19 : testFn score37 (19999 * 19 * total ps37) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_20 : testFn score37 (19999 * 19 * total ps37) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_21 : testFn score37 (19999 * 19 * total ps37) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_22 : testFn score37 (19999 * 19 * total ps37) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_23 : testFn score37 (19999 * 19 * total ps37) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws37_24 : testFn score37 (19999 * 19 * total ps37) 9217 266 = true := by
  decide +kernel

private theorem weights37 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9482) :
    100000 * partialSum w ps37 ≤ 19999 * (19 * w * total ps37) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps37 score37 (total ps37) score37_eq 1 384 w ws37_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps37 score37 (total ps37) score37_eq 385 384 w ws37_1 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 769 384 w ws37_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps37 score37 (total ps37) score37_eq 1153 384 w ws37_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps37 score37 (total ps37) score37_eq 1537 384 w ws37_4 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 1921 384 w ws37_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps37 score37 (total ps37) score37_eq 2305 384 w ws37_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps37 score37 (total ps37) score37_eq 2689 384 w ws37_7 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 3073 384 w ws37_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps37 score37 (total ps37) score37_eq 3457 384 w ws37_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps37 score37 (total ps37) score37_eq 3841 384 w ws37_10 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 4225 384 w ws37_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps37 score37 (total ps37) score37_eq 4609 384 w ws37_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps37 score37 (total ps37) score37_eq 4993 384 w ws37_13 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 5377 384 w ws37_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps37 score37 (total ps37) score37_eq 5761 384 w ws37_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps37 score37 (total ps37) score37_eq 6145 384 w ws37_16 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 6529 384 w ws37_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps37 score37 (total ps37) score37_eq 6913 384 w ws37_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps37 score37 (total ps37) score37_eq 7297 384 w ws37_19 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 7681 384 w ws37_20 (by omega) (by omega)
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps37 score37 (total ps37) score37_eq 8065 384 w ws37_21 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 8449 384 w ws37_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps37 score37 (total ps37) score37_eq 8833 384 w ws37_23 (by omega) (by omega)
          · exact windowFn ps37 score37 (total ps37) score37_eq 9217 266 w ws37_24 (by omega) (by omega)

private theorem group37 {M : Nat} (hlo : 936 ≤ M) (hhi : M ≤ 940) : Target M := by
  have hpieces : checkPieces 930 17 ps37 = true := by decide +kernel
  refine assemble (W := 9482) (by decide) (by decide +kernel) hpieces ?_ ?_ weights37 ?_
  · omega
  · omega
  · decide +kernel

private def ps38 : Pieces :=
  [(642465, 642643, 40439),
  (489613, 489742, 38691),
  (77681, 78725, 20068),
  (88377, 89241, 36717),
  (619865, 620180, 25927),
  (513985, 514101, 104421),
  (1070065, 1070147, 142670),
  (819423, 819838, 29863),
  (1221192, 1221784, 27342),
  (1227794, 1228491, 20803),
  (415491, 415637, 84721),
  (617910, 618196, 26700),
  (1215928, 1216436, 37864),
  (1003868, 1004067, 86570),
  (998028, 998262, 72767),
  (996459, 996661, 64785),
  (822057, 822508, 43563),
  (1070814, 1070906, 86665),
  (624481, 624859, 22056),
  (1208034, 1208415, 24982),
  (611954, 612158, 40437),
  (822957, 823388, 36654),
  (846829, 847229, 15429),
  (809813, 810019, 28603),
  (1212021, 1212466, 28852),
  (514533, 514644, 84240),
  (616578, 616846, 20863),
  (115114, 115529, 52948),
  (1202771, 1203067, 67002),
  (829960, 830521, 21186),
  (631157, 631440, 46706),
  (361458, 361529, 95372),
  (633154, 633405, 43494),
  (85703, 86612, 19210),
  (1000141, 1000389, 44120),
  (1012427, 1012519, 35516),
  (808034, 808290, 67745),
  (1006011, 1006183, 69736),
  (818560, 818963, 26972),
  (50943, 52437, 5281)]

private def score38 (w : Nat) : Nat :=
  Nat.add (share w 642465 642643 40439) (Nat.add (share w 489613 489742 38691) (Nat.add (share w 77681 78725 20068) (Nat.add (share w 88377 89241 36717) (Nat.add (share w 619865 620180 25927) (Nat.add (share w 513985 514101 104421) (Nat.add (share w 1070065 1070147 142670) (Nat.add (share w 819423 819838 29863) (Nat.add (share w 1221192 1221784 27342) (Nat.add (share w 1227794 1228491 20803) (Nat.add (share w 415491 415637 84721) (Nat.add (share w 617910 618196 26700) (Nat.add (share w 1215928 1216436 37864) (Nat.add (share w 1003868 1004067 86570) (Nat.add (share w 998028 998262 72767) (Nat.add (share w 996459 996661 64785) (Nat.add (share w 822057 822508 43563) (Nat.add (share w 1070814 1070906 86665) (Nat.add (share w 624481 624859 22056) (Nat.add (share w 1208034 1208415 24982) (Nat.add (share w 611954 612158 40437) (Nat.add (share w 822957 823388 36654) (Nat.add (share w 846829 847229 15429) (Nat.add (share w 809813 810019 28603) (Nat.add (share w 1212021 1212466 28852) (Nat.add (share w 514533 514644 84240) (Nat.add (share w 616578 616846 20863) (Nat.add (share w 115114 115529 52948) (Nat.add (share w 1202771 1203067 67002) (Nat.add (share w 829960 830521 21186) (Nat.add (share w 631157 631440 46706) (Nat.add (share w 361458 361529 95372) (Nat.add (share w 633154 633405 43494) (Nat.add (share w 85703 86612 19210) (Nat.add (share w 1000141 1000389 44120) (Nat.add (share w 1012427 1012519 35516) (Nat.add (share w 808034 808290 67745) (Nat.add (share w 1006011 1006183 69736) (Nat.add (share w 818560 818963 26972) (Nat.add (share w 50943 52437 5281) (0))))))))))))))))))))))))))))))))))))))))
private theorem score38_eq (w : Nat) : score38 w = partialSum w ps38 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_0 : testFn score38 (19999 * 19 * total ps38) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_1 : testFn score38 (19999 * 19 * total ps38) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_2 : testFn score38 (19999 * 19 * total ps38) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_3 : testFn score38 (19999 * 19 * total ps38) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_4 : testFn score38 (19999 * 19 * total ps38) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_5 : testFn score38 (19999 * 19 * total ps38) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_6 : testFn score38 (19999 * 19 * total ps38) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_7 : testFn score38 (19999 * 19 * total ps38) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_8 : testFn score38 (19999 * 19 * total ps38) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_9 : testFn score38 (19999 * 19 * total ps38) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_10 : testFn score38 (19999 * 19 * total ps38) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_11 : testFn score38 (19999 * 19 * total ps38) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_12 : testFn score38 (19999 * 19 * total ps38) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_13 : testFn score38 (19999 * 19 * total ps38) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_14 : testFn score38 (19999 * 19 * total ps38) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_15 : testFn score38 (19999 * 19 * total ps38) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_16 : testFn score38 (19999 * 19 * total ps38) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_17 : testFn score38 (19999 * 19 * total ps38) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_18 : testFn score38 (19999 * 19 * total ps38) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_19 : testFn score38 (19999 * 19 * total ps38) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_20 : testFn score38 (19999 * 19 * total ps38) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_21 : testFn score38 (19999 * 19 * total ps38) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_22 : testFn score38 (19999 * 19 * total ps38) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_23 : testFn score38 (19999 * 19 * total ps38) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_24 : testFn score38 (19999 * 19 * total ps38) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_25 : testFn score38 (19999 * 19 * total ps38) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_26 : testFn score38 (19999 * 19 * total ps38) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_27 : testFn score38 (19999 * 19 * total ps38) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_28 : testFn score38 (19999 * 19 * total ps38) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_29 : testFn score38 (19999 * 19 * total ps38) 11137 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws38_30 : testFn score38 (19999 * 19 * total ps38) 11521 68 = true := by
  decide +kernel

private theorem weights38 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11588) :
    100000 * partialSum w ps38 ≤ 19999 * (19 * w * total ps38) := by
  by_cases hsplit : w < 5761
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps38 score38 (total ps38) score38_eq 1 384 w ws38_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps38 score38 (total ps38) score38_eq 385 384 w ws38_1 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 769 384 w ws38_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps38 score38 (total ps38) score38_eq 1153 384 w ws38_3 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 1537 384 w ws38_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps38 score38 (total ps38) score38_eq 1921 384 w ws38_5 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 2305 384 w ws38_6 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3457
        · by_cases hsplit : w < 3073
          · exact windowFn ps38 score38 (total ps38) score38_eq 2689 384 w ws38_7 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 3073 384 w ws38_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps38 score38 (total ps38) score38_eq 3457 384 w ws38_9 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 3841 384 w ws38_10 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · by_cases hsplit : w < 4609
          · exact windowFn ps38 score38 (total ps38) score38_eq 4225 384 w ws38_11 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 4609 384 w ws38_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps38 score38 (total ps38) score38_eq 4993 384 w ws38_13 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 5377 384 w ws38_14 (by omega) (by omega)
  · by_cases hsplit : w < 8833
    · by_cases hsplit : w < 7297
      · by_cases hsplit : w < 6529
        · by_cases hsplit : w < 6145
          · exact windowFn ps38 score38 (total ps38) score38_eq 5761 384 w ws38_15 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 6145 384 w ws38_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps38 score38 (total ps38) score38_eq 6529 384 w ws38_17 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 6913 384 w ws38_18 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · by_cases hsplit : w < 7681
          · exact windowFn ps38 score38 (total ps38) score38_eq 7297 384 w ws38_19 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 7681 384 w ws38_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps38 score38 (total ps38) score38_eq 8065 384 w ws38_21 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 8449 384 w ws38_22 (by omega) (by omega)
    · by_cases hsplit : w < 10369
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps38 score38 (total ps38) score38_eq 8833 384 w ws38_23 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 9217 384 w ws38_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps38 score38 (total ps38) score38_eq 9601 384 w ws38_25 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 9985 384 w ws38_26 (by omega) (by omega)
      · by_cases hsplit : w < 11137
        · by_cases hsplit : w < 10753
          · exact windowFn ps38 score38 (total ps38) score38_eq 10369 384 w ws38_27 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 10753 384 w ws38_28 (by omega) (by omega)
        · by_cases hsplit : w < 11521
          · exact windowFn ps38 score38 (total ps38) score38_eq 11137 384 w ws38_29 (by omega) (by omega)
          · exact windowFn ps38 score38 (total ps38) score38_eq 11521 68 w ws38_30 (by omega) (by omega)

private theorem group38 {M : Nat} (hlo : 941 ≤ M) (hhi : M ≤ 945) : Target M := by
  have hpieces : checkPieces 935 17 ps38 = true := by decide +kernel
  refine assemble (W := 11588) (by decide) (by decide +kernel) hpieces ?_ ?_ weights38 ?_
  · omega
  · omega
  · decide +kernel

private def ps39 : Pieces :=
  [(1216142, 1216650, 20933),
  (809887, 810168, 38112),
  (508119, 508247, 115577),
  (818653, 819008, 44566),
  (133119, 133230, 52265),
  (106523, 107079, 15007),
  (629121, 629452, 22979),
  (93226, 94004, 21524),
  (66630, 67853, 20852),
  (636407, 636654, 85539),
  (998038, 998271, 39778),
  (1001199, 1001431, 49936),
  (622523, 622872, 66695),
  (617293, 617569, 27165),
  (511263, 511404, 106777),
  (98545, 99234, 22641),
  (1209562, 1209966, 60936),
  (1221372, 1221964, 26510),
  (419907, 420029, 83807),
  (842329, 842794, 28589),
  (1208297, 1208680, 33601),
  (1210912, 1211337, 44070),
  (832599, 833193, 18505),
  (624483, 624860, 34928),
  (990160, 990326, 94545),
  (85247, 86159, 18610),
  (820369, 820795, 30209),
  (995412, 995623, 32601),
  (611366, 611562, 59335),
  (816892, 817270, 59187),
  (1214798, 1215285, 35841),
  (837016, 837558, 25723),
  (503852, 504063, 45125),
  (69289, 70469, 14269),
  (495941, 496144, 84742)]

private def score39 (w : Nat) : Nat :=
  Nat.add (share w 1216142 1216650 20933) (Nat.add (share w 809887 810168 38112) (Nat.add (share w 508119 508247 115577) (Nat.add (share w 818653 819008 44566) (Nat.add (share w 133119 133230 52265) (Nat.add (share w 106523 107079 15007) (Nat.add (share w 629121 629452 22979) (Nat.add (share w 93226 94004 21524) (Nat.add (share w 66630 67853 20852) (Nat.add (share w 636407 636654 85539) (Nat.add (share w 998038 998271 39778) (Nat.add (share w 1001199 1001431 49936) (Nat.add (share w 622523 622872 66695) (Nat.add (share w 617293 617569 27165) (Nat.add (share w 511263 511404 106777) (Nat.add (share w 98545 99234 22641) (Nat.add (share w 1209562 1209966 60936) (Nat.add (share w 1221372 1221964 26510) (Nat.add (share w 419907 420029 83807) (Nat.add (share w 842329 842794 28589) (Nat.add (share w 1208297 1208680 33601) (Nat.add (share w 1210912 1211337 44070) (Nat.add (share w 832599 833193 18505) (Nat.add (share w 624483 624860 34928) (Nat.add (share w 990160 990326 94545) (Nat.add (share w 85247 86159 18610) (Nat.add (share w 820369 820795 30209) (Nat.add (share w 995412 995623 32601) (Nat.add (share w 611366 611562 59335) (Nat.add (share w 816892 817270 59187) (Nat.add (share w 1214798 1215285 35841) (Nat.add (share w 837016 837558 25723) (Nat.add (share w 503852 504063 45125) (Nat.add (share w 69289 70469 14269) (Nat.add (share w 495941 496144 84742) (0)))))))))))))))))))))))))))))))))))
private theorem score39_eq (w : Nat) : score39 w = partialSum w ps39 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_0 : testFn score39 (19999 * 19 * total ps39) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_1 : testFn score39 (19999 * 19 * total ps39) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_2 : testFn score39 (19999 * 19 * total ps39) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_3 : testFn score39 (19999 * 19 * total ps39) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_4 : testFn score39 (19999 * 19 * total ps39) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_5 : testFn score39 (19999 * 19 * total ps39) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_6 : testFn score39 (19999 * 19 * total ps39) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_7 : testFn score39 (19999 * 19 * total ps39) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_8 : testFn score39 (19999 * 19 * total ps39) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_9 : testFn score39 (19999 * 19 * total ps39) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_10 : testFn score39 (19999 * 19 * total ps39) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_11 : testFn score39 (19999 * 19 * total ps39) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_12 : testFn score39 (19999 * 19 * total ps39) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_13 : testFn score39 (19999 * 19 * total ps39) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_14 : testFn score39 (19999 * 19 * total ps39) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_15 : testFn score39 (19999 * 19 * total ps39) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_16 : testFn score39 (19999 * 19 * total ps39) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_17 : testFn score39 (19999 * 19 * total ps39) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_18 : testFn score39 (19999 * 19 * total ps39) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_19 : testFn score39 (19999 * 19 * total ps39) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_20 : testFn score39 (19999 * 19 * total ps39) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_21 : testFn score39 (19999 * 19 * total ps39) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_22 : testFn score39 (19999 * 19 * total ps39) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_23 : testFn score39 (19999 * 19 * total ps39) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_24 : testFn score39 (19999 * 19 * total ps39) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws39_25 : testFn score39 (19999 * 19 * total ps39) 9601 105 = true := by
  decide +kernel

private theorem weights39 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9705) :
    100000 * partialSum w ps39 ≤ 19999 * (19 * w * total ps39) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps39 score39 (total ps39) score39_eq 1 384 w ws39_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps39 score39 (total ps39) score39_eq 385 384 w ws39_1 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 769 384 w ws39_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps39 score39 (total ps39) score39_eq 1153 384 w ws39_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps39 score39 (total ps39) score39_eq 1537 384 w ws39_4 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 1921 384 w ws39_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps39 score39 (total ps39) score39_eq 2305 384 w ws39_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps39 score39 (total ps39) score39_eq 2689 384 w ws39_7 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 3073 384 w ws39_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps39 score39 (total ps39) score39_eq 3457 384 w ws39_9 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 3841 384 w ws39_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps39 score39 (total ps39) score39_eq 4225 384 w ws39_11 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 4609 384 w ws39_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps39 score39 (total ps39) score39_eq 4993 384 w ws39_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps39 score39 (total ps39) score39_eq 5377 384 w ws39_14 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 5761 384 w ws39_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps39 score39 (total ps39) score39_eq 6145 384 w ws39_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps39 score39 (total ps39) score39_eq 6529 384 w ws39_17 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 6913 384 w ws39_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps39 score39 (total ps39) score39_eq 7297 384 w ws39_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps39 score39 (total ps39) score39_eq 7681 384 w ws39_20 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 8065 384 w ws39_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps39 score39 (total ps39) score39_eq 8449 384 w ws39_22 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 8833 384 w ws39_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps39 score39 (total ps39) score39_eq 9217 384 w ws39_24 (by omega) (by omega)
          · exact windowFn ps39 score39 (total ps39) score39_eq 9601 105 w ws39_25 (by omega) (by omega)

private theorem group39 {M : Nat} (hlo : 946 ≤ M) (hhi : M ≤ 950) : Target M := by
  have hpieces : checkPieces 940 17 ps39 = true := by decide +kernel
  refine assemble (W := 9705) (by decide) (by decide +kernel) hpieces ?_ ?_ weights39 ?_
  · omega
  · omega
  · decide +kernel

private def ps40 : Pieces :=
  [(1233228, 1234004, 7819),
  (116542, 116928, 16100),
  (419443, 419570, 52039),
  (620576, 620896, 27751),
  (1001725, 1001950, 51899),
  (1225424, 1226076, 37906),
  (84796, 85711, 25023),
  (841410, 841885, 36583),
  (1000667, 1000905, 58400),
  (509106, 509266, 53281),
  (132415, 132537, 110905),
  (630414, 630728, 29786),
  (415065, 415204, 65122),
  (636359, 636605, 34893),
  (827401, 827903, 22602),
  (627124, 627467, 20635),
  (1199409, 1199649, 72534),
  (92732, 93515, 35441),
  (113896, 114327, 46161),
  (1010160, 1010279, 88669),
  (856376, 856633, 51385),
  (990211, 990377, 91950),
  (90087, 90914, 8350),
  (852832, 853140, 58499),
  (511203, 511344, 91044),
  (822198, 822612, 42254),
  (1003307, 1003512, 37588),
  (818699, 819099, 35095),
  (495962, 496165, 58462),
  (631746, 632017, 73847),
  (486031, 486118, 88191),
  (1216283, 1216791, 29089),
  (1212416, 1212863, 48596),
  (66277, 67500, 13360),
  (810033, 810315, 30220),
  (1221492, 1222082, 25950),
  (714802, 714893, 186952)]

private def score40 (w : Nat) : Nat :=
  Nat.add (share w 1233228 1234004 7819) (Nat.add (share w 116542 116928 16100) (Nat.add (share w 419443 419570 52039) (Nat.add (share w 620576 620896 27751) (Nat.add (share w 1001725 1001950 51899) (Nat.add (share w 1225424 1226076 37906) (Nat.add (share w 84796 85711 25023) (Nat.add (share w 841410 841885 36583) (Nat.add (share w 1000667 1000905 58400) (Nat.add (share w 509106 509266 53281) (Nat.add (share w 132415 132537 110905) (Nat.add (share w 630414 630728 29786) (Nat.add (share w 415065 415204 65122) (Nat.add (share w 636359 636605 34893) (Nat.add (share w 827401 827903 22602) (Nat.add (share w 627124 627467 20635) (Nat.add (share w 1199409 1199649 72534) (Nat.add (share w 92732 93515 35441) (Nat.add (share w 113896 114327 46161) (Nat.add (share w 1010160 1010279 88669) (Nat.add (share w 856376 856633 51385) (Nat.add (share w 990211 990377 91950) (Nat.add (share w 90087 90914 8350) (Nat.add (share w 852832 853140 58499) (Nat.add (share w 511203 511344 91044) (Nat.add (share w 822198 822612 42254) (Nat.add (share w 1003307 1003512 37588) (Nat.add (share w 818699 819099 35095) (Nat.add (share w 495962 496165 58462) (Nat.add (share w 631746 632017 73847) (Nat.add (share w 486031 486118 88191) (Nat.add (share w 1216283 1216791 29089) (Nat.add (share w 1212416 1212863 48596) (Nat.add (share w 66277 67500 13360) (Nat.add (share w 810033 810315 30220) (Nat.add (share w 1221492 1222082 25950) (Nat.add (share w 714802 714893 186952) (0)))))))))))))))))))))))))))))))))))))
private theorem score40_eq (w : Nat) : score40 w = partialSum w ps40 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_0 : testFn score40 (19999 * 19 * total ps40) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_1 : testFn score40 (19999 * 19 * total ps40) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_2 : testFn score40 (19999 * 19 * total ps40) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_3 : testFn score40 (19999 * 19 * total ps40) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_4 : testFn score40 (19999 * 19 * total ps40) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_5 : testFn score40 (19999 * 19 * total ps40) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_6 : testFn score40 (19999 * 19 * total ps40) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_7 : testFn score40 (19999 * 19 * total ps40) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_8 : testFn score40 (19999 * 19 * total ps40) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_9 : testFn score40 (19999 * 19 * total ps40) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_10 : testFn score40 (19999 * 19 * total ps40) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_11 : testFn score40 (19999 * 19 * total ps40) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_12 : testFn score40 (19999 * 19 * total ps40) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_13 : testFn score40 (19999 * 19 * total ps40) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_14 : testFn score40 (19999 * 19 * total ps40) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_15 : testFn score40 (19999 * 19 * total ps40) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_16 : testFn score40 (19999 * 19 * total ps40) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_17 : testFn score40 (19999 * 19 * total ps40) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_18 : testFn score40 (19999 * 19 * total ps40) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_19 : testFn score40 (19999 * 19 * total ps40) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_20 : testFn score40 (19999 * 19 * total ps40) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_21 : testFn score40 (19999 * 19 * total ps40) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_22 : testFn score40 (19999 * 19 * total ps40) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_23 : testFn score40 (19999 * 19 * total ps40) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_24 : testFn score40 (19999 * 19 * total ps40) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_25 : testFn score40 (19999 * 19 * total ps40) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_26 : testFn score40 (19999 * 19 * total ps40) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_27 : testFn score40 (19999 * 19 * total ps40) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_28 : testFn score40 (19999 * 19 * total ps40) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws40_29 : testFn score40 (19999 * 19 * total ps40) 11137 310 = true := by
  decide +kernel

private theorem weights40 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11446) :
    100000 * partialSum w ps40 ≤ 19999 * (19 * w * total ps40) := by
  by_cases hsplit : w < 5761
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps40 score40 (total ps40) score40_eq 1 384 w ws40_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps40 score40 (total ps40) score40_eq 385 384 w ws40_1 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 769 384 w ws40_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps40 score40 (total ps40) score40_eq 1153 384 w ws40_3 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 1537 384 w ws40_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps40 score40 (total ps40) score40_eq 1921 384 w ws40_5 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 2305 384 w ws40_6 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3457
        · by_cases hsplit : w < 3073
          · exact windowFn ps40 score40 (total ps40) score40_eq 2689 384 w ws40_7 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 3073 384 w ws40_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps40 score40 (total ps40) score40_eq 3457 384 w ws40_9 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 3841 384 w ws40_10 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · by_cases hsplit : w < 4609
          · exact windowFn ps40 score40 (total ps40) score40_eq 4225 384 w ws40_11 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 4609 384 w ws40_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps40 score40 (total ps40) score40_eq 4993 384 w ws40_13 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 5377 384 w ws40_14 (by omega) (by omega)
  · by_cases hsplit : w < 8449
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps40 score40 (total ps40) score40_eq 5761 384 w ws40_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps40 score40 (total ps40) score40_eq 6145 384 w ws40_16 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 6529 384 w ws40_17 (by omega) (by omega)
      · by_cases hsplit : w < 7681
        · by_cases hsplit : w < 7297
          · exact windowFn ps40 score40 (total ps40) score40_eq 6913 384 w ws40_18 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 7297 384 w ws40_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps40 score40 (total ps40) score40_eq 7681 384 w ws40_20 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 8065 384 w ws40_21 (by omega) (by omega)
    · by_cases hsplit : w < 9985
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps40 score40 (total ps40) score40_eq 8449 384 w ws40_22 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 8833 384 w ws40_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps40 score40 (total ps40) score40_eq 9217 384 w ws40_24 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 9601 384 w ws40_25 (by omega) (by omega)
      · by_cases hsplit : w < 10753
        · by_cases hsplit : w < 10369
          · exact windowFn ps40 score40 (total ps40) score40_eq 9985 384 w ws40_26 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 10369 384 w ws40_27 (by omega) (by omega)
        · by_cases hsplit : w < 11137
          · exact windowFn ps40 score40 (total ps40) score40_eq 10753 384 w ws40_28 (by omega) (by omega)
          · exact windowFn ps40 score40 (total ps40) score40_eq 11137 310 w ws40_29 (by omega) (by omega)

private theorem group40 {M : Nat} (hlo : 951 ≤ M) (hhi : M ≤ 955) : Target M := by
  have hpieces : checkPieces 945 17 ps40 = true := by decide +kernel
  refine assemble (W := 11446) (by decide) (by decide +kernel) hpieces ?_ ?_ weights40 ?_
  · omega
  · omega
  · decide +kernel

private def ps41 : Pieces :=
  [(846616, 847013, 32168),
  (1004345, 1004536, 71081),
  (415938, 416092, 42302),
  (617998, 618282, 16876),
  (1208729, 1209115, 31267),
  (1202209, 1202493, 49951),
  (115928, 116323, 18436),
  (811018, 811311, 19428),
  (131718, 131851, 80544),
  (84350, 85267, 18631),
  (848353, 848725, 22895),
  (1216493, 1217001, 20837),
  (617357, 617632, 84268),
  (89613, 90443, 23715),
  (613491, 613712, 33084),
  (990262, 990428, 53619),
  (997022, 997229, 71167),
  (992861, 993048, 64781),
  (635643, 635896, 45295),
  (1209981, 1210387, 45189),
  (1221669, 1222259, 27032),
  (845727, 846137, 44197),
  (843101, 843549, 23738),
  (1215163, 1215650, 59270),
  (504340, 504522, 83522),
  (994956, 995134, 49057),
  (621899, 622235, 77651),
  (65928, 67151, 19027),
  (817942, 818282, 52671),
  (826562, 827067, 31666),
  (814452, 814793, 27986),
  (504871, 505044, 43357),
  (492365, 492524, 73519),
  (76455, 77503, 31183),
  (490282, 490418, 55543),
  (612806, 613019, 52687)]

private def score41 (w : Nat) : Nat :=
  Nat.add (share w 846616 847013 32168) (Nat.add (share w 1004345 1004536 71081) (Nat.add (share w 415938 416092 42302) (Nat.add (share w 617998 618282 16876) (Nat.add (share w 1208729 1209115 31267) (Nat.add (share w 1202209 1202493 49951) (Nat.add (share w 115928 116323 18436) (Nat.add (share w 811018 811311 19428) (Nat.add (share w 131718 131851 80544) (Nat.add (share w 84350 85267 18631) (Nat.add (share w 848353 848725 22895) (Nat.add (share w 1216493 1217001 20837) (Nat.add (share w 617357 617632 84268) (Nat.add (share w 89613 90443 23715) (Nat.add (share w 613491 613712 33084) (Nat.add (share w 990262 990428 53619) (Nat.add (share w 997022 997229 71167) (Nat.add (share w 992861 993048 64781) (Nat.add (share w 635643 635896 45295) (Nat.add (share w 1209981 1210387 45189) (Nat.add (share w 1221669 1222259 27032) (Nat.add (share w 845727 846137 44197) (Nat.add (share w 843101 843549 23738) (Nat.add (share w 1215163 1215650 59270) (Nat.add (share w 504340 504522 83522) (Nat.add (share w 994956 995134 49057) (Nat.add (share w 621899 622235 77651) (Nat.add (share w 65928 67151 19027) (Nat.add (share w 817942 818282 52671) (Nat.add (share w 826562 827067 31666) (Nat.add (share w 814452 814793 27986) (Nat.add (share w 504871 505044 43357) (Nat.add (share w 492365 492524 73519) (Nat.add (share w 76455 77503 31183) (Nat.add (share w 490282 490418 55543) (Nat.add (share w 612806 613019 52687) (0))))))))))))))))))))))))))))))))))))
private theorem score41_eq (w : Nat) : score41 w = partialSum w ps41 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_0 : testFn score41 (19999 * 19 * total ps41) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_1 : testFn score41 (19999 * 19 * total ps41) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_2 : testFn score41 (19999 * 19 * total ps41) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_3 : testFn score41 (19999 * 19 * total ps41) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_4 : testFn score41 (19999 * 19 * total ps41) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_5 : testFn score41 (19999 * 19 * total ps41) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_6 : testFn score41 (19999 * 19 * total ps41) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_7 : testFn score41 (19999 * 19 * total ps41) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_8 : testFn score41 (19999 * 19 * total ps41) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_9 : testFn score41 (19999 * 19 * total ps41) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_10 : testFn score41 (19999 * 19 * total ps41) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_11 : testFn score41 (19999 * 19 * total ps41) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_12 : testFn score41 (19999 * 19 * total ps41) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_13 : testFn score41 (19999 * 19 * total ps41) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_14 : testFn score41 (19999 * 19 * total ps41) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_15 : testFn score41 (19999 * 19 * total ps41) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_16 : testFn score41 (19999 * 19 * total ps41) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_17 : testFn score41 (19999 * 19 * total ps41) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_18 : testFn score41 (19999 * 19 * total ps41) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_19 : testFn score41 (19999 * 19 * total ps41) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_20 : testFn score41 (19999 * 19 * total ps41) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_21 : testFn score41 (19999 * 19 * total ps41) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_22 : testFn score41 (19999 * 19 * total ps41) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_23 : testFn score41 (19999 * 19 * total ps41) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_24 : testFn score41 (19999 * 19 * total ps41) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws41_25 : testFn score41 (19999 * 19 * total ps41) 9601 202 = true := by
  decide +kernel

private theorem weights41 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9802) :
    100000 * partialSum w ps41 ≤ 19999 * (19 * w * total ps41) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps41 score41 (total ps41) score41_eq 1 384 w ws41_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps41 score41 (total ps41) score41_eq 385 384 w ws41_1 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 769 384 w ws41_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps41 score41 (total ps41) score41_eq 1153 384 w ws41_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps41 score41 (total ps41) score41_eq 1537 384 w ws41_4 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 1921 384 w ws41_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps41 score41 (total ps41) score41_eq 2305 384 w ws41_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps41 score41 (total ps41) score41_eq 2689 384 w ws41_7 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 3073 384 w ws41_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps41 score41 (total ps41) score41_eq 3457 384 w ws41_9 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 3841 384 w ws41_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps41 score41 (total ps41) score41_eq 4225 384 w ws41_11 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 4609 384 w ws41_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps41 score41 (total ps41) score41_eq 4993 384 w ws41_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps41 score41 (total ps41) score41_eq 5377 384 w ws41_14 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 5761 384 w ws41_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps41 score41 (total ps41) score41_eq 6145 384 w ws41_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps41 score41 (total ps41) score41_eq 6529 384 w ws41_17 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 6913 384 w ws41_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps41 score41 (total ps41) score41_eq 7297 384 w ws41_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps41 score41 (total ps41) score41_eq 7681 384 w ws41_20 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 8065 384 w ws41_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps41 score41 (total ps41) score41_eq 8449 384 w ws41_22 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 8833 384 w ws41_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps41 score41 (total ps41) score41_eq 9217 384 w ws41_24 (by omega) (by omega)
          · exact windowFn ps41 score41 (total ps41) score41_eq 9601 202 w ws41_25 (by omega) (by omega)

private theorem group41 {M : Nat} (hlo : 956 ≤ M) (hhi : M ≤ 960) : Target M := by
  have hpieces : checkPieces 950 17 ps41 = true := by decide +kernel
  refine assemble (W := 9802) (by decide) (by decide +kernel) hpieces ?_ ?_ weights41 ?_
  · omega
  · omega
  · decide +kernel

private def ps42 : Pieces :=
  [(811156, 811380, 64517),
  (1210229, 1210636, 52968),
  (712572, 712662, 98938),
  (502230, 502441, 22655),
  (823150, 823607, 37499),
  (73437, 74529, 18153),
  (504318, 504498, 48994),
  (990312, 990478, 130996),
  (814569, 814909, 23855),
  (713684, 713774, 50057),
  (1223102, 1223711, 7376),
  (509010, 509171, 63304),
  (1004835, 1005018, 76320),
  (76055, 77104, 23190),
  (625138, 625508, 43886),
  (133646, 133747, 176623),
  (829178, 829705, 18352),
  (359138, 359222, 94413),
  (817990, 818377, 20770),
  (819724, 820134, 13435),
  (1215378, 1215866, 35115),
  (1221786, 1222375, 31972),
  (816305, 816616, 42044),
  (634934, 635194, 53050),
  (498072, 498296, 65565),
  (357281, 357376, 76632),
  (505374, 505540, 53727),
  (849145, 849504, 11960),
  (627097, 627446, 36070),
  (610332, 610509, 29041),
  (626443, 626799, 56188),
  (992898, 993084, 90817),
  (1230826, 1231556, 11479),
  (110086, 110575, 44688),
  (47259, 48783, 9135),
  (107468, 108000, 37738),
  (832610, 833195, 18068),
  (1202505, 1202791, 40078),
  (855264, 855534, 33866),
  (1197355, 1197561, 20479)]

private def score42 (w : Nat) : Nat :=
  Nat.add (share w 811156 811380 64517) (Nat.add (share w 1210229 1210636 52968) (Nat.add (share w 712572 712662 98938) (Nat.add (share w 502230 502441 22655) (Nat.add (share w 823150 823607 37499) (Nat.add (share w 73437 74529 18153) (Nat.add (share w 504318 504498 48994) (Nat.add (share w 990312 990478 130996) (Nat.add (share w 814569 814909 23855) (Nat.add (share w 713684 713774 50057) (Nat.add (share w 1223102 1223711 7376) (Nat.add (share w 509010 509171 63304) (Nat.add (share w 1004835 1005018 76320) (Nat.add (share w 76055 77104 23190) (Nat.add (share w 625138 625508 43886) (Nat.add (share w 133646 133747 176623) (Nat.add (share w 829178 829705 18352) (Nat.add (share w 359138 359222 94413) (Nat.add (share w 817990 818377 20770) (Nat.add (share w 819724 820134 13435) (Nat.add (share w 1215378 1215866 35115) (Nat.add (share w 1221786 1222375 31972) (Nat.add (share w 816305 816616 42044) (Nat.add (share w 634934 635194 53050) (Nat.add (share w 498072 498296 65565) (Nat.add (share w 357281 357376 76632) (Nat.add (share w 505374 505540 53727) (Nat.add (share w 849145 849504 11960) (Nat.add (share w 627097 627446 36070) (Nat.add (share w 610332 610509 29041) (Nat.add (share w 626443 626799 56188) (Nat.add (share w 992898 993084 90817) (Nat.add (share w 1230826 1231556 11479) (Nat.add (share w 110086 110575 44688) (Nat.add (share w 47259 48783 9135) (Nat.add (share w 107468 108000 37738) (Nat.add (share w 832610 833195 18068) (Nat.add (share w 1202505 1202791 40078) (Nat.add (share w 855264 855534 33866) (Nat.add (share w 1197355 1197561 20479) (0))))))))))))))))))))))))))))))))))))))))
private theorem score42_eq (w : Nat) : score42 w = partialSum w ps42 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_0 : testFn score42 (19999 * 19 * total ps42) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_1 : testFn score42 (19999 * 19 * total ps42) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_2 : testFn score42 (19999 * 19 * total ps42) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_3 : testFn score42 (19999 * 19 * total ps42) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_4 : testFn score42 (19999 * 19 * total ps42) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_5 : testFn score42 (19999 * 19 * total ps42) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_6 : testFn score42 (19999 * 19 * total ps42) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_7 : testFn score42 (19999 * 19 * total ps42) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_8 : testFn score42 (19999 * 19 * total ps42) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_9 : testFn score42 (19999 * 19 * total ps42) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_10 : testFn score42 (19999 * 19 * total ps42) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_11 : testFn score42 (19999 * 19 * total ps42) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_12 : testFn score42 (19999 * 19 * total ps42) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_13 : testFn score42 (19999 * 19 * total ps42) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_14 : testFn score42 (19999 * 19 * total ps42) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_15 : testFn score42 (19999 * 19 * total ps42) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_16 : testFn score42 (19999 * 19 * total ps42) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_17 : testFn score42 (19999 * 19 * total ps42) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_18 : testFn score42 (19999 * 19 * total ps42) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_19 : testFn score42 (19999 * 19 * total ps42) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_20 : testFn score42 (19999 * 19 * total ps42) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_21 : testFn score42 (19999 * 19 * total ps42) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_22 : testFn score42 (19999 * 19 * total ps42) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_23 : testFn score42 (19999 * 19 * total ps42) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_24 : testFn score42 (19999 * 19 * total ps42) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_25 : testFn score42 (19999 * 19 * total ps42) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_26 : testFn score42 (19999 * 19 * total ps42) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_27 : testFn score42 (19999 * 19 * total ps42) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_28 : testFn score42 (19999 * 19 * total ps42) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_29 : testFn score42 (19999 * 19 * total ps42) 11137 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws42_30 : testFn score42 (19999 * 19 * total ps42) 11521 42 = true := by
  decide +kernel

private theorem weights42 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11562) :
    100000 * partialSum w ps42 ≤ 19999 * (19 * w * total ps42) := by
  by_cases hsplit : w < 5761
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps42 score42 (total ps42) score42_eq 1 384 w ws42_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps42 score42 (total ps42) score42_eq 385 384 w ws42_1 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 769 384 w ws42_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps42 score42 (total ps42) score42_eq 1153 384 w ws42_3 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 1537 384 w ws42_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps42 score42 (total ps42) score42_eq 1921 384 w ws42_5 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 2305 384 w ws42_6 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3457
        · by_cases hsplit : w < 3073
          · exact windowFn ps42 score42 (total ps42) score42_eq 2689 384 w ws42_7 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 3073 384 w ws42_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps42 score42 (total ps42) score42_eq 3457 384 w ws42_9 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 3841 384 w ws42_10 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · by_cases hsplit : w < 4609
          · exact windowFn ps42 score42 (total ps42) score42_eq 4225 384 w ws42_11 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 4609 384 w ws42_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps42 score42 (total ps42) score42_eq 4993 384 w ws42_13 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 5377 384 w ws42_14 (by omega) (by omega)
  · by_cases hsplit : w < 8833
    · by_cases hsplit : w < 7297
      · by_cases hsplit : w < 6529
        · by_cases hsplit : w < 6145
          · exact windowFn ps42 score42 (total ps42) score42_eq 5761 384 w ws42_15 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 6145 384 w ws42_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps42 score42 (total ps42) score42_eq 6529 384 w ws42_17 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 6913 384 w ws42_18 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · by_cases hsplit : w < 7681
          · exact windowFn ps42 score42 (total ps42) score42_eq 7297 384 w ws42_19 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 7681 384 w ws42_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps42 score42 (total ps42) score42_eq 8065 384 w ws42_21 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 8449 384 w ws42_22 (by omega) (by omega)
    · by_cases hsplit : w < 10369
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps42 score42 (total ps42) score42_eq 8833 384 w ws42_23 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 9217 384 w ws42_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps42 score42 (total ps42) score42_eq 9601 384 w ws42_25 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 9985 384 w ws42_26 (by omega) (by omega)
      · by_cases hsplit : w < 11137
        · by_cases hsplit : w < 10753
          · exact windowFn ps42 score42 (total ps42) score42_eq 10369 384 w ws42_27 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 10753 384 w ws42_28 (by omega) (by omega)
        · by_cases hsplit : w < 11521
          · exact windowFn ps42 score42 (total ps42) score42_eq 11137 384 w ws42_29 (by omega) (by omega)
          · exact windowFn ps42 score42 (total ps42) score42_eq 11521 42 w ws42_30 (by omega) (by omega)

private theorem group42 {M : Nat} (hlo : 961 ≤ M) (hhi : M ≤ 965) : Target M := by
  have hpieces : checkPieces 955 17 ps42 = true := by decide +kernel
  refine assemble (W := 11562) (by decide) (by decide +kernel) hpieces ?_ ?_ weights42 ?_
  · omega
  · omega
  · decide +kernel

private def ps43 : Pieces :=
  [(1248851, 1249862, 8017),
  (67846, 69166, 25161),
  (614848, 615128, 32150),
  (1003256, 1003458, 44957),
  (492949, 493113, 41456),
  (140763, 141035, 55490),
  (135554, 135901, 38005),
  (1205172, 1205592, 41699),
  (148575, 148735, 103403),
  (826624, 827126, 28982),
  (143367, 143602, 45289),
  (1008954, 1009133, 78974),
  (510023, 510173, 89923),
  (1221902, 1222547, 37545),
  (1211635, 1212141, 35741),
  (132950, 133335, 28032),
  (57429, 58899, 21823),
  (623205, 623563, 58089),
  (633574, 633848, 31213),
  (839534, 840049, 29311),
  (611647, 611842, 105864),
  (506894, 507073, 64890),
  (849929, 850327, 24420),
  (818037, 818470, 34456),
  (104304, 105101, 18185),
  (988807, 988959, 75097),
  (632950, 633232, 30796),
  (846492, 846887, 33133),
  (99096, 99967, 23208),
  (138158, 138468, 30984),
  (854304, 854587, 46492),
  (496025, 496224, 56613),
  (810321, 810674, 29090),
  (992404, 992586, 72051),
  (822335, 822779, 15954)]

private def score43 (w : Nat) : Nat :=
  Nat.add (share w 1248851 1249862 8017) (Nat.add (share w 67846 69166 25161) (Nat.add (share w 614848 615128 32150) (Nat.add (share w 1003256 1003458 44957) (Nat.add (share w 492949 493113 41456) (Nat.add (share w 140763 141035 55490) (Nat.add (share w 135554 135901 38005) (Nat.add (share w 1205172 1205592 41699) (Nat.add (share w 148575 148735 103403) (Nat.add (share w 826624 827126 28982) (Nat.add (share w 143367 143602 45289) (Nat.add (share w 1008954 1009133 78974) (Nat.add (share w 510023 510173 89923) (Nat.add (share w 1221902 1222547 37545) (Nat.add (share w 1211635 1212141 35741) (Nat.add (share w 132950 133335 28032) (Nat.add (share w 57429 58899 21823) (Nat.add (share w 623205 623563 58089) (Nat.add (share w 633574 633848 31213) (Nat.add (share w 839534 840049 29311) (Nat.add (share w 611647 611842 105864) (Nat.add (share w 506894 507073 64890) (Nat.add (share w 849929 850327 24420) (Nat.add (share w 818037 818470 34456) (Nat.add (share w 104304 105101 18185) (Nat.add (share w 988807 988959 75097) (Nat.add (share w 632950 633232 30796) (Nat.add (share w 846492 846887 33133) (Nat.add (share w 99096 99967 23208) (Nat.add (share w 138158 138468 30984) (Nat.add (share w 854304 854587 46492) (Nat.add (share w 496025 496224 56613) (Nat.add (share w 810321 810674 29090) (Nat.add (share w 992404 992586 72051) (Nat.add (share w 822335 822779 15954) (0)))))))))))))))))))))))))))))))))))
private theorem score43_eq (w : Nat) : score43 w = partialSum w ps43 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_0 : testFn score43 (19999 * 19 * total ps43) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_1 : testFn score43 (19999 * 19 * total ps43) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_2 : testFn score43 (19999 * 19 * total ps43) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_3 : testFn score43 (19999 * 19 * total ps43) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_4 : testFn score43 (19999 * 19 * total ps43) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_5 : testFn score43 (19999 * 19 * total ps43) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_6 : testFn score43 (19999 * 19 * total ps43) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_7 : testFn score43 (19999 * 19 * total ps43) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_8 : testFn score43 (19999 * 19 * total ps43) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_9 : testFn score43 (19999 * 19 * total ps43) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_10 : testFn score43 (19999 * 19 * total ps43) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_11 : testFn score43 (19999 * 19 * total ps43) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_12 : testFn score43 (19999 * 19 * total ps43) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_13 : testFn score43 (19999 * 19 * total ps43) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_14 : testFn score43 (19999 * 19 * total ps43) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_15 : testFn score43 (19999 * 19 * total ps43) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_16 : testFn score43 (19999 * 19 * total ps43) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_17 : testFn score43 (19999 * 19 * total ps43) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_18 : testFn score43 (19999 * 19 * total ps43) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_19 : testFn score43 (19999 * 19 * total ps43) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_20 : testFn score43 (19999 * 19 * total ps43) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_21 : testFn score43 (19999 * 19 * total ps43) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_22 : testFn score43 (19999 * 19 * total ps43) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_23 : testFn score43 (19999 * 19 * total ps43) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws43_24 : testFn score43 (19999 * 19 * total ps43) 9217 214 = true := by
  decide +kernel

private theorem weights43 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9430) :
    100000 * partialSum w ps43 ≤ 19999 * (19 * w * total ps43) := by
  by_cases hsplit : w < 4609
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps43 score43 (total ps43) score43_eq 1 384 w ws43_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps43 score43 (total ps43) score43_eq 385 384 w ws43_1 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 769 384 w ws43_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps43 score43 (total ps43) score43_eq 1153 384 w ws43_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps43 score43 (total ps43) score43_eq 1537 384 w ws43_4 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 1921 384 w ws43_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps43 score43 (total ps43) score43_eq 2305 384 w ws43_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps43 score43 (total ps43) score43_eq 2689 384 w ws43_7 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 3073 384 w ws43_8 (by omega) (by omega)
      · by_cases hsplit : w < 3841
        · exact windowFn ps43 score43 (total ps43) score43_eq 3457 384 w ws43_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps43 score43 (total ps43) score43_eq 3841 384 w ws43_10 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 4225 384 w ws43_11 (by omega) (by omega)
  · by_cases hsplit : w < 6913
    · by_cases hsplit : w < 5761
      · by_cases hsplit : w < 4993
        · exact windowFn ps43 score43 (total ps43) score43_eq 4609 384 w ws43_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps43 score43 (total ps43) score43_eq 4993 384 w ws43_13 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 5377 384 w ws43_14 (by omega) (by omega)
      · by_cases hsplit : w < 6145
        · exact windowFn ps43 score43 (total ps43) score43_eq 5761 384 w ws43_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps43 score43 (total ps43) score43_eq 6145 384 w ws43_16 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 6529 384 w ws43_17 (by omega) (by omega)
    · by_cases hsplit : w < 8065
      · by_cases hsplit : w < 7297
        · exact windowFn ps43 score43 (total ps43) score43_eq 6913 384 w ws43_18 (by omega) (by omega)
        · by_cases hsplit : w < 7681
          · exact windowFn ps43 score43 (total ps43) score43_eq 7297 384 w ws43_19 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 7681 384 w ws43_20 (by omega) (by omega)
      · by_cases hsplit : w < 8833
        · by_cases hsplit : w < 8449
          · exact windowFn ps43 score43 (total ps43) score43_eq 8065 384 w ws43_21 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 8449 384 w ws43_22 (by omega) (by omega)
        · by_cases hsplit : w < 9217
          · exact windowFn ps43 score43 (total ps43) score43_eq 8833 384 w ws43_23 (by omega) (by omega)
          · exact windowFn ps43 score43 (total ps43) score43_eq 9217 214 w ws43_24 (by omega) (by omega)

private theorem group43 {M : Nat} (hlo : 966 ≤ M) (hhi : M ≤ 968) : Target M := by
  have hpieces : checkPieces 960 15 ps43 = true := by decide +kernel
  refine assemble (W := 9430) (by decide) (by decide +kernel) hpieces ?_ ?_ weights43 ?_
  · omega
  · omega
  · decide +kernel

private def ps44 : Pieces :=
  [(1001690, 1001910, 26280),
  (103979, 104564, 28177),
  (413822, 413942, 59445),
  (59846, 61152, 13589),
  (1206679, 1207028, 69038),
  (712956, 713037, 54621),
  (509971, 510121, 79874),
  (634852, 635111, 62349),
  (830912, 831469, 26006),
  (1009453, 1009579, 56868),
  (132536, 132654, 80419),
  (1215661, 1216149, 33408),
  (811292, 811585, 37126),
  (75423, 76474, 15524),
  (818131, 818516, 48284),
  (88403, 89242, 19533),
  (832617, 833196, 19480),
  (359495, 359577, 240153),
  (996049, 996240, 111375),
  (1220768, 1221336, 30823),
  (622574, 622916, 26601),
  (623220, 623569, 29211),
  (80615, 81581, 34229),
  (984751, 984869, 75221),
  (815575, 815925, 49225),
  (850759, 851092, 33663),
  (627080, 627426, 39319),
  (1210554, 1210963, 48235),
  (990942, 991064, 102022),
  (989879, 990039, 67601),
  (509444, 509598, 64318),
  (505318, 505483, 71245),
  (851643, 851963, 41677),
  (1193898, 1194048, 30798),
  (639371, 639578, 64618),
  (627730, 628057, 54197)]

private def score44 (w : Nat) : Nat :=
  Nat.add (share w 1001690 1001910 26280) (Nat.add (share w 103979 104564 28177) (Nat.add (share w 413822 413942 59445) (Nat.add (share w 59846 61152 13589) (Nat.add (share w 1206679 1207028 69038) (Nat.add (share w 712956 713037 54621) (Nat.add (share w 509971 510121 79874) (Nat.add (share w 634852 635111 62349) (Nat.add (share w 830912 831469 26006) (Nat.add (share w 1009453 1009579 56868) (Nat.add (share w 132536 132654 80419) (Nat.add (share w 1215661 1216149 33408) (Nat.add (share w 811292 811585 37126) (Nat.add (share w 75423 76474 15524) (Nat.add (share w 818131 818516 48284) (Nat.add (share w 88403 89242 19533) (Nat.add (share w 832617 833196 19480) (Nat.add (share w 359495 359577 240153) (Nat.add (share w 996049 996240 111375) (Nat.add (share w 1220768 1221336 30823) (Nat.add (share w 622574 622916 26601) (Nat.add (share w 623220 623569 29211) (Nat.add (share w 80615 81581 34229) (Nat.add (share w 984751 984869 75221) (Nat.add (share w 815575 815925 49225) (Nat.add (share w 850759 851092 33663) (Nat.add (share w 627080 627426 39319) (Nat.add (share w 1210554 1210963 48235) (Nat.add (share w 990942 991064 102022) (Nat.add (share w 989879 990039 67601) (Nat.add (share w 509444 509598 64318) (Nat.add (share w 505318 505483 71245) (Nat.add (share w 851643 851963 41677) (Nat.add (share w 1193898 1194048 30798) (Nat.add (share w 639371 639578 64618) (Nat.add (share w 627730 628057 54197) (0))))))))))))))))))))))))))))))))))))
private theorem score44_eq (w : Nat) : score44 w = partialSum w ps44 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_0 : testFn score44 (19999 * 19 * total ps44) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_1 : testFn score44 (19999 * 19 * total ps44) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_2 : testFn score44 (19999 * 19 * total ps44) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_3 : testFn score44 (19999 * 19 * total ps44) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_4 : testFn score44 (19999 * 19 * total ps44) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_5 : testFn score44 (19999 * 19 * total ps44) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_6 : testFn score44 (19999 * 19 * total ps44) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_7 : testFn score44 (19999 * 19 * total ps44) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_8 : testFn score44 (19999 * 19 * total ps44) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_9 : testFn score44 (19999 * 19 * total ps44) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_10 : testFn score44 (19999 * 19 * total ps44) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_11 : testFn score44 (19999 * 19 * total ps44) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_12 : testFn score44 (19999 * 19 * total ps44) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_13 : testFn score44 (19999 * 19 * total ps44) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_14 : testFn score44 (19999 * 19 * total ps44) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_15 : testFn score44 (19999 * 19 * total ps44) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_16 : testFn score44 (19999 * 19 * total ps44) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_17 : testFn score44 (19999 * 19 * total ps44) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_18 : testFn score44 (19999 * 19 * total ps44) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_19 : testFn score44 (19999 * 19 * total ps44) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_20 : testFn score44 (19999 * 19 * total ps44) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_21 : testFn score44 (19999 * 19 * total ps44) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_22 : testFn score44 (19999 * 19 * total ps44) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_23 : testFn score44 (19999 * 19 * total ps44) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_24 : testFn score44 (19999 * 19 * total ps44) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_25 : testFn score44 (19999 * 19 * total ps44) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_26 : testFn score44 (19999 * 19 * total ps44) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_27 : testFn score44 (19999 * 19 * total ps44) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_28 : testFn score44 (19999 * 19 * total ps44) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_29 : testFn score44 (19999 * 19 * total ps44) 11137 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_30 : testFn score44 (19999 * 19 * total ps44) 11521 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws44_31 : testFn score44 (19999 * 19 * total ps44) 11905 34 = true := by
  decide +kernel

private theorem weights44 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11938) :
    100000 * partialSum w ps44 ≤ 19999 * (19 * w * total ps44) := by
  by_cases hsplit : w < 6145
  · by_cases hsplit : w < 3073
    · by_cases hsplit : w < 1537
      · by_cases hsplit : w < 769
        · by_cases hsplit : w < 385
          · exact windowFn ps44 score44 (total ps44) score44_eq 1 384 w ws44_0 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 385 384 w ws44_1 (by omega) (by omega)
        · by_cases hsplit : w < 1153
          · exact windowFn ps44 score44 (total ps44) score44_eq 769 384 w ws44_2 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 1153 384 w ws44_3 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · by_cases hsplit : w < 1921
          · exact windowFn ps44 score44 (total ps44) score44_eq 1537 384 w ws44_4 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 1921 384 w ws44_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps44 score44 (total ps44) score44_eq 2305 384 w ws44_6 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 2689 384 w ws44_7 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 3841
        · by_cases hsplit : w < 3457
          · exact windowFn ps44 score44 (total ps44) score44_eq 3073 384 w ws44_8 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 3457 384 w ws44_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps44 score44 (total ps44) score44_eq 3841 384 w ws44_10 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 4225 384 w ws44_11 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · by_cases hsplit : w < 4993
          · exact windowFn ps44 score44 (total ps44) score44_eq 4609 384 w ws44_12 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 4993 384 w ws44_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps44 score44 (total ps44) score44_eq 5377 384 w ws44_14 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 5761 384 w ws44_15 (by omega) (by omega)
  · by_cases hsplit : w < 9217
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps44 score44 (total ps44) score44_eq 6145 384 w ws44_16 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 6529 384 w ws44_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps44 score44 (total ps44) score44_eq 6913 384 w ws44_18 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 7297 384 w ws44_19 (by omega) (by omega)
      · by_cases hsplit : w < 8449
        · by_cases hsplit : w < 8065
          · exact windowFn ps44 score44 (total ps44) score44_eq 7681 384 w ws44_20 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 8065 384 w ws44_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps44 score44 (total ps44) score44_eq 8449 384 w ws44_22 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 8833 384 w ws44_23 (by omega) (by omega)
    · by_cases hsplit : w < 10753
      · by_cases hsplit : w < 9985
        · by_cases hsplit : w < 9601
          · exact windowFn ps44 score44 (total ps44) score44_eq 9217 384 w ws44_24 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 9601 384 w ws44_25 (by omega) (by omega)
        · by_cases hsplit : w < 10369
          · exact windowFn ps44 score44 (total ps44) score44_eq 9985 384 w ws44_26 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 10369 384 w ws44_27 (by omega) (by omega)
      · by_cases hsplit : w < 11521
        · by_cases hsplit : w < 11137
          · exact windowFn ps44 score44 (total ps44) score44_eq 10753 384 w ws44_28 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 11137 384 w ws44_29 (by omega) (by omega)
        · by_cases hsplit : w < 11905
          · exact windowFn ps44 score44 (total ps44) score44_eq 11521 384 w ws44_30 (by omega) (by omega)
          · exact windowFn ps44 score44 (total ps44) score44_eq 11905 34 w ws44_31 (by omega) (by omega)

private theorem group44 {M : Nat} (hlo : 969 ≤ M) (hhi : M ≤ 973) : Target M := by
  have hpieces : checkPieces 963 17 ps44 = true := by decide +kernel
  refine assemble (W := 11938) (by decide) (by decide +kernel) hpieces ?_ ?_ weights44 ?_
  · omega
  · omega
  · decide +kernel

private def ps45 : Pieces :=
  [(995033, 995235, 27563),
  (614304, 614533, 51894),
  (625136, 625501, 30378),
  (77616, 78626, 23112),
  (1215801, 1216289, 36322),
  (846370, 846763, 43734),
  (623227, 623575, 38997),
  (417662, 417806, 35451),
  (503232, 503426, 84156),
  (844661, 845079, 41775),
  (816513, 816874, 20344),
  (998610, 998834, 33952),
  (806340, 806565, 58218),
  (1213257, 1213707, 22886),
  (612431, 612634, 91771),
  (131851, 131980, 117427),
  (56955, 58301, 13168),
  (851529, 851849, 47028),
  (1212024, 1212454, 51781),
  (833470, 834047, 28315),
  (98277, 98951, 40289),
  (989931, 990090, 58385),
  (509920, 510069, 117728),
  (1201862, 1202134, 41716),
  (134434, 134520, 119786),
  (1008908, 1009040, 100759),
  (819056, 819451, 31444),
  (124103, 124358, 46395),
  (1000136, 1000375, 39412),
  (991470, 991599, 63003),
  (418093, 418233, 64963),
  (636734, 636970, 44406),
  (103442, 104032, 8960),
  (633504, 633776, 42792),
  (93112, 93870, 19340),
  (620684, 620998, 37460),
  (1225974, 1226620, 16945),
  (497584, 497800, 59395)]

private def score45 (w : Nat) : Nat :=
  Nat.add (share w 995033 995235 27563) (Nat.add (share w 614304 614533 51894) (Nat.add (share w 625136 625501 30378) (Nat.add (share w 77616 78626 23112) (Nat.add (share w 1215801 1216289 36322) (Nat.add (share w 846370 846763 43734) (Nat.add (share w 623227 623575 38997) (Nat.add (share w 417662 417806 35451) (Nat.add (share w 503232 503426 84156) (Nat.add (share w 844661 845079 41775) (Nat.add (share w 816513 816874 20344) (Nat.add (share w 998610 998834 33952) (Nat.add (share w 806340 806565 58218) (Nat.add (share w 1213257 1213707 22886) (Nat.add (share w 612431 612634 91771) (Nat.add (share w 131851 131980 117427) (Nat.add (share w 56955 58301 13168) (Nat.add (share w 851529 851849 47028) (Nat.add (share w 1212024 1212454 51781) (Nat.add (share w 833470 834047 28315) (Nat.add (share w 98277 98951 40289) (Nat.add (share w 989931 990090 58385) (Nat.add (share w 509920 510069 117728) (Nat.add (share w 1201862 1202134 41716) (Nat.add (share w 134434 134520 119786) (Nat.add (share w 1008908 1009040 100759) (Nat.add (share w 819056 819451 31444) (Nat.add (share w 124103 124358 46395) (Nat.add (share w 1000136 1000375 39412) (Nat.add (share w 991470 991599 63003) (Nat.add (share w 418093 418233 64963) (Nat.add (share w 636734 636970 44406) (Nat.add (share w 103442 104032 8960) (Nat.add (share w 633504 633776 42792) (Nat.add (share w 93112 93870 19340) (Nat.add (share w 620684 620998 37460) (Nat.add (share w 1225974 1226620 16945) (Nat.add (share w 497584 497800 59395) (0))))))))))))))))))))))))))))))))))))))
private theorem score45_eq (w : Nat) : score45 w = partialSum w ps45 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_0 : testFn score45 (19999 * 19 * total ps45) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_1 : testFn score45 (19999 * 19 * total ps45) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_2 : testFn score45 (19999 * 19 * total ps45) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_3 : testFn score45 (19999 * 19 * total ps45) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_4 : testFn score45 (19999 * 19 * total ps45) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_5 : testFn score45 (19999 * 19 * total ps45) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_6 : testFn score45 (19999 * 19 * total ps45) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_7 : testFn score45 (19999 * 19 * total ps45) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_8 : testFn score45 (19999 * 19 * total ps45) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_9 : testFn score45 (19999 * 19 * total ps45) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_10 : testFn score45 (19999 * 19 * total ps45) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_11 : testFn score45 (19999 * 19 * total ps45) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_12 : testFn score45 (19999 * 19 * total ps45) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_13 : testFn score45 (19999 * 19 * total ps45) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_14 : testFn score45 (19999 * 19 * total ps45) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_15 : testFn score45 (19999 * 19 * total ps45) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_16 : testFn score45 (19999 * 19 * total ps45) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_17 : testFn score45 (19999 * 19 * total ps45) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_18 : testFn score45 (19999 * 19 * total ps45) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_19 : testFn score45 (19999 * 19 * total ps45) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_20 : testFn score45 (19999 * 19 * total ps45) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_21 : testFn score45 (19999 * 19 * total ps45) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_22 : testFn score45 (19999 * 19 * total ps45) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_23 : testFn score45 (19999 * 19 * total ps45) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_24 : testFn score45 (19999 * 19 * total ps45) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_25 : testFn score45 (19999 * 19 * total ps45) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_26 : testFn score45 (19999 * 19 * total ps45) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_27 : testFn score45 (19999 * 19 * total ps45) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_28 : testFn score45 (19999 * 19 * total ps45) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws45_29 : testFn score45 (19999 * 19 * total ps45) 11137 229 = true := by
  decide +kernel

private theorem weights45 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11365) :
    100000 * partialSum w ps45 ≤ 19999 * (19 * w * total ps45) := by
  by_cases hsplit : w < 5761
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps45 score45 (total ps45) score45_eq 1 384 w ws45_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps45 score45 (total ps45) score45_eq 385 384 w ws45_1 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 769 384 w ws45_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps45 score45 (total ps45) score45_eq 1153 384 w ws45_3 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 1537 384 w ws45_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps45 score45 (total ps45) score45_eq 1921 384 w ws45_5 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 2305 384 w ws45_6 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3457
        · by_cases hsplit : w < 3073
          · exact windowFn ps45 score45 (total ps45) score45_eq 2689 384 w ws45_7 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 3073 384 w ws45_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps45 score45 (total ps45) score45_eq 3457 384 w ws45_9 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 3841 384 w ws45_10 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · by_cases hsplit : w < 4609
          · exact windowFn ps45 score45 (total ps45) score45_eq 4225 384 w ws45_11 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 4609 384 w ws45_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps45 score45 (total ps45) score45_eq 4993 384 w ws45_13 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 5377 384 w ws45_14 (by omega) (by omega)
  · by_cases hsplit : w < 8449
    · by_cases hsplit : w < 6913
      · by_cases hsplit : w < 6145
        · exact windowFn ps45 score45 (total ps45) score45_eq 5761 384 w ws45_15 (by omega) (by omega)
        · by_cases hsplit : w < 6529
          · exact windowFn ps45 score45 (total ps45) score45_eq 6145 384 w ws45_16 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 6529 384 w ws45_17 (by omega) (by omega)
      · by_cases hsplit : w < 7681
        · by_cases hsplit : w < 7297
          · exact windowFn ps45 score45 (total ps45) score45_eq 6913 384 w ws45_18 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 7297 384 w ws45_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps45 score45 (total ps45) score45_eq 7681 384 w ws45_20 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 8065 384 w ws45_21 (by omega) (by omega)
    · by_cases hsplit : w < 9985
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps45 score45 (total ps45) score45_eq 8449 384 w ws45_22 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 8833 384 w ws45_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps45 score45 (total ps45) score45_eq 9217 384 w ws45_24 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 9601 384 w ws45_25 (by omega) (by omega)
      · by_cases hsplit : w < 10753
        · by_cases hsplit : w < 10369
          · exact windowFn ps45 score45 (total ps45) score45_eq 9985 384 w ws45_26 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 10369 384 w ws45_27 (by omega) (by omega)
        · by_cases hsplit : w < 11137
          · exact windowFn ps45 score45 (total ps45) score45_eq 10753 384 w ws45_28 (by omega) (by omega)
          · exact windowFn ps45 score45 (total ps45) score45_eq 11137 229 w ws45_29 (by omega) (by omega)

private theorem group45 {M : Nat} (hlo : 974 ≤ M) (hhi : M ≤ 978) : Target M := by
  have hpieces : checkPieces 968 17 ps45 = true := by decide +kernel
  refine assemble (W := 11365) (by decide) (by decide +kernel) hpieces ?_ ?_ weights45 ?_
  · omega
  · omega
  · decide +kernel

private def ps46 : Pieces :=
  [(830083, 830634, 26341),
  (819931, 820377, 23141),
  (858306, 858529, 31132),
  (997596, 997818, 43145),
  (144021, 144243, 26392),
  (835182, 835732, 10011),
  (629632, 629947, 25125),
  (998107, 998324, 21501),
  (488435, 488606, 37561),
  (146590, 146776, 84908),
  (639253, 639460, 60570),
  (802165, 802429, 27479),
  (56662, 58124, 13320),
  (97772, 98650, 34575),
  (1207030, 1207470, 26155),
  (115758, 116381, 30170),
  (827545, 828070, 35910),
  (613102, 613314, 72460),
  (618795, 619083, 53752),
  (1208340, 1208797, 58358),
  (113188, 113848, 15983),
  (1002700, 1002906, 54728),
  (492020, 492172, 77294),
  (632202, 632488, 45168),
  (988447, 988594, 104542),
  (1213406, 1213930, 32438),
  (1069381, 1069466, 128916),
  (799626, 799865, 44608),
  (509347, 509501, 35924),
  (133743, 134111, 63460),
  (998610, 998840, 76847),
  (136313, 136644, 20625),
  (1231137, 1231897, 21904),
  (847158, 847582, 61198),
  (120896, 121447, 37795),
  (622594, 622941, 31497),
  (1239992, 1240871, 9342)]

private def score46 (w : Nat) : Nat :=
  Nat.add (share w 830083 830634 26341) (Nat.add (share w 819931 820377 23141) (Nat.add (share w 858306 858529 31132) (Nat.add (share w 997596 997818 43145) (Nat.add (share w 144021 144243 26392) (Nat.add (share w 835182 835732 10011) (Nat.add (share w 629632 629947 25125) (Nat.add (share w 998107 998324 21501) (Nat.add (share w 488435 488606 37561) (Nat.add (share w 146590 146776 84908) (Nat.add (share w 639253 639460 60570) (Nat.add (share w 802165 802429 27479) (Nat.add (share w 56662 58124 13320) (Nat.add (share w 97772 98650 34575) (Nat.add (share w 1207030 1207470 26155) (Nat.add (share w 115758 116381 30170) (Nat.add (share w 827545 828070 35910) (Nat.add (share w 613102 613314 72460) (Nat.add (share w 618795 619083 53752) (Nat.add (share w 1208340 1208797 58358) (Nat.add (share w 113188 113848 15983) (Nat.add (share w 1002700 1002906 54728) (Nat.add (share w 492020 492172 77294) (Nat.add (share w 632202 632488 45168) (Nat.add (share w 988447 988594 104542) (Nat.add (share w 1213406 1213930 32438) (Nat.add (share w 1069381 1069466 128916) (Nat.add (share w 799626 799865 44608) (Nat.add (share w 509347 509501 35924) (Nat.add (share w 133743 134111 63460) (Nat.add (share w 998610 998840 76847) (Nat.add (share w 136313 136644 20625) (Nat.add (share w 1231137 1231897 21904) (Nat.add (share w 847158 847582 61198) (Nat.add (share w 120896 121447 37795) (Nat.add (share w 622594 622941 31497) (Nat.add (share w 1239992 1240871 9342) (0)))))))))))))))))))))))))))))))))))))
private theorem score46_eq (w : Nat) : score46 w = partialSum w ps46 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_0 : testFn score46 (19999 * 19 * total ps46) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_1 : testFn score46 (19999 * 19 * total ps46) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_2 : testFn score46 (19999 * 19 * total ps46) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_3 : testFn score46 (19999 * 19 * total ps46) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_4 : testFn score46 (19999 * 19 * total ps46) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_5 : testFn score46 (19999 * 19 * total ps46) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_6 : testFn score46 (19999 * 19 * total ps46) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_7 : testFn score46 (19999 * 19 * total ps46) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_8 : testFn score46 (19999 * 19 * total ps46) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_9 : testFn score46 (19999 * 19 * total ps46) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_10 : testFn score46 (19999 * 19 * total ps46) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_11 : testFn score46 (19999 * 19 * total ps46) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_12 : testFn score46 (19999 * 19 * total ps46) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_13 : testFn score46 (19999 * 19 * total ps46) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_14 : testFn score46 (19999 * 19 * total ps46) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_15 : testFn score46 (19999 * 19 * total ps46) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_16 : testFn score46 (19999 * 19 * total ps46) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_17 : testFn score46 (19999 * 19 * total ps46) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_18 : testFn score46 (19999 * 19 * total ps46) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_19 : testFn score46 (19999 * 19 * total ps46) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_20 : testFn score46 (19999 * 19 * total ps46) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_21 : testFn score46 (19999 * 19 * total ps46) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_22 : testFn score46 (19999 * 19 * total ps46) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_23 : testFn score46 (19999 * 19 * total ps46) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_24 : testFn score46 (19999 * 19 * total ps46) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws46_25 : testFn score46 (19999 * 19 * total ps46) 9601 247 = true := by
  decide +kernel

private theorem weights46 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9847) :
    100000 * partialSum w ps46 ≤ 19999 * (19 * w * total ps46) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps46 score46 (total ps46) score46_eq 1 384 w ws46_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps46 score46 (total ps46) score46_eq 385 384 w ws46_1 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 769 384 w ws46_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps46 score46 (total ps46) score46_eq 1153 384 w ws46_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps46 score46 (total ps46) score46_eq 1537 384 w ws46_4 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 1921 384 w ws46_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps46 score46 (total ps46) score46_eq 2305 384 w ws46_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps46 score46 (total ps46) score46_eq 2689 384 w ws46_7 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 3073 384 w ws46_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps46 score46 (total ps46) score46_eq 3457 384 w ws46_9 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 3841 384 w ws46_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps46 score46 (total ps46) score46_eq 4225 384 w ws46_11 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 4609 384 w ws46_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps46 score46 (total ps46) score46_eq 4993 384 w ws46_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps46 score46 (total ps46) score46_eq 5377 384 w ws46_14 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 5761 384 w ws46_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps46 score46 (total ps46) score46_eq 6145 384 w ws46_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps46 score46 (total ps46) score46_eq 6529 384 w ws46_17 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 6913 384 w ws46_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps46 score46 (total ps46) score46_eq 7297 384 w ws46_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps46 score46 (total ps46) score46_eq 7681 384 w ws46_20 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 8065 384 w ws46_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps46 score46 (total ps46) score46_eq 8449 384 w ws46_22 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 8833 384 w ws46_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps46 score46 (total ps46) score46_eq 9217 384 w ws46_24 (by omega) (by omega)
          · exact windowFn ps46 score46 (total ps46) score46_eq 9601 247 w ws46_25 (by omega) (by omega)

private theorem group46 {M : Nat} (hlo : 979 ≤ M) (hhi : M ≤ 981) : Target M := by
  have hpieces : checkPieces 973 15 ps46 = true := by decide +kernel
  refine assemble (W := 9847) (by decide) (by decide +kernel) hpieces ?_ ?_ weights46 ?_
  · omega
  · omega
  · decide +kernel

private def ps47 : Pieces :=
  [(1208509, 1208881, 38389),
  (625773, 626129, 45942),
  (497106, 497314, 27649),
  (1204770, 1205085, 42899),
  (416379, 416532, 51487),
  (491024, 491165, 106555),
  (810739, 811021, 61846),
  (66734, 67911, 8911),
  (133332, 133435, 115616),
  (633434, 633705, 52893),
  (1004736, 1004917, 74416),
  (490032, 490161, 77103),
  (996089, 996279, 45192),
  (1214851, 1215320, 45210),
  (821706, 822098, 23794),
  (1218599, 1219127, 37282),
  (634082, 634346, 61110),
  (110279, 110754, 28897),
  (87225, 88073, 20380),
  (998617, 998840, 57434),
  (851362, 851681, 49963),
  (828416, 828933, 43206),
  (1211031, 1211443, 37250),
  (819186, 819537, 53635),
  (999628, 999865, 77912),
  (1207290, 1207644, 45114),
  (636638, 636874, 59811),
  (71857, 72952, 20151),
  (79541, 80512, 37527),
  (631526, 631818, 66360),
  (494583, 494763, 88610),
  (820012, 820417, 39829)]

private def score47 (w : Nat) : Nat :=
  Nat.add (share w 1208509 1208881 38389) (Nat.add (share w 625773 626129 45942) (Nat.add (share w 497106 497314 27649) (Nat.add (share w 1204770 1205085 42899) (Nat.add (share w 416379 416532 51487) (Nat.add (share w 491024 491165 106555) (Nat.add (share w 810739 811021 61846) (Nat.add (share w 66734 67911 8911) (Nat.add (share w 133332 133435 115616) (Nat.add (share w 633434 633705 52893) (Nat.add (share w 1004736 1004917 74416) (Nat.add (share w 490032 490161 77103) (Nat.add (share w 996089 996279 45192) (Nat.add (share w 1214851 1215320 45210) (Nat.add (share w 821706 822098 23794) (Nat.add (share w 1218599 1219127 37282) (Nat.add (share w 634082 634346 61110) (Nat.add (share w 110279 110754 28897) (Nat.add (share w 87225 88073 20380) (Nat.add (share w 998617 998840 57434) (Nat.add (share w 851362 851681 49963) (Nat.add (share w 828416 828933 43206) (Nat.add (share w 1211031 1211443 37250) (Nat.add (share w 819186 819537 53635) (Nat.add (share w 999628 999865 77912) (Nat.add (share w 1207290 1207644 45114) (Nat.add (share w 636638 636874 59811) (Nat.add (share w 71857 72952 20151) (Nat.add (share w 79541 80512 37527) (Nat.add (share w 631526 631818 66360) (Nat.add (share w 494583 494763 88610) (Nat.add (share w 820012 820417 39829) (0))))))))))))))))))))))))))))))))
private theorem score47_eq (w : Nat) : score47 w = partialSum w ps47 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_0 : testFn score47 (19999 * 19 * total ps47) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_1 : testFn score47 (19999 * 19 * total ps47) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_2 : testFn score47 (19999 * 19 * total ps47) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_3 : testFn score47 (19999 * 19 * total ps47) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_4 : testFn score47 (19999 * 19 * total ps47) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_5 : testFn score47 (19999 * 19 * total ps47) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_6 : testFn score47 (19999 * 19 * total ps47) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_7 : testFn score47 (19999 * 19 * total ps47) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_8 : testFn score47 (19999 * 19 * total ps47) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_9 : testFn score47 (19999 * 19 * total ps47) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_10 : testFn score47 (19999 * 19 * total ps47) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_11 : testFn score47 (19999 * 19 * total ps47) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_12 : testFn score47 (19999 * 19 * total ps47) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_13 : testFn score47 (19999 * 19 * total ps47) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_14 : testFn score47 (19999 * 19 * total ps47) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_15 : testFn score47 (19999 * 19 * total ps47) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_16 : testFn score47 (19999 * 19 * total ps47) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_17 : testFn score47 (19999 * 19 * total ps47) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_18 : testFn score47 (19999 * 19 * total ps47) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_19 : testFn score47 (19999 * 19 * total ps47) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_20 : testFn score47 (19999 * 19 * total ps47) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_21 : testFn score47 (19999 * 19 * total ps47) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_22 : testFn score47 (19999 * 19 * total ps47) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_23 : testFn score47 (19999 * 19 * total ps47) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_24 : testFn score47 (19999 * 19 * total ps47) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_25 : testFn score47 (19999 * 19 * total ps47) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws47_26 : testFn score47 (19999 * 19 * total ps47) 9985 99 = true := by
  decide +kernel

private theorem weights47 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10083) :
    100000 * partialSum w ps47 ≤ 19999 * (19 * w * total ps47) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps47 score47 (total ps47) score47_eq 1 384 w ws47_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps47 score47 (total ps47) score47_eq 385 384 w ws47_1 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 769 384 w ws47_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps47 score47 (total ps47) score47_eq 1153 384 w ws47_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps47 score47 (total ps47) score47_eq 1537 384 w ws47_4 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 1921 384 w ws47_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps47 score47 (total ps47) score47_eq 2305 384 w ws47_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps47 score47 (total ps47) score47_eq 2689 384 w ws47_7 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 3073 384 w ws47_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps47 score47 (total ps47) score47_eq 3457 384 w ws47_9 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 3841 384 w ws47_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps47 score47 (total ps47) score47_eq 4225 384 w ws47_11 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 4609 384 w ws47_12 (by omega) (by omega)
  · by_cases hsplit : w < 7681
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps47 score47 (total ps47) score47_eq 4993 384 w ws47_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps47 score47 (total ps47) score47_eq 5377 384 w ws47_14 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 5761 384 w ws47_15 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps47 score47 (total ps47) score47_eq 6145 384 w ws47_16 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 6529 384 w ws47_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps47 score47 (total ps47) score47_eq 6913 384 w ws47_18 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 7297 384 w ws47_19 (by omega) (by omega)
    · by_cases hsplit : w < 8833
      · by_cases hsplit : w < 8065
        · exact windowFn ps47 score47 (total ps47) score47_eq 7681 384 w ws47_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps47 score47 (total ps47) score47_eq 8065 384 w ws47_21 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 8449 384 w ws47_22 (by omega) (by omega)
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps47 score47 (total ps47) score47_eq 8833 384 w ws47_23 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 9217 384 w ws47_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps47 score47 (total ps47) score47_eq 9601 384 w ws47_25 (by omega) (by omega)
          · exact windowFn ps47 score47 (total ps47) score47_eq 9985 99 w ws47_26 (by omega) (by omega)

private theorem group47 {M : Nat} (hlo : 982 ≤ M) (hhi : M ≤ 986) : Target M := by
  have hpieces : checkPieces 976 17 ps47 = true := by decide +kernel
  refine assemble (W := 10083) (by decide) (by decide +kernel) hpieces ?_ ?_ weights47 ?_
  · omega
  · omega
  · decide +kernel

private def ps48 : Pieces :=
  [(76587, 77601, 14534),
  (818406, 818787, 17096),
  (1003691, 1003883, 36185),
  (1003189, 1003388, 67562),
  (1207462, 1207816, 59632),
  (628313, 628640, 21329),
  (841945, 842395, 43850),
  (635943, 636185, 82752),
  (1216281, 1216770, 41414),
  (1211266, 1211678, 29483),
  (114814, 115214, 32625),
  (1002169, 1002380, 54992),
  (491070, 491210, 95104),
  (618845, 619131, 75107),
  (1005735, 1005903, 75563),
  (809178, 809438, 53713),
  (625134, 625495, 27515),
  (71490, 72586, 18503),
  (79136, 80108, 25922),
  (1221296, 1221861, 24510),
  (510286, 510431, 70766),
  (1209972, 1210365, 32683),
  (637837, 638058, 62945),
  (846210, 846601, 40762),
  (633400, 633670, 51209),
  (820916, 821331, 38409),
  (836016, 836551, 17940),
  (94426, 95153, 19917),
  (992077, 992252, 87715),
  (817585, 817908, 54913),
  (495606, 495796, 86232),
  (415960, 416110, 39187),
  (416381, 416532, 57373),
  (1214992, 1215462, 42126),
  (66394, 67571, 10414)]

private def score48 (w : Nat) : Nat :=
  Nat.add (share w 76587 77601 14534) (Nat.add (share w 818406 818787 17096) (Nat.add (share w 1003691 1003883 36185) (Nat.add (share w 1003189 1003388 67562) (Nat.add (share w 1207462 1207816 59632) (Nat.add (share w 628313 628640 21329) (Nat.add (share w 841945 842395 43850) (Nat.add (share w 635943 636185 82752) (Nat.add (share w 1216281 1216770 41414) (Nat.add (share w 1211266 1211678 29483) (Nat.add (share w 114814 115214 32625) (Nat.add (share w 1002169 1002380 54992) (Nat.add (share w 491070 491210 95104) (Nat.add (share w 618845 619131 75107) (Nat.add (share w 1005735 1005903 75563) (Nat.add (share w 809178 809438 53713) (Nat.add (share w 625134 625495 27515) (Nat.add (share w 71490 72586 18503) (Nat.add (share w 79136 80108 25922) (Nat.add (share w 1221296 1221861 24510) (Nat.add (share w 510286 510431 70766) (Nat.add (share w 1209972 1210365 32683) (Nat.add (share w 637837 638058 62945) (Nat.add (share w 846210 846601 40762) (Nat.add (share w 633400 633670 51209) (Nat.add (share w 820916 821331 38409) (Nat.add (share w 836016 836551 17940) (Nat.add (share w 94426 95153 19917) (Nat.add (share w 992077 992252 87715) (Nat.add (share w 817585 817908 54913) (Nat.add (share w 495606 495796 86232) (Nat.add (share w 415960 416110 39187) (Nat.add (share w 416381 416532 57373) (Nat.add (share w 1214992 1215462 42126) (Nat.add (share w 66394 67571 10414) (0)))))))))))))))))))))))))))))))))))
private theorem score48_eq (w : Nat) : score48 w = partialSum w ps48 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_0 : testFn score48 (19999 * 19 * total ps48) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_1 : testFn score48 (19999 * 19 * total ps48) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_2 : testFn score48 (19999 * 19 * total ps48) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_3 : testFn score48 (19999 * 19 * total ps48) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_4 : testFn score48 (19999 * 19 * total ps48) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_5 : testFn score48 (19999 * 19 * total ps48) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_6 : testFn score48 (19999 * 19 * total ps48) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_7 : testFn score48 (19999 * 19 * total ps48) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_8 : testFn score48 (19999 * 19 * total ps48) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_9 : testFn score48 (19999 * 19 * total ps48) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_10 : testFn score48 (19999 * 19 * total ps48) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_11 : testFn score48 (19999 * 19 * total ps48) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_12 : testFn score48 (19999 * 19 * total ps48) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_13 : testFn score48 (19999 * 19 * total ps48) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_14 : testFn score48 (19999 * 19 * total ps48) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_15 : testFn score48 (19999 * 19 * total ps48) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_16 : testFn score48 (19999 * 19 * total ps48) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_17 : testFn score48 (19999 * 19 * total ps48) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_18 : testFn score48 (19999 * 19 * total ps48) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_19 : testFn score48 (19999 * 19 * total ps48) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_20 : testFn score48 (19999 * 19 * total ps48) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_21 : testFn score48 (19999 * 19 * total ps48) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_22 : testFn score48 (19999 * 19 * total ps48) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_23 : testFn score48 (19999 * 19 * total ps48) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_24 : testFn score48 (19999 * 19 * total ps48) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws48_25 : testFn score48 (19999 * 19 * total ps48) 9601 284 = true := by
  decide +kernel

private theorem weights48 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 9884) :
    100000 * partialSum w ps48 ≤ 19999 * (19 * w * total ps48) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps48 score48 (total ps48) score48_eq 1 384 w ws48_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps48 score48 (total ps48) score48_eq 385 384 w ws48_1 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 769 384 w ws48_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps48 score48 (total ps48) score48_eq 1153 384 w ws48_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps48 score48 (total ps48) score48_eq 1537 384 w ws48_4 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 1921 384 w ws48_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps48 score48 (total ps48) score48_eq 2305 384 w ws48_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps48 score48 (total ps48) score48_eq 2689 384 w ws48_7 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 3073 384 w ws48_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps48 score48 (total ps48) score48_eq 3457 384 w ws48_9 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 3841 384 w ws48_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps48 score48 (total ps48) score48_eq 4225 384 w ws48_11 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 4609 384 w ws48_12 (by omega) (by omega)
  · by_cases hsplit : w < 7297
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps48 score48 (total ps48) score48_eq 4993 384 w ws48_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps48 score48 (total ps48) score48_eq 5377 384 w ws48_14 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 5761 384 w ws48_15 (by omega) (by omega)
      · by_cases hsplit : w < 6529
        · exact windowFn ps48 score48 (total ps48) score48_eq 6145 384 w ws48_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps48 score48 (total ps48) score48_eq 6529 384 w ws48_17 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 6913 384 w ws48_18 (by omega) (by omega)
    · by_cases hsplit : w < 8449
      · by_cases hsplit : w < 7681
        · exact windowFn ps48 score48 (total ps48) score48_eq 7297 384 w ws48_19 (by omega) (by omega)
        · by_cases hsplit : w < 8065
          · exact windowFn ps48 score48 (total ps48) score48_eq 7681 384 w ws48_20 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 8065 384 w ws48_21 (by omega) (by omega)
      · by_cases hsplit : w < 9217
        · by_cases hsplit : w < 8833
          · exact windowFn ps48 score48 (total ps48) score48_eq 8449 384 w ws48_22 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 8833 384 w ws48_23 (by omega) (by omega)
        · by_cases hsplit : w < 9601
          · exact windowFn ps48 score48 (total ps48) score48_eq 9217 384 w ws48_24 (by omega) (by omega)
          · exact windowFn ps48 score48 (total ps48) score48_eq 9601 284 w ws48_25 (by omega) (by omega)

private theorem group48 {M : Nat} (hlo : 987 ≤ M) (hhi : M ≤ 991) : Target M := by
  have hpieces : checkPieces 981 17 ps48 = true := by decide +kernel
  refine assemble (W := 9884) (by decide) (by decide +kernel) hpieces ?_ ?_ weights48 ?_
  · omega
  · omega
  · decide +kernel

private def ps49 : Pieces :=
  [(493125, 493287, 31275),
  (627664, 627996, 45421),
  (491114, 491254, 101407),
  (131980, 132104, 150015),
  (621389, 621707, 52464),
  (1003173, 1003371, 63734),
  (614518, 614745, 74205),
  (816815, 817174, 16069),
  (1200232, 1200474, 20722),
  (810132, 810403, 39743),
  (492140, 492291, 72915),
  (852866, 853162, 54237),
  (987106, 987240, 58700),
  (847806, 848172, 27821),
  (994621, 994816, 29970),
  (1213918, 1214369, 47347),
  (1216416, 1216905, 28617),
  (825980, 826438, 35116),
  (617632, 617901, 17174),
  (998631, 998852, 61314),
  (1207717, 1208073, 85301),
  (622632, 622966, 38375),
  (81270, 82204, 27975),
  (811820, 812113, 57169),
  (1215202, 1215672, 29604),
  (1226406, 1227047, 23957),
  (96483, 97174, 27377),
  (88876, 89689, 28604),
  (78734, 79709, 30042),
  (507709, 507876, 79503),
  (499632, 499867, 70509),
  (821810, 822235, 31859),
  (618250, 618527, 64519),
  (817632, 818002, 29325)]

private def score49 (w : Nat) : Nat :=
  Nat.add (share w 493125 493287 31275) (Nat.add (share w 627664 627996 45421) (Nat.add (share w 491114 491254 101407) (Nat.add (share w 131980 132104 150015) (Nat.add (share w 621389 621707 52464) (Nat.add (share w 1003173 1003371 63734) (Nat.add (share w 614518 614745 74205) (Nat.add (share w 816815 817174 16069) (Nat.add (share w 1200232 1200474 20722) (Nat.add (share w 810132 810403 39743) (Nat.add (share w 492140 492291 72915) (Nat.add (share w 852866 853162 54237) (Nat.add (share w 987106 987240 58700) (Nat.add (share w 847806 848172 27821) (Nat.add (share w 994621 994816 29970) (Nat.add (share w 1213918 1214369 47347) (Nat.add (share w 1216416 1216905 28617) (Nat.add (share w 825980 826438 35116) (Nat.add (share w 617632 617901 17174) (Nat.add (share w 998631 998852 61314) (Nat.add (share w 1207717 1208073 85301) (Nat.add (share w 622632 622966 38375) (Nat.add (share w 81270 82204 27975) (Nat.add (share w 811820 812113 57169) (Nat.add (share w 1215202 1215672 29604) (Nat.add (share w 1226406 1227047 23957) (Nat.add (share w 96483 97174 27377) (Nat.add (share w 88876 89689 28604) (Nat.add (share w 78734 79709 30042) (Nat.add (share w 507709 507876 79503) (Nat.add (share w 499632 499867 70509) (Nat.add (share w 821810 822235 31859) (Nat.add (share w 618250 618527 64519) (Nat.add (share w 817632 818002 29325) (0))))))))))))))))))))))))))))))))))
private theorem score49_eq (w : Nat) : score49 w = partialSum w ps49 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_0 : testFn score49 (19999 * 19 * total ps49) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_1 : testFn score49 (19999 * 19 * total ps49) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_2 : testFn score49 (19999 * 19 * total ps49) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_3 : testFn score49 (19999 * 19 * total ps49) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_4 : testFn score49 (19999 * 19 * total ps49) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_5 : testFn score49 (19999 * 19 * total ps49) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_6 : testFn score49 (19999 * 19 * total ps49) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_7 : testFn score49 (19999 * 19 * total ps49) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_8 : testFn score49 (19999 * 19 * total ps49) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_9 : testFn score49 (19999 * 19 * total ps49) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_10 : testFn score49 (19999 * 19 * total ps49) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_11 : testFn score49 (19999 * 19 * total ps49) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_12 : testFn score49 (19999 * 19 * total ps49) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_13 : testFn score49 (19999 * 19 * total ps49) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_14 : testFn score49 (19999 * 19 * total ps49) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_15 : testFn score49 (19999 * 19 * total ps49) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_16 : testFn score49 (19999 * 19 * total ps49) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_17 : testFn score49 (19999 * 19 * total ps49) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_18 : testFn score49 (19999 * 19 * total ps49) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_19 : testFn score49 (19999 * 19 * total ps49) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_20 : testFn score49 (19999 * 19 * total ps49) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_21 : testFn score49 (19999 * 19 * total ps49) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_22 : testFn score49 (19999 * 19 * total ps49) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_23 : testFn score49 (19999 * 19 * total ps49) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_24 : testFn score49 (19999 * 19 * total ps49) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_25 : testFn score49 (19999 * 19 * total ps49) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws49_26 : testFn score49 (19999 * 19 * total ps49) 9985 161 = true := by
  decide +kernel

private theorem weights49 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10145) :
    100000 * partialSum w ps49 ≤ 19999 * (19 * w * total ps49) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps49 score49 (total ps49) score49_eq 1 384 w ws49_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps49 score49 (total ps49) score49_eq 385 384 w ws49_1 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 769 384 w ws49_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps49 score49 (total ps49) score49_eq 1153 384 w ws49_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps49 score49 (total ps49) score49_eq 1537 384 w ws49_4 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 1921 384 w ws49_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps49 score49 (total ps49) score49_eq 2305 384 w ws49_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps49 score49 (total ps49) score49_eq 2689 384 w ws49_7 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 3073 384 w ws49_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps49 score49 (total ps49) score49_eq 3457 384 w ws49_9 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 3841 384 w ws49_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps49 score49 (total ps49) score49_eq 4225 384 w ws49_11 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 4609 384 w ws49_12 (by omega) (by omega)
  · by_cases hsplit : w < 7681
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps49 score49 (total ps49) score49_eq 4993 384 w ws49_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps49 score49 (total ps49) score49_eq 5377 384 w ws49_14 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 5761 384 w ws49_15 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps49 score49 (total ps49) score49_eq 6145 384 w ws49_16 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 6529 384 w ws49_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps49 score49 (total ps49) score49_eq 6913 384 w ws49_18 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 7297 384 w ws49_19 (by omega) (by omega)
    · by_cases hsplit : w < 8833
      · by_cases hsplit : w < 8065
        · exact windowFn ps49 score49 (total ps49) score49_eq 7681 384 w ws49_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps49 score49 (total ps49) score49_eq 8065 384 w ws49_21 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 8449 384 w ws49_22 (by omega) (by omega)
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps49 score49 (total ps49) score49_eq 8833 384 w ws49_23 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 9217 384 w ws49_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps49 score49 (total ps49) score49_eq 9601 384 w ws49_25 (by omega) (by omega)
          · exact windowFn ps49 score49 (total ps49) score49_eq 9985 161 w ws49_26 (by omega) (by omega)

private theorem group49 {M : Nat} (hlo : 992 ≤ M) (hhi : M ≤ 996) : Target M := by
  have hpieces : checkPieces 986 17 ps49 = true := by decide +kernel
  refine assemble (W := 10145) (by decide) (by decide +kernel) hpieces ?_ ?_ weights49 ?_
  · omega
  · omega
  · decide +kernel

private def ps50 : Pieces :=
  [(836827, 837344, 25299),
  (1000133, 1000365, 11725),
  (95996, 96691, 23949),
  (819396, 819746, 59845),
  (622022, 622347, 12895),
  (995662, 995843, 71337),
  (612072, 612266, 79941),
  (1212855, 1213288, 49914),
  (845239, 845640, 18166),
  (1205400, 1205719, 27597),
  (133837, 133930, 127844),
  (487209, 487304, 81410),
  (1204203, 1204504, 42776),
  (75814, 76830, 37118),
  (65724, 66900, 22769),
  (1070849, 1070935, 117381),
  (1010183, 1010296, 122814),
  (493159, 493321, 86792),
  (83383, 84278, 21080),
  (859508, 859710, 90561),
  (805300, 805506, 80915),
  (627653, 627972, 33118),
  (989663, 989817, 63043),
  (626390, 626734, 29091),
  (1002147, 1002356, 62690),
  (1216616, 1217105, 27814),
  (625764, 626111, 44959),
  (1001139, 1001360, 92296),
  (611463, 611649, 65816),
  (613948, 614167, 56290),
  (1231512, 1232226, 27393),
  (415141, 415275, 114949),
  (828490, 829000, 46526),
  (1207885, 1208242, 31618)]

private def score50 (w : Nat) : Nat :=
  Nat.add (share w 836827 837344 25299) (Nat.add (share w 1000133 1000365 11725) (Nat.add (share w 95996 96691 23949) (Nat.add (share w 819396 819746 59845) (Nat.add (share w 622022 622347 12895) (Nat.add (share w 995662 995843 71337) (Nat.add (share w 612072 612266 79941) (Nat.add (share w 1212855 1213288 49914) (Nat.add (share w 845239 845640 18166) (Nat.add (share w 1205400 1205719 27597) (Nat.add (share w 133837 133930 127844) (Nat.add (share w 487209 487304 81410) (Nat.add (share w 1204203 1204504 42776) (Nat.add (share w 75814 76830 37118) (Nat.add (share w 65724 66900 22769) (Nat.add (share w 1070849 1070935 117381) (Nat.add (share w 1010183 1010296 122814) (Nat.add (share w 493159 493321 86792) (Nat.add (share w 83383 84278 21080) (Nat.add (share w 859508 859710 90561) (Nat.add (share w 805300 805506 80915) (Nat.add (share w 627653 627972 33118) (Nat.add (share w 989663 989817 63043) (Nat.add (share w 626390 626734 29091) (Nat.add (share w 1002147 1002356 62690) (Nat.add (share w 1216616 1217105 27814) (Nat.add (share w 625764 626111 44959) (Nat.add (share w 1001139 1001360 92296) (Nat.add (share w 611463 611649 65816) (Nat.add (share w 613948 614167 56290) (Nat.add (share w 1231512 1232226 27393) (Nat.add (share w 415141 415275 114949) (Nat.add (share w 828490 829000 46526) (Nat.add (share w 1207885 1208242 31618) (0))))))))))))))))))))))))))))))))))
private theorem score50_eq (w : Nat) : score50 w = partialSum w ps50 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_0 : testFn score50 (19999 * 19 * total ps50) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_1 : testFn score50 (19999 * 19 * total ps50) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_2 : testFn score50 (19999 * 19 * total ps50) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_3 : testFn score50 (19999 * 19 * total ps50) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_4 : testFn score50 (19999 * 19 * total ps50) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_5 : testFn score50 (19999 * 19 * total ps50) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_6 : testFn score50 (19999 * 19 * total ps50) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_7 : testFn score50 (19999 * 19 * total ps50) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_8 : testFn score50 (19999 * 19 * total ps50) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_9 : testFn score50 (19999 * 19 * total ps50) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_10 : testFn score50 (19999 * 19 * total ps50) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_11 : testFn score50 (19999 * 19 * total ps50) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_12 : testFn score50 (19999 * 19 * total ps50) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_13 : testFn score50 (19999 * 19 * total ps50) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_14 : testFn score50 (19999 * 19 * total ps50) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_15 : testFn score50 (19999 * 19 * total ps50) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_16 : testFn score50 (19999 * 19 * total ps50) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_17 : testFn score50 (19999 * 19 * total ps50) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_18 : testFn score50 (19999 * 19 * total ps50) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_19 : testFn score50 (19999 * 19 * total ps50) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_20 : testFn score50 (19999 * 19 * total ps50) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_21 : testFn score50 (19999 * 19 * total ps50) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_22 : testFn score50 (19999 * 19 * total ps50) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_23 : testFn score50 (19999 * 19 * total ps50) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_24 : testFn score50 (19999 * 19 * total ps50) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_25 : testFn score50 (19999 * 19 * total ps50) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_26 : testFn score50 (19999 * 19 * total ps50) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_27 : testFn score50 (19999 * 19 * total ps50) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_28 : testFn score50 (19999 * 19 * total ps50) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_29 : testFn score50 (19999 * 19 * total ps50) 11137 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws50_30 : testFn score50 (19999 * 19 * total ps50) 11521 193 = true := by
  decide +kernel

private theorem weights50 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 11713) :
    100000 * partialSum w ps50 ≤ 19999 * (19 * w * total ps50) := by
  by_cases hsplit : w < 5761
  · by_cases hsplit : w < 2689
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps50 score50 (total ps50) score50_eq 1 384 w ws50_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps50 score50 (total ps50) score50_eq 385 384 w ws50_1 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 769 384 w ws50_2 (by omega) (by omega)
      · by_cases hsplit : w < 1921
        · by_cases hsplit : w < 1537
          · exact windowFn ps50 score50 (total ps50) score50_eq 1153 384 w ws50_3 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 1537 384 w ws50_4 (by omega) (by omega)
        · by_cases hsplit : w < 2305
          · exact windowFn ps50 score50 (total ps50) score50_eq 1921 384 w ws50_5 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 2305 384 w ws50_6 (by omega) (by omega)
    · by_cases hsplit : w < 4225
      · by_cases hsplit : w < 3457
        · by_cases hsplit : w < 3073
          · exact windowFn ps50 score50 (total ps50) score50_eq 2689 384 w ws50_7 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 3073 384 w ws50_8 (by omega) (by omega)
        · by_cases hsplit : w < 3841
          · exact windowFn ps50 score50 (total ps50) score50_eq 3457 384 w ws50_9 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 3841 384 w ws50_10 (by omega) (by omega)
      · by_cases hsplit : w < 4993
        · by_cases hsplit : w < 4609
          · exact windowFn ps50 score50 (total ps50) score50_eq 4225 384 w ws50_11 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 4609 384 w ws50_12 (by omega) (by omega)
        · by_cases hsplit : w < 5377
          · exact windowFn ps50 score50 (total ps50) score50_eq 4993 384 w ws50_13 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 5377 384 w ws50_14 (by omega) (by omega)
  · by_cases hsplit : w < 8833
    · by_cases hsplit : w < 7297
      · by_cases hsplit : w < 6529
        · by_cases hsplit : w < 6145
          · exact windowFn ps50 score50 (total ps50) score50_eq 5761 384 w ws50_15 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 6145 384 w ws50_16 (by omega) (by omega)
        · by_cases hsplit : w < 6913
          · exact windowFn ps50 score50 (total ps50) score50_eq 6529 384 w ws50_17 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 6913 384 w ws50_18 (by omega) (by omega)
      · by_cases hsplit : w < 8065
        · by_cases hsplit : w < 7681
          · exact windowFn ps50 score50 (total ps50) score50_eq 7297 384 w ws50_19 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 7681 384 w ws50_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps50 score50 (total ps50) score50_eq 8065 384 w ws50_21 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 8449 384 w ws50_22 (by omega) (by omega)
    · by_cases hsplit : w < 10369
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps50 score50 (total ps50) score50_eq 8833 384 w ws50_23 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 9217 384 w ws50_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps50 score50 (total ps50) score50_eq 9601 384 w ws50_25 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 9985 384 w ws50_26 (by omega) (by omega)
      · by_cases hsplit : w < 11137
        · by_cases hsplit : w < 10753
          · exact windowFn ps50 score50 (total ps50) score50_eq 10369 384 w ws50_27 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 10753 384 w ws50_28 (by omega) (by omega)
        · by_cases hsplit : w < 11521
          · exact windowFn ps50 score50 (total ps50) score50_eq 11137 384 w ws50_29 (by omega) (by omega)
          · exact windowFn ps50 score50 (total ps50) score50_eq 11521 193 w ws50_30 (by omega) (by omega)

private theorem group50 {M : Nat} (hlo : 997 ≤ M) (hhi : M ≤ 1001) : Target M := by
  have hpieces : checkPieces 991 17 ps50 = true := by decide +kernel
  refine assemble (W := 11713) (by decide) (by decide +kernel) hpieces ?_ ?_ weights50 ?_
  · omega
  · omega
  · decide +kernel

private def ps51 : Pieces :=
  [(82964, 83862, 33406),
  (814487, 814812, 63946),
  (488722, 488834, 48165),
  (815348, 815630, 28655),
  (818627, 819006, 20758),
  (1209329, 1209707, 58296),
  (492705, 492861, 78240),
  (87984, 88802, 13641),
  (844321, 844731, 31730),
  (823573, 824016, 36891),
  (996167, 996353, 53184),
  (75434, 76451, 25412),
  (1215546, 1216016, 13873),
  (1009651, 1009770, 54027),
  (1205664, 1205986, 27895),
  (847675, 848039, 36484),
  (617078, 617337, 60392),
  (100534, 101154, 12538),
  (628890, 629205, 65687),
  (624511, 624867, 42276),
  (497656, 497866, 24874),
  (995684, 995864, 64127),
  (625758, 626107, 32810),
  (498149, 498365, 64515),
  (1210605, 1211001, 47584),
  (633900, 634160, 57789),
  (992195, 992368, 66185),
  (993214, 993361, 111163),
  (820289, 820651, 40992),
  (1216748, 1217237, 48834),
  (835976, 836503, 11002),
  (1214275, 1214727, 43669),
  (510643, 510782, 54577),
  (133165, 133269, 77012),
  (638270, 638483, 66724),
  (93004, 93743, 34136)]

private def score51 (w : Nat) : Nat :=
  Nat.add (share w 82964 83862 33406) (Nat.add (share w 814487 814812 63946) (Nat.add (share w 488722 488834 48165) (Nat.add (share w 815348 815630 28655) (Nat.add (share w 818627 819006 20758) (Nat.add (share w 1209329 1209707 58296) (Nat.add (share w 492705 492861 78240) (Nat.add (share w 87984 88802 13641) (Nat.add (share w 844321 844731 31730) (Nat.add (share w 823573 824016 36891) (Nat.add (share w 996167 996353 53184) (Nat.add (share w 75434 76451 25412) (Nat.add (share w 1215546 1216016 13873) (Nat.add (share w 1009651 1009770 54027) (Nat.add (share w 1205664 1205986 27895) (Nat.add (share w 847675 848039 36484) (Nat.add (share w 617078 617337 60392) (Nat.add (share w 100534 101154 12538) (Nat.add (share w 628890 629205 65687) (Nat.add (share w 624511 624867 42276) (Nat.add (share w 497656 497866 24874) (Nat.add (share w 995684 995864 64127) (Nat.add (share w 625758 626107 32810) (Nat.add (share w 498149 498365 64515) (Nat.add (share w 1210605 1211001 47584) (Nat.add (share w 633900 634160 57789) (Nat.add (share w 992195 992368 66185) (Nat.add (share w 993214 993361 111163) (Nat.add (share w 820289 820651 40992) (Nat.add (share w 1216748 1217237 48834) (Nat.add (share w 835976 836503 11002) (Nat.add (share w 1214275 1214727 43669) (Nat.add (share w 510643 510782 54577) (Nat.add (share w 133165 133269 77012) (Nat.add (share w 638270 638483 66724) (Nat.add (share w 93004 93743 34136) (0))))))))))))))))))))))))))))))))))))
private theorem score51_eq (w : Nat) : score51 w = partialSum w ps51 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_0 : testFn score51 (19999 * 19 * total ps51) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_1 : testFn score51 (19999 * 19 * total ps51) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_2 : testFn score51 (19999 * 19 * total ps51) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_3 : testFn score51 (19999 * 19 * total ps51) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_4 : testFn score51 (19999 * 19 * total ps51) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_5 : testFn score51 (19999 * 19 * total ps51) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_6 : testFn score51 (19999 * 19 * total ps51) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_7 : testFn score51 (19999 * 19 * total ps51) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_8 : testFn score51 (19999 * 19 * total ps51) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_9 : testFn score51 (19999 * 19 * total ps51) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_10 : testFn score51 (19999 * 19 * total ps51) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_11 : testFn score51 (19999 * 19 * total ps51) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_12 : testFn score51 (19999 * 19 * total ps51) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_13 : testFn score51 (19999 * 19 * total ps51) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_14 : testFn score51 (19999 * 19 * total ps51) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_15 : testFn score51 (19999 * 19 * total ps51) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_16 : testFn score51 (19999 * 19 * total ps51) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_17 : testFn score51 (19999 * 19 * total ps51) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_18 : testFn score51 (19999 * 19 * total ps51) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_19 : testFn score51 (19999 * 19 * total ps51) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_20 : testFn score51 (19999 * 19 * total ps51) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_21 : testFn score51 (19999 * 19 * total ps51) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_22 : testFn score51 (19999 * 19 * total ps51) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_23 : testFn score51 (19999 * 19 * total ps51) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_24 : testFn score51 (19999 * 19 * total ps51) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_25 : testFn score51 (19999 * 19 * total ps51) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws51_26 : testFn score51 (19999 * 19 * total ps51) 9985 156 = true := by
  decide +kernel

private theorem weights51 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10140) :
    100000 * partialSum w ps51 ≤ 19999 * (19 * w * total ps51) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps51 score51 (total ps51) score51_eq 1 384 w ws51_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps51 score51 (total ps51) score51_eq 385 384 w ws51_1 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 769 384 w ws51_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps51 score51 (total ps51) score51_eq 1153 384 w ws51_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps51 score51 (total ps51) score51_eq 1537 384 w ws51_4 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 1921 384 w ws51_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps51 score51 (total ps51) score51_eq 2305 384 w ws51_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps51 score51 (total ps51) score51_eq 2689 384 w ws51_7 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 3073 384 w ws51_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps51 score51 (total ps51) score51_eq 3457 384 w ws51_9 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 3841 384 w ws51_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps51 score51 (total ps51) score51_eq 4225 384 w ws51_11 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 4609 384 w ws51_12 (by omega) (by omega)
  · by_cases hsplit : w < 7681
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps51 score51 (total ps51) score51_eq 4993 384 w ws51_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps51 score51 (total ps51) score51_eq 5377 384 w ws51_14 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 5761 384 w ws51_15 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps51 score51 (total ps51) score51_eq 6145 384 w ws51_16 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 6529 384 w ws51_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps51 score51 (total ps51) score51_eq 6913 384 w ws51_18 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 7297 384 w ws51_19 (by omega) (by omega)
    · by_cases hsplit : w < 8833
      · by_cases hsplit : w < 8065
        · exact windowFn ps51 score51 (total ps51) score51_eq 7681 384 w ws51_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps51 score51 (total ps51) score51_eq 8065 384 w ws51_21 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 8449 384 w ws51_22 (by omega) (by omega)
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps51 score51 (total ps51) score51_eq 8833 384 w ws51_23 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 9217 384 w ws51_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps51 score51 (total ps51) score51_eq 9601 384 w ws51_25 (by omega) (by omega)
          · exact windowFn ps51 score51 (total ps51) score51_eq 9985 156 w ws51_26 (by omega) (by omega)

private theorem group51 {M : Nat} (hlo : 1002 ≤ M) (hhi : M ≤ 1006) : Target M := by
  have hpieces : checkPieces 996 17 ps51 = true := by decide +kernel
  refine assemble (W := 10140) (by decide) (by decide +kernel) hpieces ?_ ?_ weights51 ?_
  · omega
  · omega
  · decide +kernel

private def ps52 : Pieces :=
  [(713713, 713799, 84099),
  (100032, 100657, 32124),
  (836795, 837308, 31012),
  (87545, 88366, 28022),
  (360828, 360898, 155951),
  (635092, 635338, 74105),
  (625755, 626102, 29247),
  (845940, 846327, 47849),
  (504124, 504299, 91426),
  (996685, 996877, 60390),
  (994701, 994893, 37189),
  (1234152, 1234898, 15957),
  (132500, 132613, 110307),
  (1214486, 1214938, 44645),
  (115017, 115406, 62126),
  (856775, 857013, 57296),
  (1226777, 1227413, 12688),
  (625132, 625486, 32218),
  (848435, 848787, 37254),
  (1215681, 1216152, 35310),
  (618357, 618631, 34940),
  (1195996, 1196172, 84863),
  (993247, 993394, 105914),
  (1223063, 1223644, 15109),
  (102530, 103115, 27157),
  (823630, 824044, 32703),
  (1208299, 1208659, 54170),
  (632000, 632252, 84104),
  (817864, 818231, 38983),
  (508606, 508720, 119104),
  (715486, 715566, 51392),
  (125007, 125239, 72680),
  (1001128, 1001346, 72007),
  (989765, 989918, 99869),
  (815401, 815736, 32769)]

private def score52 (w : Nat) : Nat :=
  Nat.add (share w 713713 713799 84099) (Nat.add (share w 100032 100657 32124) (Nat.add (share w 836795 837308 31012) (Nat.add (share w 87545 88366 28022) (Nat.add (share w 360828 360898 155951) (Nat.add (share w 635092 635338 74105) (Nat.add (share w 625755 626102 29247) (Nat.add (share w 845940 846327 47849) (Nat.add (share w 504124 504299 91426) (Nat.add (share w 996685 996877 60390) (Nat.add (share w 994701 994893 37189) (Nat.add (share w 1234152 1234898 15957) (Nat.add (share w 132500 132613 110307) (Nat.add (share w 1214486 1214938 44645) (Nat.add (share w 115017 115406 62126) (Nat.add (share w 856775 857013 57296) (Nat.add (share w 1226777 1227413 12688) (Nat.add (share w 625132 625486 32218) (Nat.add (share w 848435 848787 37254) (Nat.add (share w 1215681 1216152 35310) (Nat.add (share w 618357 618631 34940) (Nat.add (share w 1195996 1196172 84863) (Nat.add (share w 993247 993394 105914) (Nat.add (share w 1223063 1223644 15109) (Nat.add (share w 102530 103115 27157) (Nat.add (share w 823630 824044 32703) (Nat.add (share w 1208299 1208659 54170) (Nat.add (share w 632000 632252 84104) (Nat.add (share w 817864 818231 38983) (Nat.add (share w 508606 508720 119104) (Nat.add (share w 715486 715566 51392) (Nat.add (share w 125007 125239 72680) (Nat.add (share w 1001128 1001346 72007) (Nat.add (share w 989765 989918 99869) (Nat.add (share w 815401 815736 32769) (0)))))))))))))))))))))))))))))))))))
private theorem score52_eq (w : Nat) : score52 w = partialSum w ps52 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_0 : testFn score52 (19999 * 19 * total ps52) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_1 : testFn score52 (19999 * 19 * total ps52) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_2 : testFn score52 (19999 * 19 * total ps52) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_3 : testFn score52 (19999 * 19 * total ps52) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_4 : testFn score52 (19999 * 19 * total ps52) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_5 : testFn score52 (19999 * 19 * total ps52) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_6 : testFn score52 (19999 * 19 * total ps52) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_7 : testFn score52 (19999 * 19 * total ps52) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_8 : testFn score52 (19999 * 19 * total ps52) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_9 : testFn score52 (19999 * 19 * total ps52) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_10 : testFn score52 (19999 * 19 * total ps52) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_11 : testFn score52 (19999 * 19 * total ps52) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_12 : testFn score52 (19999 * 19 * total ps52) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_13 : testFn score52 (19999 * 19 * total ps52) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_14 : testFn score52 (19999 * 19 * total ps52) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_15 : testFn score52 (19999 * 19 * total ps52) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_16 : testFn score52 (19999 * 19 * total ps52) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_17 : testFn score52 (19999 * 19 * total ps52) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_18 : testFn score52 (19999 * 19 * total ps52) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_19 : testFn score52 (19999 * 19 * total ps52) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_20 : testFn score52 (19999 * 19 * total ps52) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_21 : testFn score52 (19999 * 19 * total ps52) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_22 : testFn score52 (19999 * 19 * total ps52) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_23 : testFn score52 (19999 * 19 * total ps52) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_24 : testFn score52 (19999 * 19 * total ps52) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_25 : testFn score52 (19999 * 19 * total ps52) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_26 : testFn score52 (19999 * 19 * total ps52) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_27 : testFn score52 (19999 * 19 * total ps52) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_28 : testFn score52 (19999 * 19 * total ps52) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_29 : testFn score52 (19999 * 19 * total ps52) 11137 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_30 : testFn score52 (19999 * 19 * total ps52) 11521 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_31 : testFn score52 (19999 * 19 * total ps52) 11905 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws52_32 : testFn score52 (19999 * 19 * total ps52) 12289 21 = true := by
  decide +kernel

private theorem weights52 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 12309) :
    100000 * partialSum w ps52 ≤ 19999 * (19 * w * total ps52) := by
  by_cases hsplit : w < 6145
  · by_cases hsplit : w < 3073
    · by_cases hsplit : w < 1537
      · by_cases hsplit : w < 769
        · by_cases hsplit : w < 385
          · exact windowFn ps52 score52 (total ps52) score52_eq 1 384 w ws52_0 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 385 384 w ws52_1 (by omega) (by omega)
        · by_cases hsplit : w < 1153
          · exact windowFn ps52 score52 (total ps52) score52_eq 769 384 w ws52_2 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 1153 384 w ws52_3 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · by_cases hsplit : w < 1921
          · exact windowFn ps52 score52 (total ps52) score52_eq 1537 384 w ws52_4 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 1921 384 w ws52_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps52 score52 (total ps52) score52_eq 2305 384 w ws52_6 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 2689 384 w ws52_7 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 3841
        · by_cases hsplit : w < 3457
          · exact windowFn ps52 score52 (total ps52) score52_eq 3073 384 w ws52_8 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 3457 384 w ws52_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps52 score52 (total ps52) score52_eq 3841 384 w ws52_10 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 4225 384 w ws52_11 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · by_cases hsplit : w < 4993
          · exact windowFn ps52 score52 (total ps52) score52_eq 4609 384 w ws52_12 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 4993 384 w ws52_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps52 score52 (total ps52) score52_eq 5377 384 w ws52_14 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 5761 384 w ws52_15 (by omega) (by omega)
  · by_cases hsplit : w < 9217
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps52 score52 (total ps52) score52_eq 6145 384 w ws52_16 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 6529 384 w ws52_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps52 score52 (total ps52) score52_eq 6913 384 w ws52_18 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 7297 384 w ws52_19 (by omega) (by omega)
      · by_cases hsplit : w < 8449
        · by_cases hsplit : w < 8065
          · exact windowFn ps52 score52 (total ps52) score52_eq 7681 384 w ws52_20 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 8065 384 w ws52_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps52 score52 (total ps52) score52_eq 8449 384 w ws52_22 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 8833 384 w ws52_23 (by omega) (by omega)
    · by_cases hsplit : w < 10753
      · by_cases hsplit : w < 9985
        · by_cases hsplit : w < 9601
          · exact windowFn ps52 score52 (total ps52) score52_eq 9217 384 w ws52_24 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 9601 384 w ws52_25 (by omega) (by omega)
        · by_cases hsplit : w < 10369
          · exact windowFn ps52 score52 (total ps52) score52_eq 9985 384 w ws52_26 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 10369 384 w ws52_27 (by omega) (by omega)
      · by_cases hsplit : w < 11521
        · by_cases hsplit : w < 11137
          · exact windowFn ps52 score52 (total ps52) score52_eq 10753 384 w ws52_28 (by omega) (by omega)
          · exact windowFn ps52 score52 (total ps52) score52_eq 11137 384 w ws52_29 (by omega) (by omega)
        · by_cases hsplit : w < 11905
          · exact windowFn ps52 score52 (total ps52) score52_eq 11521 384 w ws52_30 (by omega) (by omega)
          · by_cases hsplit : w < 12289
            · exact windowFn ps52 score52 (total ps52) score52_eq 11905 384 w ws52_31 (by omega) (by omega)
            · exact windowFn ps52 score52 (total ps52) score52_eq 12289 21 w ws52_32 (by omega) (by omega)

private theorem group52 {M : Nat} (hlo : 1007 ≤ M) (hhi : M ≤ 1011) : Target M := by
  have hpieces : checkPieces 1001 17 ps52 = true := by decide +kernel
  refine assemble (W := 12309) (by decide) (by decide +kernel) hpieces ?_ ?_ weights52 ?_
  · omega
  · omega
  · decide +kernel

private def ps53 : Pieces :=
  [(848345, 848697, 41028),
  (623290, 623626, 24179),
  (636900, 637125, 51553),
  (1203652, 1203940, 27946),
  (999150, 999373, 99637),
  (861601, 861771, 111893),
  (360802, 360872, 139824),
  (992271, 992443, 72175),
  (488833, 488945, 71080),
  (615326, 615559, 42857),
  (1010032, 1010145, 56590),
  (505582, 505764, 77150),
  (109475, 109949, 36802),
  (626989, 627321, 46948),
  (620228, 620524, 64208),
  (715126, 715209, 62437),
  (817955, 818321, 39809),
  (851670, 851976, 58222),
  (615929, 616171, 29848),
  (993280, 993427, 90042),
  (62259, 63472, 15635),
  (984904, 985018, 97853),
  (134326, 134411, 138096),
  (97050, 97718, 23687),
  (72199, 73256, 16339),
  (1229316, 1229988, 19402),
  (828561, 829064, 44705),
  (1242791, 1243662, 6793),
  (1003600, 1003788, 44067),
  (67229, 68364, 26869),
  (844223, 844631, 28587),
  (1214625, 1215077, 43909),
  (1208544, 1208906, 58337),
  (1204831, 1205137, 42702),
  (131841, 131965, 127825),
  (617777, 618042, 35927)]

private def score53 (w : Nat) : Nat :=
  Nat.add (share w 848345 848697 41028) (Nat.add (share w 623290 623626 24179) (Nat.add (share w 636900 637125 51553) (Nat.add (share w 1203652 1203940 27946) (Nat.add (share w 999150 999373 99637) (Nat.add (share w 861601 861771 111893) (Nat.add (share w 360802 360872 139824) (Nat.add (share w 992271 992443 72175) (Nat.add (share w 488833 488945 71080) (Nat.add (share w 615326 615559 42857) (Nat.add (share w 1010032 1010145 56590) (Nat.add (share w 505582 505764 77150) (Nat.add (share w 109475 109949 36802) (Nat.add (share w 626989 627321 46948) (Nat.add (share w 620228 620524 64208) (Nat.add (share w 715126 715209 62437) (Nat.add (share w 817955 818321 39809) (Nat.add (share w 851670 851976 58222) (Nat.add (share w 615929 616171 29848) (Nat.add (share w 993280 993427 90042) (Nat.add (share w 62259 63472 15635) (Nat.add (share w 984904 985018 97853) (Nat.add (share w 134326 134411 138096) (Nat.add (share w 97050 97718 23687) (Nat.add (share w 72199 73256 16339) (Nat.add (share w 1229316 1229988 19402) (Nat.add (share w 828561 829064 44705) (Nat.add (share w 1242791 1243662 6793) (Nat.add (share w 1003600 1003788 44067) (Nat.add (share w 67229 68364 26869) (Nat.add (share w 844223 844631 28587) (Nat.add (share w 1214625 1215077 43909) (Nat.add (share w 1208544 1208906 58337) (Nat.add (share w 1204831 1205137 42702) (Nat.add (share w 131841 131965 127825) (Nat.add (share w 617777 618042 35927) (0))))))))))))))))))))))))))))))))))))
private theorem score53_eq (w : Nat) : score53 w = partialSum w ps53 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_0 : testFn score53 (19999 * 19 * total ps53) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_1 : testFn score53 (19999 * 19 * total ps53) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_2 : testFn score53 (19999 * 19 * total ps53) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_3 : testFn score53 (19999 * 19 * total ps53) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_4 : testFn score53 (19999 * 19 * total ps53) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_5 : testFn score53 (19999 * 19 * total ps53) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_6 : testFn score53 (19999 * 19 * total ps53) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_7 : testFn score53 (19999 * 19 * total ps53) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_8 : testFn score53 (19999 * 19 * total ps53) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_9 : testFn score53 (19999 * 19 * total ps53) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_10 : testFn score53 (19999 * 19 * total ps53) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_11 : testFn score53 (19999 * 19 * total ps53) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_12 : testFn score53 (19999 * 19 * total ps53) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_13 : testFn score53 (19999 * 19 * total ps53) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_14 : testFn score53 (19999 * 19 * total ps53) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_15 : testFn score53 (19999 * 19 * total ps53) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_16 : testFn score53 (19999 * 19 * total ps53) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_17 : testFn score53 (19999 * 19 * total ps53) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_18 : testFn score53 (19999 * 19 * total ps53) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_19 : testFn score53 (19999 * 19 * total ps53) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_20 : testFn score53 (19999 * 19 * total ps53) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_21 : testFn score53 (19999 * 19 * total ps53) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_22 : testFn score53 (19999 * 19 * total ps53) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_23 : testFn score53 (19999 * 19 * total ps53) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_24 : testFn score53 (19999 * 19 * total ps53) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_25 : testFn score53 (19999 * 19 * total ps53) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_26 : testFn score53 (19999 * 19 * total ps53) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_27 : testFn score53 (19999 * 19 * total ps53) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_28 : testFn score53 (19999 * 19 * total ps53) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_29 : testFn score53 (19999 * 19 * total ps53) 11137 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_30 : testFn score53 (19999 * 19 * total ps53) 11521 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_31 : testFn score53 (19999 * 19 * total ps53) 11905 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws53_32 : testFn score53 (19999 * 19 * total ps53) 12289 77 = true := by
  decide +kernel

private theorem weights53 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 12365) :
    100000 * partialSum w ps53 ≤ 19999 * (19 * w * total ps53) := by
  by_cases hsplit : w < 6145
  · by_cases hsplit : w < 3073
    · by_cases hsplit : w < 1537
      · by_cases hsplit : w < 769
        · by_cases hsplit : w < 385
          · exact windowFn ps53 score53 (total ps53) score53_eq 1 384 w ws53_0 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 385 384 w ws53_1 (by omega) (by omega)
        · by_cases hsplit : w < 1153
          · exact windowFn ps53 score53 (total ps53) score53_eq 769 384 w ws53_2 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 1153 384 w ws53_3 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · by_cases hsplit : w < 1921
          · exact windowFn ps53 score53 (total ps53) score53_eq 1537 384 w ws53_4 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 1921 384 w ws53_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps53 score53 (total ps53) score53_eq 2305 384 w ws53_6 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 2689 384 w ws53_7 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 3841
        · by_cases hsplit : w < 3457
          · exact windowFn ps53 score53 (total ps53) score53_eq 3073 384 w ws53_8 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 3457 384 w ws53_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps53 score53 (total ps53) score53_eq 3841 384 w ws53_10 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 4225 384 w ws53_11 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · by_cases hsplit : w < 4993
          · exact windowFn ps53 score53 (total ps53) score53_eq 4609 384 w ws53_12 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 4993 384 w ws53_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps53 score53 (total ps53) score53_eq 5377 384 w ws53_14 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 5761 384 w ws53_15 (by omega) (by omega)
  · by_cases hsplit : w < 9217
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps53 score53 (total ps53) score53_eq 6145 384 w ws53_16 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 6529 384 w ws53_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps53 score53 (total ps53) score53_eq 6913 384 w ws53_18 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 7297 384 w ws53_19 (by omega) (by omega)
      · by_cases hsplit : w < 8449
        · by_cases hsplit : w < 8065
          · exact windowFn ps53 score53 (total ps53) score53_eq 7681 384 w ws53_20 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 8065 384 w ws53_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps53 score53 (total ps53) score53_eq 8449 384 w ws53_22 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 8833 384 w ws53_23 (by omega) (by omega)
    · by_cases hsplit : w < 10753
      · by_cases hsplit : w < 9985
        · by_cases hsplit : w < 9601
          · exact windowFn ps53 score53 (total ps53) score53_eq 9217 384 w ws53_24 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 9601 384 w ws53_25 (by omega) (by omega)
        · by_cases hsplit : w < 10369
          · exact windowFn ps53 score53 (total ps53) score53_eq 9985 384 w ws53_26 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 10369 384 w ws53_27 (by omega) (by omega)
      · by_cases hsplit : w < 11521
        · by_cases hsplit : w < 11137
          · exact windowFn ps53 score53 (total ps53) score53_eq 10753 384 w ws53_28 (by omega) (by omega)
          · exact windowFn ps53 score53 (total ps53) score53_eq 11137 384 w ws53_29 (by omega) (by omega)
        · by_cases hsplit : w < 11905
          · exact windowFn ps53 score53 (total ps53) score53_eq 11521 384 w ws53_30 (by omega) (by omega)
          · by_cases hsplit : w < 12289
            · exact windowFn ps53 score53 (total ps53) score53_eq 11905 384 w ws53_31 (by omega) (by omega)
            · exact windowFn ps53 score53 (total ps53) score53_eq 12289 77 w ws53_32 (by omega) (by omega)

private theorem group53 {M : Nat} (hlo : 1012 ≤ M) (hhi : M ≤ 1016) : Target M := by
  have hpieces : checkPieces 1006 17 ps53 = true := by decide +kernel
  refine assemble (W := 12365) (by decide) (by decide +kernel) hpieces ?_ ?_ weights53 ?_
  · omega
  · omega
  · decide +kernel

private def ps54 : Pieces :=
  [(71842, 72900, 20765),
  (501613, 501821, 43034),
  (633167, 633400, 90202),
  (817202, 817557, 44645),
  (620246, 620542, 28137),
  (91624, 92374, 28374),
  (106461, 106979, 32000),
  (1207529, 1207873, 42271),
  (847463, 847824, 49010),
  (94097, 94808, 13550),
  (849933, 850261, 7479),
  (998664, 998880, 46199),
  (617805, 618069, 54724),
  (89151, 89940, 9821),
  (1216016, 1216487, 45534),
  (844992, 845388, 55751),
  (840051, 840515, 20397),
  (849094, 849433, 23345),
  (510485, 510624, 78443),
  (1212397, 1212814, 31660),
  (509982, 510125, 77591),
  (818045, 818366, 49334),
  (1005565, 1005730, 70757),
  (101515, 102111, 38240),
  (995251, 995423, 68132),
  (989865, 990018, 108777),
  (1208706, 1209068, 47715),
  (1214832, 1215285, 50340),
  (626981, 627312, 50889),
  (992309, 992481, 42549),
  (1225762, 1226378, 17424),
  (818842, 819218, 23174),
  (133662, 133756, 115755),
  (1006560, 1006713, 76575),
  (622688, 623015, 40300),
  (625131, 625480, 44275)]

private def score54 (w : Nat) : Nat :=
  Nat.add (share w 71842 72900 20765) (Nat.add (share w 501613 501821 43034) (Nat.add (share w 633167 633400 90202) (Nat.add (share w 817202 817557 44645) (Nat.add (share w 620246 620542 28137) (Nat.add (share w 91624 92374 28374) (Nat.add (share w 106461 106979 32000) (Nat.add (share w 1207529 1207873 42271) (Nat.add (share w 847463 847824 49010) (Nat.add (share w 94097 94808 13550) (Nat.add (share w 849933 850261 7479) (Nat.add (share w 998664 998880 46199) (Nat.add (share w 617805 618069 54724) (Nat.add (share w 89151 89940 9821) (Nat.add (share w 1216016 1216487 45534) (Nat.add (share w 844992 845388 55751) (Nat.add (share w 840051 840515 20397) (Nat.add (share w 849094 849433 23345) (Nat.add (share w 510485 510624 78443) (Nat.add (share w 1212397 1212814 31660) (Nat.add (share w 509982 510125 77591) (Nat.add (share w 818045 818366 49334) (Nat.add (share w 1005565 1005730 70757) (Nat.add (share w 101515 102111 38240) (Nat.add (share w 995251 995423 68132) (Nat.add (share w 989865 990018 108777) (Nat.add (share w 1208706 1209068 47715) (Nat.add (share w 1214832 1215285 50340) (Nat.add (share w 626981 627312 50889) (Nat.add (share w 992309 992481 42549) (Nat.add (share w 1225762 1226378 17424) (Nat.add (share w 818842 819218 23174) (Nat.add (share w 133662 133756 115755) (Nat.add (share w 1006560 1006713 76575) (Nat.add (share w 622688 623015 40300) (Nat.add (share w 625131 625480 44275) (0))))))))))))))))))))))))))))))))))))
private theorem score54_eq (w : Nat) : score54 w = partialSum w ps54 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_0 : testFn score54 (19999 * 19 * total ps54) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_1 : testFn score54 (19999 * 19 * total ps54) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_2 : testFn score54 (19999 * 19 * total ps54) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_3 : testFn score54 (19999 * 19 * total ps54) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_4 : testFn score54 (19999 * 19 * total ps54) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_5 : testFn score54 (19999 * 19 * total ps54) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_6 : testFn score54 (19999 * 19 * total ps54) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_7 : testFn score54 (19999 * 19 * total ps54) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_8 : testFn score54 (19999 * 19 * total ps54) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_9 : testFn score54 (19999 * 19 * total ps54) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_10 : testFn score54 (19999 * 19 * total ps54) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_11 : testFn score54 (19999 * 19 * total ps54) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_12 : testFn score54 (19999 * 19 * total ps54) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_13 : testFn score54 (19999 * 19 * total ps54) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_14 : testFn score54 (19999 * 19 * total ps54) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_15 : testFn score54 (19999 * 19 * total ps54) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_16 : testFn score54 (19999 * 19 * total ps54) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_17 : testFn score54 (19999 * 19 * total ps54) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_18 : testFn score54 (19999 * 19 * total ps54) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_19 : testFn score54 (19999 * 19 * total ps54) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_20 : testFn score54 (19999 * 19 * total ps54) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_21 : testFn score54 (19999 * 19 * total ps54) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_22 : testFn score54 (19999 * 19 * total ps54) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_23 : testFn score54 (19999 * 19 * total ps54) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_24 : testFn score54 (19999 * 19 * total ps54) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_25 : testFn score54 (19999 * 19 * total ps54) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws54_26 : testFn score54 (19999 * 19 * total ps54) 9985 373 = true := by
  decide +kernel

private theorem weights54 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 10357) :
    100000 * partialSum w ps54 ≤ 19999 * (19 * w * total ps54) := by
  by_cases hsplit : w < 4993
  · by_cases hsplit : w < 2305
    · by_cases hsplit : w < 1153
      · by_cases hsplit : w < 385
        · exact windowFn ps54 score54 (total ps54) score54_eq 1 384 w ws54_0 (by omega) (by omega)
        · by_cases hsplit : w < 769
          · exact windowFn ps54 score54 (total ps54) score54_eq 385 384 w ws54_1 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 769 384 w ws54_2 (by omega) (by omega)
      · by_cases hsplit : w < 1537
        · exact windowFn ps54 score54 (total ps54) score54_eq 1153 384 w ws54_3 (by omega) (by omega)
        · by_cases hsplit : w < 1921
          · exact windowFn ps54 score54 (total ps54) score54_eq 1537 384 w ws54_4 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 1921 384 w ws54_5 (by omega) (by omega)
    · by_cases hsplit : w < 3457
      · by_cases hsplit : w < 2689
        · exact windowFn ps54 score54 (total ps54) score54_eq 2305 384 w ws54_6 (by omega) (by omega)
        · by_cases hsplit : w < 3073
          · exact windowFn ps54 score54 (total ps54) score54_eq 2689 384 w ws54_7 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 3073 384 w ws54_8 (by omega) (by omega)
      · by_cases hsplit : w < 4225
        · by_cases hsplit : w < 3841
          · exact windowFn ps54 score54 (total ps54) score54_eq 3457 384 w ws54_9 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 3841 384 w ws54_10 (by omega) (by omega)
        · by_cases hsplit : w < 4609
          · exact windowFn ps54 score54 (total ps54) score54_eq 4225 384 w ws54_11 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 4609 384 w ws54_12 (by omega) (by omega)
  · by_cases hsplit : w < 7681
    · by_cases hsplit : w < 6145
      · by_cases hsplit : w < 5377
        · exact windowFn ps54 score54 (total ps54) score54_eq 4993 384 w ws54_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps54 score54 (total ps54) score54_eq 5377 384 w ws54_14 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 5761 384 w ws54_15 (by omega) (by omega)
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps54 score54 (total ps54) score54_eq 6145 384 w ws54_16 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 6529 384 w ws54_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps54 score54 (total ps54) score54_eq 6913 384 w ws54_18 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 7297 384 w ws54_19 (by omega) (by omega)
    · by_cases hsplit : w < 8833
      · by_cases hsplit : w < 8065
        · exact windowFn ps54 score54 (total ps54) score54_eq 7681 384 w ws54_20 (by omega) (by omega)
        · by_cases hsplit : w < 8449
          · exact windowFn ps54 score54 (total ps54) score54_eq 8065 384 w ws54_21 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 8449 384 w ws54_22 (by omega) (by omega)
      · by_cases hsplit : w < 9601
        · by_cases hsplit : w < 9217
          · exact windowFn ps54 score54 (total ps54) score54_eq 8833 384 w ws54_23 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 9217 384 w ws54_24 (by omega) (by omega)
        · by_cases hsplit : w < 9985
          · exact windowFn ps54 score54 (total ps54) score54_eq 9601 384 w ws54_25 (by omega) (by omega)
          · exact windowFn ps54 score54 (total ps54) score54_eq 9985 373 w ws54_26 (by omega) (by omega)

private theorem group54 {M : Nat} (hlo : 1017 ≤ M) (hhi : M ≤ 1021) : Target M := by
  have hpieces : checkPieces 1011 17 ps54 = true := by decide +kernel
  refine assemble (W := 10357) (by decide) (by decide +kernel) hpieces ?_ ?_ weights54 ?_
  · omega
  · omega
  · decide +kernel

private def ps55 : Pieces :=
  [(819721, 820106, 38794),
  (497218, 497420, 28967),
  (995768, 995945, 41842),
  (1244066, 1244949, 8417),
  (625130, 625478, 41191),
  (826194, 826642, 25142),
  (815662, 815996, 27753),
  (616633, 616881, 41179),
  (621487, 621797, 33590),
  (845754, 846138, 52402),
  (415985, 416129, 92980),
  (848212, 848562, 22870),
  (506521, 506661, 79075),
  (503074, 503276, 41046),
  (1007006, 1007153, 43363),
  (613610, 613819, 34095),
  (1008988, 1009113, 123916),
  (994778, 994969, 70527),
  (1227092, 1227724, 22396),
  (44421, 45899, 7499),
  (1213791, 1214226, 30208),
  (83791, 84659, 21696),
  (805953, 806163, 47321),
  (1205269, 1205579, 21425),
  (1216213, 1216684, 51009),
  (715469, 715548, 98014),
  (638637, 638842, 49996),
  (622706, 623030, 22495),
  (78870, 79814, 17531),
  (1207694, 1208039, 38744),
  (115780, 116151, 50985),
  (638010, 638221, 89055),
  (108398, 108884, 34534),
  (1010925, 1011026, 144488),
  (995274, 995445, 58602),
  (356924, 357014, 138305),
  (71488, 72546, 16857),
  (835921, 836438, 30140),
  (1210118, 1210500, 26584),
  (133004, 133108, 169595)]

private def score55 (w : Nat) : Nat :=
  Nat.add (share w 819721 820106 38794) (Nat.add (share w 497218 497420 28967) (Nat.add (share w 995768 995945 41842) (Nat.add (share w 1244066 1244949 8417) (Nat.add (share w 625130 625478 41191) (Nat.add (share w 826194 826642 25142) (Nat.add (share w 815662 815996 27753) (Nat.add (share w 616633 616881 41179) (Nat.add (share w 621487 621797 33590) (Nat.add (share w 845754 846138 52402) (Nat.add (share w 415985 416129 92980) (Nat.add (share w 848212 848562 22870) (Nat.add (share w 506521 506661 79075) (Nat.add (share w 503074 503276 41046) (Nat.add (share w 1007006 1007153 43363) (Nat.add (share w 613610 613819 34095) (Nat.add (share w 1008988 1009113 123916) (Nat.add (share w 994778 994969 70527) (Nat.add (share w 1227092 1227724 22396) (Nat.add (share w 44421 45899 7499) (Nat.add (share w 1213791 1214226 30208) (Nat.add (share w 83791 84659 21696) (Nat.add (share w 805953 806163 47321) (Nat.add (share w 1205269 1205579 21425) (Nat.add (share w 1216213 1216684 51009) (Nat.add (share w 715469 715548 98014) (Nat.add (share w 638637 638842 49996) (Nat.add (share w 622706 623030 22495) (Nat.add (share w 78870 79814 17531) (Nat.add (share w 1207694 1208039 38744) (Nat.add (share w 115780 116151 50985) (Nat.add (share w 638010 638221 89055) (Nat.add (share w 108398 108884 34534) (Nat.add (share w 1010925 1011026 144488) (Nat.add (share w 995274 995445 58602) (Nat.add (share w 356924 357014 138305) (Nat.add (share w 71488 72546 16857) (Nat.add (share w 835921 836438 30140) (Nat.add (share w 1210118 1210500 26584) (Nat.add (share w 133004 133108 169595) (0))))))))))))))))))))))))))))))))))))))))
private theorem score55_eq (w : Nat) : score55 w = partialSum w ps55 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_0 : testFn score55 (19999 * 19 * total ps55) 1 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_1 : testFn score55 (19999 * 19 * total ps55) 385 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_2 : testFn score55 (19999 * 19 * total ps55) 769 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_3 : testFn score55 (19999 * 19 * total ps55) 1153 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_4 : testFn score55 (19999 * 19 * total ps55) 1537 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_5 : testFn score55 (19999 * 19 * total ps55) 1921 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_6 : testFn score55 (19999 * 19 * total ps55) 2305 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_7 : testFn score55 (19999 * 19 * total ps55) 2689 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_8 : testFn score55 (19999 * 19 * total ps55) 3073 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_9 : testFn score55 (19999 * 19 * total ps55) 3457 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_10 : testFn score55 (19999 * 19 * total ps55) 3841 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_11 : testFn score55 (19999 * 19 * total ps55) 4225 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_12 : testFn score55 (19999 * 19 * total ps55) 4609 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_13 : testFn score55 (19999 * 19 * total ps55) 4993 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_14 : testFn score55 (19999 * 19 * total ps55) 5377 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_15 : testFn score55 (19999 * 19 * total ps55) 5761 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_16 : testFn score55 (19999 * 19 * total ps55) 6145 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_17 : testFn score55 (19999 * 19 * total ps55) 6529 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_18 : testFn score55 (19999 * 19 * total ps55) 6913 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_19 : testFn score55 (19999 * 19 * total ps55) 7297 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_20 : testFn score55 (19999 * 19 * total ps55) 7681 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_21 : testFn score55 (19999 * 19 * total ps55) 8065 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_22 : testFn score55 (19999 * 19 * total ps55) 8449 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_23 : testFn score55 (19999 * 19 * total ps55) 8833 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_24 : testFn score55 (19999 * 19 * total ps55) 9217 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_25 : testFn score55 (19999 * 19 * total ps55) 9601 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_26 : testFn score55 (19999 * 19 * total ps55) 9985 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_27 : testFn score55 (19999 * 19 * total ps55) 10369 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_28 : testFn score55 (19999 * 19 * total ps55) 10753 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_29 : testFn score55 (19999 * 19 * total ps55) 11137 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_30 : testFn score55 (19999 * 19 * total ps55) 11521 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_31 : testFn score55 (19999 * 19 * total ps55) 11905 384 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem ws55_32 : testFn score55 (19999 * 19 * total ps55) 12289 200 = true := by
  decide +kernel

private theorem weights55 (w : Nat) (hw₁ : 1 ≤ w) (hw₂ : w < 1 + 12488) :
    100000 * partialSum w ps55 ≤ 19999 * (19 * w * total ps55) := by
  by_cases hsplit : w < 6145
  · by_cases hsplit : w < 3073
    · by_cases hsplit : w < 1537
      · by_cases hsplit : w < 769
        · by_cases hsplit : w < 385
          · exact windowFn ps55 score55 (total ps55) score55_eq 1 384 w ws55_0 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 385 384 w ws55_1 (by omega) (by omega)
        · by_cases hsplit : w < 1153
          · exact windowFn ps55 score55 (total ps55) score55_eq 769 384 w ws55_2 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 1153 384 w ws55_3 (by omega) (by omega)
      · by_cases hsplit : w < 2305
        · by_cases hsplit : w < 1921
          · exact windowFn ps55 score55 (total ps55) score55_eq 1537 384 w ws55_4 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 1921 384 w ws55_5 (by omega) (by omega)
        · by_cases hsplit : w < 2689
          · exact windowFn ps55 score55 (total ps55) score55_eq 2305 384 w ws55_6 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 2689 384 w ws55_7 (by omega) (by omega)
    · by_cases hsplit : w < 4609
      · by_cases hsplit : w < 3841
        · by_cases hsplit : w < 3457
          · exact windowFn ps55 score55 (total ps55) score55_eq 3073 384 w ws55_8 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 3457 384 w ws55_9 (by omega) (by omega)
        · by_cases hsplit : w < 4225
          · exact windowFn ps55 score55 (total ps55) score55_eq 3841 384 w ws55_10 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 4225 384 w ws55_11 (by omega) (by omega)
      · by_cases hsplit : w < 5377
        · by_cases hsplit : w < 4993
          · exact windowFn ps55 score55 (total ps55) score55_eq 4609 384 w ws55_12 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 4993 384 w ws55_13 (by omega) (by omega)
        · by_cases hsplit : w < 5761
          · exact windowFn ps55 score55 (total ps55) score55_eq 5377 384 w ws55_14 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 5761 384 w ws55_15 (by omega) (by omega)
  · by_cases hsplit : w < 9217
    · by_cases hsplit : w < 7681
      · by_cases hsplit : w < 6913
        · by_cases hsplit : w < 6529
          · exact windowFn ps55 score55 (total ps55) score55_eq 6145 384 w ws55_16 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 6529 384 w ws55_17 (by omega) (by omega)
        · by_cases hsplit : w < 7297
          · exact windowFn ps55 score55 (total ps55) score55_eq 6913 384 w ws55_18 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 7297 384 w ws55_19 (by omega) (by omega)
      · by_cases hsplit : w < 8449
        · by_cases hsplit : w < 8065
          · exact windowFn ps55 score55 (total ps55) score55_eq 7681 384 w ws55_20 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 8065 384 w ws55_21 (by omega) (by omega)
        · by_cases hsplit : w < 8833
          · exact windowFn ps55 score55 (total ps55) score55_eq 8449 384 w ws55_22 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 8833 384 w ws55_23 (by omega) (by omega)
    · by_cases hsplit : w < 10753
      · by_cases hsplit : w < 9985
        · by_cases hsplit : w < 9601
          · exact windowFn ps55 score55 (total ps55) score55_eq 9217 384 w ws55_24 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 9601 384 w ws55_25 (by omega) (by omega)
        · by_cases hsplit : w < 10369
          · exact windowFn ps55 score55 (total ps55) score55_eq 9985 384 w ws55_26 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 10369 384 w ws55_27 (by omega) (by omega)
      · by_cases hsplit : w < 11521
        · by_cases hsplit : w < 11137
          · exact windowFn ps55 score55 (total ps55) score55_eq 10753 384 w ws55_28 (by omega) (by omega)
          · exact windowFn ps55 score55 (total ps55) score55_eq 11137 384 w ws55_29 (by omega) (by omega)
        · by_cases hsplit : w < 11905
          · exact windowFn ps55 score55 (total ps55) score55_eq 11521 384 w ws55_30 (by omega) (by omega)
          · by_cases hsplit : w < 12289
            · exact windowFn ps55 score55 (total ps55) score55_eq 11905 384 w ws55_31 (by omega) (by omega)
            · exact windowFn ps55 score55 (total ps55) score55_eq 12289 200 w ws55_32 (by omega) (by omega)

private theorem group55 {M : Nat} (hlo : 1022 ≤ M) (hhi : M ≤ 1023) : Target M := by
  have hpieces : checkPieces 1016 14 ps55 = true := by decide +kernel
  refine assemble (W := 12488) (by decide) (by decide +kernel) hpieces ?_ ?_ weights55 ?_
  · omega
  · omega
  · decide +kernel

end RunnerCertificate

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro M hlo _ hhi
  by_cases hsplit : M < 891
  · by_cases hsplit : M < 821
    · by_cases hsplit : M < 786
      · by_cases hsplit : M < 766
        · by_cases hsplit : M < 756
          · exact RunnerCertificate.group0 (by omega) (by omega)
          · by_cases hsplit : M < 761
            · exact RunnerCertificate.group1 (by omega) (by omega)
            · exact RunnerCertificate.group2 (by omega) (by omega)
        · by_cases hsplit : M < 776
          · by_cases hsplit : M < 771
            · exact RunnerCertificate.group3 (by omega) (by omega)
            · exact RunnerCertificate.group4 (by omega) (by omega)
          · by_cases hsplit : M < 781
            · exact RunnerCertificate.group5 (by omega) (by omega)
            · exact RunnerCertificate.group6 (by omega) (by omega)
      · by_cases hsplit : M < 801
        · by_cases hsplit : M < 791
          · exact RunnerCertificate.group7 (by omega) (by omega)
          · by_cases hsplit : M < 796
            · exact RunnerCertificate.group8 (by omega) (by omega)
            · exact RunnerCertificate.group9 (by omega) (by omega)
        · by_cases hsplit : M < 811
          · by_cases hsplit : M < 806
            · exact RunnerCertificate.group10 (by omega) (by omega)
            · exact RunnerCertificate.group11 (by omega) (by omega)
          · by_cases hsplit : M < 816
            · exact RunnerCertificate.group12 (by omega) (by omega)
            · exact RunnerCertificate.group13 (by omega) (by omega)
    · by_cases hsplit : M < 856
      · by_cases hsplit : M < 836
        · by_cases hsplit : M < 826
          · exact RunnerCertificate.group14 (by omega) (by omega)
          · by_cases hsplit : M < 831
            · exact RunnerCertificate.group15 (by omega) (by omega)
            · exact RunnerCertificate.group16 (by omega) (by omega)
        · by_cases hsplit : M < 846
          · by_cases hsplit : M < 841
            · exact RunnerCertificate.group17 (by omega) (by omega)
            · exact RunnerCertificate.group18 (by omega) (by omega)
          · by_cases hsplit : M < 851
            · exact RunnerCertificate.group19 (by omega) (by omega)
            · exact RunnerCertificate.group20 (by omega) (by omega)
      · by_cases hsplit : M < 871
        · by_cases hsplit : M < 861
          · exact RunnerCertificate.group21 (by omega) (by omega)
          · by_cases hsplit : M < 866
            · exact RunnerCertificate.group22 (by omega) (by omega)
            · exact RunnerCertificate.group23 (by omega) (by omega)
        · by_cases hsplit : M < 881
          · by_cases hsplit : M < 876
            · exact RunnerCertificate.group24 (by omega) (by omega)
            · exact RunnerCertificate.group25 (by omega) (by omega)
          · by_cases hsplit : M < 886
            · exact RunnerCertificate.group26 (by omega) (by omega)
            · exact RunnerCertificate.group27 (by omega) (by omega)
  · by_cases hsplit : M < 961
    · by_cases hsplit : M < 926
      · by_cases hsplit : M < 906
        · by_cases hsplit : M < 896
          · exact RunnerCertificate.group28 (by omega) (by omega)
          · by_cases hsplit : M < 901
            · exact RunnerCertificate.group29 (by omega) (by omega)
            · exact RunnerCertificate.group30 (by omega) (by omega)
        · by_cases hsplit : M < 916
          · by_cases hsplit : M < 911
            · exact RunnerCertificate.group31 (by omega) (by omega)
            · exact RunnerCertificate.group32 (by omega) (by omega)
          · by_cases hsplit : M < 921
            · exact RunnerCertificate.group33 (by omega) (by omega)
            · exact RunnerCertificate.group34 (by omega) (by omega)
      · by_cases hsplit : M < 941
        · by_cases hsplit : M < 931
          · exact RunnerCertificate.group35 (by omega) (by omega)
          · by_cases hsplit : M < 936
            · exact RunnerCertificate.group36 (by omega) (by omega)
            · exact RunnerCertificate.group37 (by omega) (by omega)
        · by_cases hsplit : M < 951
          · by_cases hsplit : M < 946
            · exact RunnerCertificate.group38 (by omega) (by omega)
            · exact RunnerCertificate.group39 (by omega) (by omega)
          · by_cases hsplit : M < 956
            · exact RunnerCertificate.group40 (by omega) (by omega)
            · exact RunnerCertificate.group41 (by omega) (by omega)
    · by_cases hsplit : M < 992
      · by_cases hsplit : M < 974
        · by_cases hsplit : M < 966
          · exact RunnerCertificate.group42 (by omega) (by omega)
          · by_cases hsplit : M < 969
            · exact RunnerCertificate.group43 (by omega) (by omega)
            · exact RunnerCertificate.group44 (by omega) (by omega)
        · by_cases hsplit : M < 982
          · by_cases hsplit : M < 979
            · exact RunnerCertificate.group45 (by omega) (by omega)
            · exact RunnerCertificate.group46 (by omega) (by omega)
          · by_cases hsplit : M < 987
            · exact RunnerCertificate.group47 (by omega) (by omega)
            · exact RunnerCertificate.group48 (by omega) (by omega)
      · by_cases hsplit : M < 1007
        · by_cases hsplit : M < 997
          · exact RunnerCertificate.group49 (by omega) (by omega)
          · by_cases hsplit : M < 1002
            · exact RunnerCertificate.group50 (by omega) (by omega)
            · exact RunnerCertificate.group51 (by omega) (by omega)
        · by_cases hsplit : M < 1017
          · by_cases hsplit : M < 1012
            · exact RunnerCertificate.group52 (by omega) (by omega)
            · exact RunnerCertificate.group53 (by omega) (by omega)
          · by_cases hsplit : M < 1022
            · exact RunnerCertificate.group54 (by omega) (by omega)
            · exact RunnerCertificate.group55 (by omega) (by omega)



