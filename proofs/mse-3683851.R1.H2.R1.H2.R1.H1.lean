import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1

-- Step mse-3683851.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mse-3683851.R1.H2.R1.H2.R1
-- Credit: @ordinarybob
-- Proof via 11-smooth enumeration up to 27732 and distinct prime factors >= 13.

namespace OMA_mse_3683851_R1_H2_R1_H2_R1_H1

private def smoothChunk0 : List Nat := [
  1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18,
  20, 21, 22, 24, 25, 27, 28, 30, 32, 33, 35, 36, 40, 42, 44, 45,
  48, 49, 50, 54, 55, 56, 60, 63, 64, 66, 70, 72, 75, 77, 80, 81,
  84, 88, 90, 96, 98, 99, 100, 105, 108, 110, 112, 120, 121, 125, 126, 128,
  132, 135, 140, 144, 147, 150, 154, 160, 162, 165, 168, 175, 176, 180, 189, 192,
  196, 198, 200, 210, 216, 220, 224, 225, 231, 240, 242, 243, 245, 250, 252, 256,
  264, 270, 275, 280, 288, 294, 297, 300, 308, 315, 320, 324, 330, 336, 343, 350,
  352, 360, 363, 375, 378, 384, 385, 392, 396, 400, 405, 420, 432, 440, 441, 448,
  450, 462, 480, 484, 486, 490, 495, 500, 504, 512, 525, 528, 539, 540, 550, 560,
  567, 576, 588, 594, 600, 605, 616, 625, 630, 640, 648, 660, 672, 675, 686, 693,
  700, 704, 720, 726, 729, 735, 750, 756, 768, 770, 784, 792, 800, 810, 825, 840,
  847, 864, 875, 880, 882, 891, 896, 900, 924, 945, 960, 968, 972, 980, 990, 1000,
  1008, 1024, 1029, 1050, 1056, 1078, 1080, 1089
]

private def smoothChunk1 : List Nat := [
  1100, 1120, 1125, 1134, 1152, 1155, 1176, 1188, 1200, 1210, 1215, 1225, 1232, 1250, 1260, 1280,
  1296, 1320, 1323, 1331, 1344, 1350, 1372, 1375, 1386, 1400, 1408, 1440, 1452, 1458, 1470, 1485,
  1500, 1512, 1536, 1540, 1568, 1575, 1584, 1600, 1617, 1620, 1650, 1680, 1694, 1701, 1715, 1728,
  1750, 1760, 1764, 1782, 1792, 1800, 1815, 1848, 1875, 1890, 1920, 1925, 1936, 1944, 1960, 1980,
  2000, 2016, 2025, 2048, 2058, 2079, 2100, 2112, 2156, 2160, 2178, 2187, 2200, 2205, 2240, 2250,
  2268, 2304, 2310, 2352, 2376, 2400, 2401, 2420, 2430, 2450, 2464, 2475, 2500, 2520, 2541, 2560,
  2592, 2625, 2640, 2646, 2662, 2673, 2688, 2695, 2700, 2744, 2750, 2772, 2800, 2816, 2835, 2880,
  2904, 2916, 2940, 2970, 3000, 3024, 3025, 3072, 3080, 3087, 3125, 3136, 3150, 3168, 3200, 3234,
  3240, 3267, 3300, 3360, 3375, 3388, 3402, 3430, 3456, 3465, 3500, 3520, 3528, 3564, 3584, 3600,
  3630, 3645, 3675, 3696, 3750, 3773, 3780, 3840, 3850, 3872, 3888, 3920, 3960, 3969, 3993, 4000,
  4032, 4050, 4096, 4116, 4125, 4158, 4200, 4224, 4235, 4312, 4320, 4356, 4374, 4375, 4400, 4410,
  4455, 4480, 4500, 4536, 4608, 4620, 4704, 4725, 4752, 4800, 4802, 4840, 4851, 4860, 4900, 4928,
  4950, 5000, 5040, 5082, 5103, 5120, 5145, 5184
]

private def smoothChunk2 : List Nat := [
  5250, 5280, 5292, 5324, 5346, 5376, 5390, 5400, 5445, 5488, 5500, 5544, 5600, 5625, 5632, 5670,
  5760, 5775, 5808, 5832, 5880, 5929, 5940, 6000, 6048, 6050, 6075, 6125, 6144, 6160, 6174, 6237,
  6250, 6272, 6300, 6336, 6400, 6468, 6480, 6534, 6561, 6600, 6615, 6655, 6720, 6750, 6776, 6804,
  6860, 6875, 6912, 6930, 7000, 7040, 7056, 7128, 7168, 7200, 7203, 7260, 7290, 7350, 7392, 7425,
  7500, 7546, 7560, 7623, 7680, 7700, 7744, 7776, 7840, 7875, 7920, 7938, 7986, 8000, 8019, 8064,
  8085, 8100, 8192, 8232, 8250, 8316, 8400, 8448, 8470, 8505, 8575, 8624, 8640, 8712, 8748, 8750,
  8800, 8820, 8910, 8960, 9000, 9072, 9075, 9216, 9240, 9261, 9317, 9375, 9408, 9450, 9504, 9600,
  9604, 9625, 9680, 9702, 9720, 9800, 9801, 9856, 9900, 10000, 10080, 10125, 10164, 10206, 10240, 10290,
  10368, 10395, 10500, 10560, 10584, 10648, 10692, 10752, 10780, 10800, 10890, 10935, 10976, 11000, 11025, 11088,
  11200, 11250, 11264, 11319, 11340, 11520, 11550, 11616, 11664, 11760, 11858, 11880, 11907, 11979, 12000, 12005,
  12096, 12100, 12150, 12250, 12288, 12320, 12348, 12375, 12474, 12500, 12544, 12600, 12672, 12705, 12800, 12936,
  12960, 13068, 13122, 13125, 13200, 13230, 13310, 13365, 13440, 13475, 13500, 13552, 13608, 13720, 13750, 13824,
  13860, 14000, 14080, 14112, 14175, 14256, 14336, 14400
]

private def smoothChunk3 : List Nat := [
  14406, 14520, 14553, 14580, 14641, 14700, 14784, 14850, 15000, 15092, 15120, 15125, 15246, 15309, 15360, 15400,
  15435, 15488, 15552, 15625, 15680, 15750, 15840, 15876, 15972, 16000, 16038, 16128, 16170, 16200, 16335, 16384,
  16464, 16500, 16632, 16800, 16807, 16875, 16896, 16940, 17010, 17150, 17248, 17280, 17325, 17424, 17496, 17500,
  17600, 17640, 17787, 17820, 17920, 18000, 18144, 18150, 18225, 18375, 18432, 18480, 18522, 18634, 18711, 18750,
  18816, 18865, 18900, 19008, 19200, 19208, 19250, 19360, 19404, 19440, 19600, 19602, 19683, 19712, 19800, 19845,
  19965, 20000, 20160, 20250, 20328, 20412, 20480, 20580, 20625, 20736, 20790, 21000, 21120, 21168, 21175, 21296,
  21384, 21504, 21560, 21600, 21609, 21780, 21870, 21875, 21952, 22000, 22050, 22176, 22275, 22400, 22500, 22528,
  22638, 22680, 22869, 23040, 23100, 23232, 23328, 23520, 23625, 23716, 23760, 23814, 23958, 24000, 24010, 24057,
  24192, 24200, 24255, 24300, 24500, 24576, 24640, 24696, 24750, 24948, 25000, 25088, 25200, 25344, 25410, 25515,
  25600, 25725, 25872, 25920, 26136, 26244, 26250, 26400, 26411, 26460, 26620, 26730, 26880, 26950, 27000, 27104,
  27216, 27225, 27440, 27500, 27648, 27720
]

private def smoothList : List Nat :=
  smoothChunk0 ++ smoothChunk1 ++ smoothChunk2 ++ smoothChunk3

private def isStrictSortedAux : Nat → List Nat → Bool
  | _, [] => true
  | a, b :: bs => if a < b then isStrictSortedAux b bs else false

private def isStrictSorted : List Nat → Bool
  | [] => true
  | a :: as => isStrictSortedAux a as

private lemma isStrictSortedAux_sound :
    ∀ (bs : List Nat) (a : Nat),
      isStrictSortedAux a bs = true → (∀ b ∈ bs, a < b) ∧ bs.Pairwise (· < ·)
  | [], _, _ => ⟨by simp, List.Pairwise.nil⟩
  | b :: bs, a, h => by
    simp only [isStrictSortedAux] at h
    split at h
    · rename_i hab
      obtain ⟨h1, h2⟩ := isStrictSortedAux_sound bs b h
      refine ⟨?_, List.pairwise_cons.mpr ⟨h1, h2⟩⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcb
      · exact hab
      · exact lt_trans hab (h1 c hcb)
    · simp at h

private lemma isStrictSorted_sound :
    ∀ (xs : List Nat), isStrictSorted xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    obtain ⟨h1, h2⟩ := isStrictSortedAux_sound as a h
    exact List.pairwise_cons.mpr ⟨h1, h2⟩

private def checkMulClosed (p bound : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, ys =>
    if p * x ≤ bound then
      match ys with
      | [] => false
      | y :: ys' =>
        if p * x == y then checkMulClosed p bound xs ys'
        else if y < p * x then checkMulClosed p bound (x :: xs) ys'
        else false
    else true

private lemma checkMulClosed_sound (p bound : Nat) :
    ∀ (n : Nat) (xs ys : List Nat), xs.length + ys.length ≤ n →
      xs.Pairwise (· < ·) →
      checkMulClosed p bound xs ys = true →
      ∀ x ∈ xs, p * x ≤ bound → p * x ∈ ys
  | 0, xs, ys, hn, _, _, x, hx, _ => by
    cases xs with
    | nil => simp at hx
    | cons _ _ => simp at hn
  | n + 1, [], _, _, _, _, _, hx, _ => by simp at hx
  | n + 1, x :: xs, ys, hn, hpw, hchk, z, hz, hzb => by
    unfold checkMulClosed at hchk
    split at hchk
    · rename_i hxb
      cases ys with
      | nil => simp at hchk
      | cons y ys' =>
        simp only [] at hchk
        split at hchk
        · rename_i heq
          have heq' : p * x = y := by simpa using heq
          rcases List.mem_cons.mp hz with rfl | hzs
          · rw [heq']; exact List.mem_cons_self
          · have hpw' : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
            have hlen : xs.length + ys'.length ≤ n := by simp at hn; omega
            exact List.mem_cons_of_mem y (checkMulClosed_sound p bound n xs ys' hlen hpw' hchk z hzs hzb)
        · split at hchk
          · have hlen : (x :: xs).length + ys'.length ≤ n := by simp at hn ⊢; omega
            exact List.mem_cons_of_mem y (checkMulClosed_sound p bound n (x :: xs) ys' hlen hpw hchk z hz hzb)
          · simp at hchk
    · rename_i hnot
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact absurd hzb hnot
      · have hlt : x < z := (List.pairwise_cons.mp hpw).1 z hzs
        have hle : p * x ≤ p * z := Nat.mul_le_mul_left p (Nat.le_of_lt hlt)
        exact absurd (le_trans hle hzb) hnot

private def noSixInWindow (lo gap exA exF : Nat) : List Nat → Bool
  | a :: b :: c :: d :: e :: f :: rest =>
    if lo ≤ a then
      if (gap < f - a) || (a == exA && f == exF) then
        noSixInWindow lo gap exA exF (b :: c :: d :: e :: f :: rest)
      else false
    else
      noSixInWindow lo gap exA exF (b :: c :: d :: e :: f :: rest)
  | _ => true

private lemma filter_eq_nil_of_gt (n gap : Nat) :
    ∀ (xs : List Nat), (∀ x ∈ xs, n + gap < x) →
      xs.filter (fun x => decide (n ≤ x ∧ x ≤ n + gap)) = []
  | [], _ => rfl
  | x :: xs, h => by
    have hx : n + gap < x := h x List.mem_cons_self
    have hdec : decide (n ≤ x ∧ x ≤ n + gap) = false := by
      simp only [decide_eq_false_iff_not]; omega
    simp only [List.filter_cons, hdec, Bool.false_eq_true, ↓reduceIte]
    exact filter_eq_nil_of_gt n gap xs (fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma filter_length_le_five (lo gap exA exF n : Nat)
    (hlo : lo ≤ n) (hnotex : ¬ (n ≤ exA ∧ exF ≤ n + gap)) :
    ∀ (xs : List Nat), xs.Pairwise (· < ·) →
      noSixInWindow lo gap exA exF xs = true →
      (xs.filter (fun x => decide (n ≤ x ∧ x ≤ n + gap))).length ≤ 5
  | [], _, _ => by simp
  | [a], _, _ => le_trans (List.length_filter_le _ _) (by simp)
  | [a, b], _, _ => le_trans (List.length_filter_le _ _) (by simp)
  | [a, b, c], _, _ => le_trans (List.length_filter_le _ _) (by simp)
  | [a, b, c, d], _, _ => le_trans (List.length_filter_le _ _) (by simp)
  | [a, b, c, d, e], _, _ => le_trans (List.length_filter_le _ _) (by simp)
  | a :: b :: c :: d :: e :: f :: rest, hpw, hno => by
    by_cases ha : decide (n ≤ a ∧ a ≤ n + gap) = true
    · have ha' : n ≤ a ∧ a ≤ n + gap := of_decide_eq_true ha
      have hloa : lo ≤ a := le_trans hlo ha'.1
      simp only [noSixInWindow, hloa, ↓reduceIte] at hno
      split at hno
      · rename_i hcond
        have hfgt : n + gap < f := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with hgap | ⟨rfl, rfl⟩
          · omega
          · omega
        have hpw_f : ∀ x ∈ f :: rest, n + gap < x := by
          have h1 := (List.pairwise_cons.mp hpw).2
          have h2 := (List.pairwise_cons.mp h1).2
          have h3 := (List.pairwise_cons.mp h2).2
          have h4 := (List.pairwise_cons.mp h3).2
          have h5 := (List.pairwise_cons.mp h4).2
          have h6 := (List.pairwise_cons.mp h5).1
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hxr
          · exact hfgt
          · exact lt_trans hfgt (h6 x hxr)
        have htail : (f :: rest).filter (fun x => decide (n ≤ x ∧ x ≤ n + gap)) = [] :=
          filter_eq_nil_of_gt n gap (f :: rest) hpw_f
        have hsplit : a :: b :: c :: d :: e :: f :: rest = [a, b, c, d, e] ++ (f :: rest) := rfl
        rw [hsplit, List.filter_append, htail, List.append_nil]
        exact le_trans (List.length_filter_le _ _) (by simp)
      · simp at hno
    · have haf : decide (n ≤ a ∧ a ≤ n + gap) = false := Bool.eq_false_iff.mpr ha
      rw [List.filter_cons, haf]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpw' : (b :: c :: d :: e :: f :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hno' : noSixInWindow lo gap exA exF (b :: c :: d :: e :: f :: rest) = true := by
        simp only [noSixInWindow] at hno
        split at hno
        · split at hno
          · exact hno
          · simp at hno
        · exact hno
      exact filter_length_le_five lo gap exA exF n hlo hnotex (b :: c :: d :: e :: f :: rest) hpw' hno'

private lemma smoothList_sorted_bool : isStrictSorted smoothList = true := by decide +kernel
private lemma smoothList_sorted : smoothList.Pairwise (· < ·) :=
  isStrictSorted_sound smoothList smoothList_sorted_bool

private lemma one_mem_smoothList : 1 ∈ smoothList := by decide +kernel
private lemma mul2_closed : checkMulClosed 2 27732 smoothList smoothList = true := by decide +kernel
private lemma mul3_closed : checkMulClosed 3 27732 smoothList smoothList = true := by decide +kernel
private lemma mul5_closed : checkMulClosed 5 27732 smoothList smoothList = true := by decide +kernel
private lemma mul7_closed : checkMulClosed 7 27732 smoothList smoothList = true := by decide +kernel
private lemma mul11_closed : checkMulClosed 11 27732 smoothList smoothList = true := by decide +kernel
private lemma noSix12 : noSixInWindow 145 11 0 0 smoothList = true := by decide +kernel
private lemma noSix13 : noSixInWindow 170 12 240 252 smoothList = true := by decide +kernel

private def Smooth11 (m : Nat) : Prop :=
  0 < m ∧ ∀ p : Nat, p.Prime → p ∣ m → p ≤ 11

private lemma mem_smoothList_of_smooth11 :
    ∀ m : Nat, m ≤ 27732 → Smooth11 m → m ∈ smoothList := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hsm
    rcases hsm with ⟨hm0, hfac⟩
    by_cases hm1 : m = 1
    · subst hm1; exact one_mem_smoothList
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      have hple : p ≤ 11 := hfac p hp hpdvd
      set q := m / p
      have hmul : p * q = m := Nat.mul_div_cancel' hpdvd
      have hq0 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with hq | hq
        · rw [hq, mul_zero] at hmul; omega
        · exact hq
      have hqlt : q < m := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hqsm : Smooth11 q := by
        refine ⟨hq0, fun r hr hrd => hfac r hr (dvd_trans hrd ?_)⟩
        exact ⟨p, by rw [mul_comm, hmul]⟩
      have hqmem : q ∈ smoothList := ih q hqlt (by omega) hqsm
      have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
        interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
          exact Or.inr (Or.inr (Or.inr (Or.inr rfl))) | exfalso; exact absurd hp (by decide)
      rw [← hmul]
      rcases hcases with hp2 | hp3 | hp5 | hp7 | hp11
      · rw [hp2] at hmul ⊢
        exact checkMulClosed_sound 2 27732 _ smoothList smoothList le_rfl smoothList_sorted mul2_closed q hqmem (by omega)
      · rw [hp3] at hmul ⊢
        exact checkMulClosed_sound 3 27732 _ smoothList smoothList le_rfl smoothList_sorted mul3_closed q hqmem (by omega)
      · rw [hp5] at hmul ⊢
        exact checkMulClosed_sound 5 27732 _ smoothList smoothList le_rfl smoothList_sorted mul5_closed q hqmem (by omega)
      · rw [hp7] at hmul ⊢
        exact checkMulClosed_sound 7 27732 _ smoothList smoothList le_rfl smoothList_sorted mul7_closed q hqmem (by omega)
      · rw [hp11] at hmul ⊢
        exact checkMulClosed_sound 11 27732 _ smoothList smoothList le_rfl smoothList_sorted mul11_closed q hqmem (by omega)

private lemma lcm_11 : (Finset.Icc 1 11).lcm id = 27720 := by decide +kernel
private lemma lcm_12 : (Finset.Icc 1 12).lcm id = 27720 := by decide +kernel

private lemma exists_dvd_in_range (n k p : Nat) (hp : 0 < p) (hpk : p ≤ k) :
    ∃ i < k, p ∣ n + i := by
  refine ⟨(p - n % p) % p, lt_of_lt_of_le (Nat.mod_lt _ hp) hpk, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  have h1 : n % p < p := Nat.mod_lt n hp
  by_cases h0 : n % p = 0
  · simp [h0]
  · have h2 : (p - n % p) % p = p - n % p := Nat.mod_eq_of_lt (by omega)
    rw [h2, Nat.add_mod, Nat.mod_eq_of_lt (show p - n % p < p by omega)]
    have h3 : n % p + (p - n % p) = p := by omega
    rw [h3, Nat.mod_self]

private lemma card_ge_of_smooth_le_five (n k : Nat)
    (hpos : ∀ i < k, 1 < n + i) (hk12 : 12 ≤ k) (hk13 : k ≤ 13)
    (hbound : ∀ i < k, n + i ≤ 27732)
    (hsmooth5 : (smoothList.filter (fun x => decide (n ≤ x ∧ x ≤ n + (k - 1)))).length ≤ 5) :
    k ≤ (∏ i ∈ Finset.range k, (n + i)).primeFactors.card := by
  classical
  set P := ∏ i ∈ Finset.range k, (n + i)
  have hP0 : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have := hpos i (Finset.mem_range.mp hi)
    omega
  set smallPrimes : Finset Nat := {2, 3, 5, 7, 11}
  have hsmall_sub : smallPrimes ⊆ P.primeFactors := by
    intro p hp
    have hp_prime : p.Prime := by
      simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    have hple : p ≤ k := by
      simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
    obtain ⟨i, hik, hpdvd⟩ := exists_dvd_in_range n k p hp_prime.pos hple
    have hidvd : n + i ∣ P := Finset.dvd_prod_of_mem (fun j => n + j) (Finset.mem_range.mpr hik)
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans hpdvd hidvd, hP0⟩
  set smoothIdx := (Finset.range k).filter (fun i => Smooth11 (n + i))
  set roughIdx := (Finset.range k).filter (fun i => ¬ Smooth11 (n + i))
  have hsplit : smoothIdx ∪ roughIdx = Finset.range k := by
    ext i
    simp only [smoothIdx, roughIdx, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj_sr : Disjoint smoothIdx roughIdx := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [smoothIdx, roughIdx, Finset.mem_filter] at hi1 hi2
    exact hi2.2 hi1.2
  have hsum_k : smoothIdx.card + roughIdx.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj_sr, hsplit, Finset.card_range]
  have hsmooth_card : smoothIdx.card ≤ 5 := by
    have hinj : Set.InjOn (fun i => n + i) (smoothIdx : Set Nat) := by
      intro a _ b _ h; dsimp only at h; omega
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : smoothIdx.image (fun i => n + i) ⊆
        (smoothList.filter (fun x => decide (n ≤ x ∧ x ≤ n + (k - 1)))).toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simp only [smoothIdx, Finset.mem_filter, Finset.mem_range] at hi
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨mem_smoothList_of_smooth11 (n + i) (hbound i hi.1) hi.2, ?_⟩
      simp only [decide_eq_true_eq]
      omega
    exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) hsmooth5)
  have hex_big : ∀ i : Nat, i ∈ roughIdx → ∃ p : Nat, p.Prime ∧ p ∣ n + i ∧ 13 ≤ p := by
    intro i hi
    have hi_mem : i ∈ Finset.range k ∧ ¬ Smooth11 (n + i) := Finset.mem_filter.mp hi
    have hi_lt : i < k := Finset.mem_range.mp hi_mem.1
    have hni : 0 < n + i := by have := hpos i hi_lt; omega
    have hnot : ¬ ∀ p : Nat, p.Prime → p ∣ n + i → p ≤ 11 := fun hall => hi_mem.2 ⟨hni, hall⟩
    push Not at hnot
    obtain ⟨p, hp, hpdvd, hgt⟩ := hnot
    have hp12 : p ≠ 12 := by rintro rfl; exact absurd hp (by decide)
    exact ⟨p, hp, hpdvd, by omega⟩
  let bigPrime : Nat → Nat := fun i =>
    if h : i ∈ roughIdx then Classical.choose (hex_big i h) else 0
  have hbig_spec : ∀ i (hi : i ∈ roughIdx),
      (bigPrime i).Prime ∧ bigPrime i ∣ n + i ∧ 13 ≤ bigPrime i := by
    intro i hi
    simp only [bigPrime, hi, ↓reduceDIte]
    exact Classical.choose_spec (hex_big i hi)
  set bigPrimes := roughIdx.image bigPrime
  have hbig_sub : bigPrimes ⊆ P.primeFactors := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpr, hpdvd, _⟩ := hbig_spec i hi
    have hik : i ∈ Finset.range k := (Finset.mem_filter.mp hi).1
    have hidvd : n + i ∣ P := Finset.dvd_prod_of_mem (fun j => n + j) hik
    exact Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans hpdvd hidvd, hP0⟩
  have hdisj_sb : Disjoint smallPrimes bigPrimes := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp2
    have h13 : 13 ≤ bigPrime i := (hbig_spec i hi).2.2
    simp only [smallPrimes, Finset.mem_insert, Finset.mem_singleton] at hp1
    rcases hp1 with h | h | h | h | h <;> omega
  have hbig_inj : Set.InjOn bigPrime (roughIdx : Set Nat) := by
    intro i hi j hj heq
    have hi_k : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj_k : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    obtain ⟨_, hdi, h13⟩ := hbig_spec i hi
    obtain ⟨_, hdj, _⟩ := hbig_spec j hj
    rw [← heq] at hdj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨a, ha⟩ := hdi
      obtain ⟨b, hb⟩ := hdj
      have hdsub : bigPrime i ∣ j - i := by
        refine ⟨b - a, ?_⟩
        rw [Nat.mul_sub_left_distrib, ← hb, ← ha]
        omega
      have hle : bigPrime i ≤ j - i := Nat.le_of_dvd (by omega) hdsub
      omega
    · obtain ⟨a, ha⟩ := hdi
      obtain ⟨b, hb⟩ := hdj
      have hdsub : bigPrime i ∣ i - j := by
        refine ⟨a - b, ?_⟩
        rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
        omega
      have hle : bigPrime i ≤ i - j := Nat.le_of_dvd (by omega) hdsub
      omega
  have hbig_card : bigPrimes.card = roughIdx.card :=
    Finset.card_image_of_injOn hbig_inj
  have hsmall_card : smallPrimes.card = 5 := by decide
  have hunion : smallPrimes ∪ bigPrimes ⊆ P.primeFactors :=
    Finset.union_subset hsmall_sub hbig_sub
  have hcard : 5 + roughIdx.card ≤ P.primeFactors.card := by
    calc 5 + roughIdx.card
        = smallPrimes.card + bigPrimes.card := by rw [hsmall_card, hbig_card]
      _ = (smallPrimes ∪ bigPrimes).card := (Finset.card_union_of_disjoint hdisj_sb).symm
      _ ≤ P.primeFactors.card := Finset.card_le_card hunion
  omega

end OMA_mse_3683851_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1.H1 := by
  intro n k h hsq hL hk12 hk13
  have hk_cases : k = 12 ∨ k = 13 := by omega
  rcases hk_cases with rfl | rfl
  · have hL' : n ≤ 27720 := by
      have : (Finset.Icc 1 (12 - 1)).lcm id = 27720 := OMA_mse_3683851_R1_H2_R1_H2_R1_H1.lcm_11
      omega
    have hlo : 145 ≤ n := by nlinarith
    have hsm5 := OMA_mse_3683851_R1_H2_R1_H2_R1_H1.filter_length_le_five
      145 11 0 0 n hlo (by omega)
      OMA_mse_3683851_R1_H2_R1_H2_R1_H1.smoothList
      OMA_mse_3683851_R1_H2_R1_H2_R1_H1.smoothList_sorted
      OMA_mse_3683851_R1_H2_R1_H2_R1_H1.noSix12
    exact OMA_mse_3683851_R1_H2_R1_H2_R1_H1.card_ge_of_smooth_le_five n 12
      (fun i hi => (h i hi).1) (by omega) (by omega) (fun i hi => by omega) hsm5
  · have hL' : n ≤ 27720 := by
      have : (Finset.Icc 1 (13 - 1)).lcm id = 27720 := OMA_mse_3683851_R1_H2_R1_H2_R1_H1.lcm_12
      omega
    have hlo : 170 ≤ n := by nlinarith
    by_cases h240 : n = 240
    · subst h240
      have hnp : ¬ (240 + 1).Prime := (h 1 (by omega)).2
      exact absurd (by norm_num : Nat.Prime (240 + 1)) hnp
    · have hsm5 := OMA_mse_3683851_R1_H2_R1_H2_R1_H1.filter_length_le_five
        170 12 240 252 n hlo (by omega)
        OMA_mse_3683851_R1_H2_R1_H2_R1_H1.smoothList
        OMA_mse_3683851_R1_H2_R1_H2_R1_H1.smoothList_sorted
        OMA_mse_3683851_R1_H2_R1_H2_R1_H1.noSix13
      exact OMA_mse_3683851_R1_H2_R1_H2_R1_H1.card_ge_of_smooth_le_five n 13
        (fun i hi => (h i hi).1) (by omega) (by omega) (fun i hi => by omega) hsm5
