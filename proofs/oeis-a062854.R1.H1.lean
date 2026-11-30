import OMAReductions.R_oeis_a062854_R1

-- Step oeis-a062854.R1.H1: hypothesis H1 of reduction oeis-a062854.R1
-- Credit: @huurou
-- H1 := ∀ n : ℕ, 2 < n → n < 5393 → (n:ℝ) / log (n:ℝ) < a n

lemma mul_log_bound {n a e b : ℕ} (hn : 1 < n) (hb : 0 < b)
    (hpow : 2 ^ e ≤ n ^ b) (hnum : n * b * 10000 < a * e * 6931) :
    (n : ℝ) / Real.log (n : ℝ) < (a : ℝ) := by
  have hpow' : (2 : ℝ) ^ e ≤ (n : ℝ) ^ b := by exact_mod_cast hpow
  have hlogs := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ e) hpow'
  rw [Real.log_pow, Real.log_pow] at hlogs
  have htwo : (6931 : ℝ) / 10000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog := (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) e)).trans hlogs
  have hnum' : (n : ℝ) * b * 10000 < (a : ℝ) * e * 6931 := by exact_mod_cast hnum
  apply (div_lt_iff₀ (Real.log_pos (by exact_mod_cast hn))).2
  by_contra! h
  linarith only [hnum', mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ b by exact_mod_cast hb.le)]

open OMA.S_oeis_a062854

namespace SmallRange

private def table (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).image fun p : ℕ × ℕ => p.1 * p.2

private def hasOldFactor (n k : ℕ) : Bool :=
  (List.range' (k + 1) (min (n - 1) (n * k).sqrt - k)).any
    fun d => n * k % d == 0

private def newMultipliers (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun k => !(hasOldFactor n k)

private lemma oldFactor_of_mul {n k x y : ℕ} (hk : 0 < k) (hx : x < n) (hy : y < n)
    (hxy : x ≤ y) (heq : x * y = n * k) : hasOldFactor n k = true := by
  have hsmall : k < x := by
    by_contra! h
    have hle : x * y ≤ k * y := Nat.mul_le_mul_right _ h
    have hlt : k * y < k * n := Nat.mul_lt_mul_of_pos_left hy hk
    rw [heq, mul_comm n k] at hle
    exact (Nat.not_lt_of_ge hle) hlt
  have hsqrt : x ≤ (n * k).sqrt := by
    apply Nat.le_sqrt.mpr
    rw [← heq]
    exact Nat.mul_le_mul_left _ hxy
  unfold hasOldFactor
  apply List.any_eq_true.mpr
  refine ⟨x, ?_, ?_⟩
  · rw [List.mem_range']
    have hmin : x ≤ min (n - 1) (n * k).sqrt := le_min (by omega) hsqrt
    refine ⟨x - (k + 1), by omega, ?_⟩
    simp only [one_mul]
    omega
  · have hd : x ∣ n * k := heq ▸ dvd_mul_right x y
    simpa using Nat.mod_eq_zero_of_dvd hd

private lemma newMultipliers_length_le (n : ℕ) (hn : 0 < n) :
    (newMultipliers n).length ≤ a n := by
  let K := (newMultipliers n).toFinset
  have hsubset : K.image (n * ·) ⊆ table n \ table (n - 1) := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
    have h := List.mem_filter.mp (List.mem_toFinset.mp hk)
    have hk₁ : 0 < k := by have := List.mem_range'.mp h.1; omega
    have hk₂ : k ≤ n := by have := List.mem_range'.mp h.1; omega
    have hk₃ : hasOldFactor n k = false := by simpa using h.2
    apply Finset.mem_sdiff.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨(n, k), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩⟩, rfl⟩
    · intro hold
      obtain ⟨⟨x, y⟩, hmem, heq⟩ := Finset.mem_image.mp hold
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
      have hx' : x < n := lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 (by omega)
      have hy' : y < n := lt_of_le_of_lt (Finset.mem_Icc.mp hy).2 (by omega)
      change x * y = n * k at heq
      have hfactor : hasOldFactor n k = true := by
        rcases le_total x y with h | h
        · exact oldFactor_of_mul hk₁ hx' hy' h heq
        · exact oldFactor_of_mul hk₁ hy' hx' h ((mul_comm y x).trans heq)
      simp [hk₃] at hfactor
  have hmono : table (n - 1) ⊆ table n :=
    Finset.image_subset_image <| Finset.product_subset_product
      (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
      (Finset.Icc_subset_Icc_right (Nat.sub_le n 1))
  have hnodup : (newMultipliers n).Nodup := (List.nodup_range' 1).filter _
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hn h),
    Finset.card_sdiff_of_subset hmono] at hc
  change K.card ≤ a n at hc
  rwa [show K.card = (newMultipliers n).length from List.toFinset_card_of_nodup hnodup] at hc

private def checkRow (n : ℕ) : Bool :=
  decide (n * 2 * 10000 < (newMultipliers n).length * (n ^ 2).log2 * 6931)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 4096 in
private lemma checkedBlock (i : ℕ) (hi : i < 22) :
    (List.range' (3 + 10 * i) 10).all checkRow = true := by
  interval_cases i <;> as_aux_lemma => decide +kernel

theorem small_range (n : ℕ) (h₀ : 2 < n) (h₁ : n ≤ 222) :
    (n : ℝ) / Real.log (n : ℝ) < OMA.S_oeis_a062854.a n := by
  have hn : 1 < n := by omega
  let i := (n - 3) / 10
  have hi : i < 22 := by
    dsimp [i]
    omega
  have hmem : n ∈ List.range' (3 + 10 * i) 10 := by
    refine List.mem_range'.mpr ⟨(n - 3) % 10, Nat.mod_lt _ (by decide), ?_⟩
    simp only [one_mul]
    dsimp [i]
    omega
  have hcheck := List.all_eq_true.mp (checkedBlock i hi) n hmem
  have hnum : n * 2 * 10000 <
      (newMultipliers n).length * (n ^ 2).log2 * 6931 := of_decide_eq_true hcheck
  have hpow : 2 ^ (n ^ 2).log2 ≤ n ^ 2 :=
    (Nat.le_log2 (pow_ne_zero 2 (by omega))).mp le_rfl
  have hlt := mul_log_bound (a := (newMultipliers n).length)
    hn (by decide : 0 < 2) hpow hnum
  exact hlt.trans_le (by exact_mod_cast newMultipliers_length_le n (by omega))

end SmallRange

private def largePrimeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (p.sqrt - 1)).all (fun m => !(p % m == 0))

private theorem largePrimeTest_eq (p : ℕ) : largePrimeTest p = true ↔ Nat.Prime p := by
  rw [Nat.prime_def_le_sqrt]
  simp only [largePrimeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, Nat.dvd_iff_mod_eq_zero, Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun m hm₁ hm₂ => h m ⟨hm₁, by omega⟩⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun m hm => h m hm.1 (by omega)⟩

private def largeCount (l u : ℕ) : ℕ :=
  (List.range' (l + 1) (u - l)).countP largePrimeTest

private theorem largeCount_exact (l u : ℕ) :
    largeCount l u = ((Finset.Ioc l u).filter Nat.Prime).card := by
  rw [largeCount, List.countP_eq_length_filter]
  have hnd : ((List.range' (l + 1) (u - l)).filter largePrimeTest).Nodup :=
    List.Nodup.filter _ (List.nodup_range')
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext n
  simp only [List.mem_toFinset, List.mem_filter, largePrimeTest_eq,
    List.mem_range'_1, Finset.mem_filter, Finset.mem_Ioc]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, hp⟩ <;>
    exact ⟨⟨by omega, by omega⟩, hp⟩

private theorem large_interval {n lo hi count e : ℕ} (hn : 1 < n)
    (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hcount : count ≤ largeCount hi.sqrt lo)
    (hpow : 2 ^ e ≤ lo ^ 16)
    (hnum : hi * 16 * 10000 < count * e * 6931) :
    (n : ℝ) / Real.log (n : ℝ) < OMA.S_oeis_a062854.a n := by
  rw [largeCount_exact] at hcount
  have hsubset := Finset.filter_subset_filter Nat.Prime
    (Finset.Ioc_subset_Ioc (Nat.sqrt_le_sqrt hhi) hlo)
  have ha := hcount.trans ((Finset.card_le_card hsubset).trans
    (OMA.R_oeis_a062854_R1.large_prime_bound n (by omega)))
  have hpow' := hpow.trans (Nat.pow_le_pow_left hlo 16)
  have hnum' := (Nat.mul_le_mul_right 10000 (Nat.mul_le_mul_right 16 hhi)).trans_lt hnum
  exact (mul_log_bound hn (by decide) hpow' hnum').trans_le (by exact_mod_cast ha)

private theorem largeCount_split {lo mid hi : ℕ} (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    largeCount lo hi = largeCount lo mid + largeCount mid hi := by
  simp only [largeCount_exact]
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hlo hhi, Finset.filter_union]
  exact Finset.card_union_of_disjoint ((Finset.Ioc_disjoint_Ioc_of_le (le_refl mid)).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _))

private def largeRowsValid (prev lo prevCount : ℕ) : List (ℕ × ℕ × ℕ) → Prop
  | [] => 5393 ≤ lo
  | (hi, count, e) :: rows =>
      lo ≤ hi ∧ hi.sqrt ≤ lo ∧ count = prevCount + largeCount prev lo ∧
        2 ^ e ≤ lo ^ 16 ∧ hi * 16 * 10000 < (count - largeCount 0 hi.sqrt) * e * 6931 ∧
        largeRowsValid lo (hi + 1) count rows

private theorem largeRows_apply {n : ℕ} (hn : 1 < n) (hn' : n < 5393)
    {rows : List (ℕ × ℕ × ℕ)} {prev lo prevCount : ℕ} (hlo : lo ≤ n) (hp : prev ≤ lo)
    (hprev : largeCount 0 prev = prevCount) (h : largeRowsValid prev lo prevCount rows) :
    (n : ℝ) / Real.log (n : ℝ) < OMA.S_oeis_a062854.a n := by
  induction rows generalizing prev lo prevCount with
  | nil =>
    simp only [largeRowsValid] at h
    omega
  | cons row rows ih =>
    rcases row with ⟨hi, count, e⟩
    obtain ⟨horder, hsqrt, hc, hpow, hnum, hrows⟩ := h
    have hpref : largeCount 0 lo = count := by
      rw [largeCount_split (Nat.zero_le prev) hp, hprev, ← hc]
    by_cases hhi : n ≤ hi
    · have hcount : count - largeCount 0 hi.sqrt ≤ largeCount hi.sqrt lo := by
        rw [← hpref, largeCount_split (Nat.zero_le hi.sqrt) hsqrt]
        omega
      exact large_interval hn hlo hhi hcount hpow hnum
    · exact ih (by omega) (by omega) hpref hrows

-- 各行は区間の右端、左端以下の素数の個数、対数の評価に使う累乗2^eの指数eを表す
-- 最初の区間は223から始まり、次の区間は直前の右端に1を足した数から始まる
private def largeCertificates : List (ℕ × ℕ × ℕ) :=
  [(225, 48, 124),
    (227, 48, 125),
    (232, 49, 125),
    (243, 51, 125),
    (256, 53, 126),
    (271, 55, 128),
    (288, 58, 129),
    (304, 61, 130),
    (314, 62, 132),
    (331, 65, 132),
    (348, 67, 134),
    (362, 70, 135),
    (377, 72, 136),
    (388, 74, 136),
    (409, 77, 137),
    (430, 80, 138),
    (454, 83, 140),
    (482, 87, 141),
    (516, 92, 142),
    (548, 97, 144),
    (577, 101, 145),
    (613, 106, 146),
    (660, 112, 148),
    (722, 121, 149),
    (778, 128, 151),
    (841, 137, 153),
    (913, 146, 155),
    (986, 156, 157),
    (1067, 166, 159),
    (1164, 179, 160),
    (1270, 192, 162),
    (1371, 205, 164),
    (1488, 219, 166),
    (1637, 237, 168),
    (1811, 259, 170),
    (1993, 280, 173),
    (2175, 301, 175),
    (2384, 326, 177),
    (2628, 354, 179),
    (2861, 381, 181),
    (3170, 416, 183),
    (3480, 449, 186),
    (3819, 487, 188),
    (4205, 529, 190),
    (4624, 575, 192),
    (5075, 624, 194),
    (5392, 677, 196)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
private theorem largeCertificates_valid : largeRowsValid 0 223 0 largeCertificates := by
  simp only [largeRowsValid, largeCertificates]
  repeat' apply And.intro
  all_goals decide +kernel

theorem large_range (n : ℕ) (h₀ : 223 ≤ n) (h₁ : n < 5393) :
    (n : ℝ) / Real.log (n : ℝ) < OMA.S_oeis_a062854.a n :=
  largeRows_apply (by omega) h₁ h₀ (Nat.zero_le _) (by decide) largeCertificates_valid

theorem OMA.solution : OMA.R_oeis_a062854_R1.H1 := by
  intro n h₀ h₁
  by_cases h : n ≤ 222
  · exact SmallRange.small_range n h₀ h
  · exact large_range n (by omega) h₁
