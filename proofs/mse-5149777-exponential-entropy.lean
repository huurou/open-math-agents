import OMAStatements.S_mse_5149777_exponential_entropy
import Mathlib

namespace OMA.MSE5149777EXPONENTIALENTROPY

open OMA.S_mse_5149777_exponential_entropy

open OMA.S_mse_5149777_exponential_entropy

noncomputable def gTwo (x : ℝ) : ℝ :=
  Real.log 2 - Real.log (2 - x ^ 2) - ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2

noncomputable def gTwoD (x : ℝ) : ℝ :=
  2 * x / (2 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x)) / 2

theorem gTwo_hasDeriv {x : ℝ} (h0 : -1 < x) (h1 : x < 1) : HasDerivAt gTwo (gTwoD x) x := by
  have hx2 : x ^ 2 < 1 := by nlinarith
  have h3 : (0 : ℝ) < 1 + x := by linarith
  have h4 : (0 : ℝ) < 1 - x := by linarith
  have h5 : (0 : ℝ) < 2 - x ^ 2 := by linarith
  have hA : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub 2
    simpa using this
  have hB : HasDerivAt (fun x : ℝ => Real.log (2 - x ^ 2)) (-(2 * x) / (2 - x ^ 2)) x :=
    hA.log h5.ne'
  have hC : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id' x).const_add 1
  have hD : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hE := hC.mul (hC.log h3.ne')
  have hF := hD.mul (hD.log h4.ne')
  have hG : HasDerivAt gTwo _ x :=
    ((hasDerivAt_const x (Real.log 2)).sub hB).sub ((hE.add hF).div_const 2)
  refine hG.congr_deriv ?_
  unfold gTwoD
  field_simp
  ring

theorem gTwoD_hasDeriv {x : ℝ} (h0 : -1 < x) (h1 : x < 1) :
    HasDerivAt gTwoD (x ^ 2 * (2 - 3 * x ^ 2) / ((2 - x ^ 2) ^ 2 * (1 - x ^ 2))) x := by
  have hx2 : x ^ 2 < 1 := by nlinarith
  have h3 : (0 : ℝ) < 1 + x := by linarith
  have h4 : (0 : ℝ) < 1 - x := by linarith
  have h5 : (0 : ℝ) < 2 - x ^ 2 := by linarith
  have h6 : (0 : ℝ) < 1 - x ^ 2 := by linarith
  have hA : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-(2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_sub 2
    simpa using this
  have hN : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
    have := (hasDerivAt_id' x).const_mul 2
    simpa using this
  have hC : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id' x).const_add 1
  have hD : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := (hasDerivAt_id' x).const_sub 1
  have hG : HasDerivAt gTwoD _ x :=
    (hN.div hA h5.ne').sub (((hC.log h3.ne').sub (hD.log h4.ne')).div_const 2)
  refine hG.congr_deriv ?_
  have e3 : (1 + x) ≠ 0 := h3.ne'
  have e4 : (1 - x) ≠ 0 := h4.ne'
  have e5 : (2 - x ^ 2) ≠ 0 := h5.ne'
  have e6 : (1 - x ^ 2) ≠ 0 := h6.ne'
  have e7 : (1 - x ^ 2) = (1 + x) * (1 - x) := by ring
  rw [e7]
  field_simp
  ring

theorem gTwo_cont : ContinuousOn gTwo (Set.Icc 0 1) := by
  have c1 : Continuous fun x : ℝ => (1 + x) * Real.log (1 + x) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have c2 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have c3 : ContinuousOn (fun x : ℝ => Real.log (2 - x ^ 2)) (Set.Icc 0 1) := by
    apply ContinuousOn.log
    · exact (continuous_const.sub (continuous_pow 2)).continuousOn
    · intro x hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      exact ne_of_gt (by linarith)
  exact (continuousOn_const.sub c3).sub ((c1.add c2).continuousOn.div_const 2)

theorem gTwo_zero : gTwo 0 = 0 := by
  unfold gTwo
  norm_num

theorem gTwo_one : gTwo 1 = 0 := by
  unfold gTwo
  norm_num

theorem gTwoD_zero : gTwoD 0 = 0 := by
  unfold gTwoD
  norm_num

theorem gTwoD_deriv_pos {w : ℝ} (h0 : 0 < w) (h1 : w ^ 2 < 2 / 3) : 0 < deriv gTwoD w := by
  have hw1 : w < 1 := by nlinarith
  rw [(gTwoD_hasDeriv (by linarith) hw1).deriv]
  have a1 : 0 < w ^ 2 := by positivity
  have a2 : 0 < 2 - 3 * w ^ 2 := by linarith
  have a3 : 0 < 2 - w ^ 2 := by linarith
  have a4 : 0 < 1 - w ^ 2 := by linarith
  positivity

theorem gTwoD_deriv_neg {w : ℝ} (h0 : 0 < w) (h1 : 2 / 3 < w ^ 2) (h2 : w < 1) :
    deriv gTwoD w < 0 := by
  rw [(gTwoD_hasDeriv (by linarith) h2).deriv]
  have hw2 : w ^ 2 < 1 := by nlinarith
  have a1 : 0 < w ^ 2 := by positivity
  have a2 : 2 - 3 * w ^ 2 < 0 := by linarith
  have a3 : 0 < 2 - w ^ 2 := by linarith
  have a4 : 0 < 1 - w ^ 2 := by linarith
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg a1 a2
  · positivity

theorem gTwoD_contOn {a b : ℝ} (ha : 0 ≤ a) (hb : b < 1) : ContinuousOn gTwoD (Set.Icc a b) := by
  intro w hw
  exact (gTwoD_hasDeriv (by linarith [hw.1]) (by linarith [hw.2])).continuousAt.continuousWithinAt

theorem gTwo_contOn {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : ContinuousOn gTwo (Set.Icc a b) :=
  gTwo_cont.mono (Set.Icc_subset_Icc ha hb)

theorem gTwoD_pos_small {y : ℝ} (h0 : 0 < y) (h1 : y ^ 2 ≤ 2 / 3) : 0 < gTwoD y := by
  have hy1 : y < 1 := by nlinarith
  have hm : StrictMonoOn gTwoD (Set.Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 y) (gTwoD_contOn le_rfl hy1)
    intro w hw
    rw [interior_Icc] at hw
    exact gTwoD_deriv_pos hw.1 (by nlinarith [hw.1, hw.2])
  have := hm (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  rwa [gTwoD_zero] at this

theorem gTwo_pos_small {z : ℝ} (h0 : 0 < z) (h1 : z ^ 2 ≤ 2 / 3) : 0 < gTwo z := by
  have hz1 : z < 1 := by nlinarith
  have hm : StrictMonoOn gTwo (Set.Icc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 z) (gTwo_contOn le_rfl hz1.le)
    intro w hw
    rw [interior_Icc] at hw
    rw [(gTwo_hasDeriv (by linarith [hw.1]) (by linarith [hw.2])).deriv]
    exact gTwoD_pos_small hw.1 (by nlinarith [hw.1, hw.2])
  have := hm (Set.left_mem_Icc.mpr h0.le) (Set.right_mem_Icc.mpr h0.le) h0
  rwa [gTwo_zero] at this

theorem gTwo_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : 0 < gTwo z := by
  by_cases hz : z ^ 2 ≤ 2 / 3
  · exact gTwo_pos_small h0 hz
  have hz' : 2 / 3 < z ^ 2 := not_le.mp hz
  by_cases hd : gTwoD z < 0
  · have hm : StrictAntiOn gTwo (Set.Icc z 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc z 1) (gTwo_contOn h0.le le_rfl)
      intro w hw
      rw [interior_Icc] at hw
      rw [(gTwo_hasDeriv (by linarith [hw.1]) hw.2).deriv]
      have hm2 : StrictAntiOn gTwoD (Set.Icc z w) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc z w) (gTwoD_contOn h0.le hw.2)
        intro y hy
        rw [interior_Icc] at hy
        exact gTwoD_deriv_neg (by linarith [hy.1]) (by nlinarith [hy.1]) (by linarith [hy.2, hw.2])
      have := hm2 (Set.left_mem_Icc.mpr hw.1.le) (Set.right_mem_Icc.mpr hw.1.le) hw.1
      linarith
    have := hm (Set.left_mem_Icc.mpr h1.le) (Set.right_mem_Icc.mpr h1.le) h1
    rwa [gTwo_one] at this
  · have hd' : 0 ≤ gTwoD z := not_lt.mp hd
    have hhalf : (1 / 2 : ℝ) < z := by nlinarith
    have hm : MonotoneOn gTwo (Set.Icc (1 / 2) z) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) z) (gTwo_contOn (by norm_num) h1.le)
      · intro w hw
        rw [interior_Icc] at hw
        exact (gTwo_hasDeriv (by linarith [hw.1]) (by linarith [hw.2])).differentiableAt.differentiableWithinAt
      · intro w hw
        rw [interior_Icc] at hw
        have hw0 : 0 < w := by linarith [hw.1]
        rw [(gTwo_hasDeriv (by linarith) (by linarith [hw.2])).deriv]
        by_cases hws : w ^ 2 ≤ 2 / 3
        · exact (gTwoD_pos_small hw0 hws).le
        have hws' : 2 / 3 < w ^ 2 := not_le.mp hws
        have hm2 : AntitoneOn gTwoD (Set.Icc w z) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc w z) (gTwoD_contOn hw0.le h1)
          · intro y hy
            rw [interior_Icc] at hy
            exact (gTwoD_hasDeriv (by linarith [hy.1]) (by linarith [hy.2])).differentiableAt.differentiableWithinAt
          · intro y hy
            rw [interior_Icc] at hy
            exact (gTwoD_deriv_neg (by linarith [hy.1]) (by nlinarith [hy.1]) (by linarith [hy.2])).le
        have := hm2 (Set.left_mem_Icc.mpr hw.2.le) (Set.right_mem_Icc.mpr hw.2.le) hw.2.le
        linarith
    have h2 := hm (Set.left_mem_Icc.mpr hhalf.le) (Set.right_mem_Icc.mpr hhalf.le) hhalf.le
    have h3 : 0 < gTwo (1 / 2) := gTwo_pos_small (by norm_num) (by norm_num)
    linarith

theorem pair_scalar_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hc : a + b ≤ 1) :
    1 + 4 * a * b / (a + b) ^ 2 * (Real.exp ((a + b) * Real.log 2) - 1)
      < Real.exp (-(a * Real.log a) - b * Real.log b + (a + b) * Real.log (a + b)) := by
  have hb : 0 < b := by linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = a + b := ⟨_, rfl⟩
  rw [← hcdef]
  rw [← hcdef] at hc
  have hc0 : 0 < c := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (b - a) / c := ⟨_, rfl⟩
  have hxc : x * c = b - a := by
    rw [hxdef]
    field_simp
  have hx0 : 0 < x := by
    rw [hxdef]
    exact div_pos (by linarith) hc0
  have hx1 : x < 1 := by
    rw [hxdef, div_lt_one hc0]
    linarith
  have h1x : 0 < 1 - x := by linarith
  have h1x' : 0 < 1 + x := by linarith
  have hx2 : x ^ 2 < 1 := by nlinarith
  have h5 : 0 < 2 - x ^ 2 := by linarith
  have ea : a = c * ((1 - x) / 2) := by linarith
  have eb : b = c * ((1 + x) / 2) := by linarith
  have la : Real.log a = Real.log c + Real.log (1 - x) - Real.log 2 := by
    rw [ea, Real.log_mul hc0.ne' (div_ne_zero h1x.ne' two_ne_zero), Real.log_div h1x.ne' two_ne_zero]
    ring
  have lb : Real.log b = Real.log c + Real.log (1 + x) - Real.log 2 := by
    rw [eb, Real.log_mul hc0.ne' (div_ne_zero h1x'.ne' two_ne_zero), Real.log_div h1x'.ne' two_ne_zero]
    ring
  have hmain : -(a * Real.log a) - b * Real.log b + c * Real.log c
      = c * (gTwo x + Real.log (2 - x ^ 2)) := by
    rw [la, lb, ea, eb]
    unfold gTwo
    ring
  have hv : 4 * a * b / c ^ 2 = 1 - x ^ 2 := by
    rw [ea, eb]
    field_simp
    ring
  rw [hmain, hv]
  have hg := gTwo_pos hx0 hx1
  have h2 : Real.exp (c * Real.log (2 - x ^ 2)) < Real.exp (c * (gTwo x + Real.log (2 - x ^ 2))) := by
    apply Real.exp_lt_exp.mpr
    nlinarith [mul_pos hc0 hg]
  have key := (Real.concaveOn_rpow hc0.le hc).2 (Set.mem_Ici.mpr (zero_le_one' ℝ))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - x ^ 2) (by ring)
  simp only [smul_eq_mul, Real.one_rpow, mul_one] at key
  have e2 : x ^ 2 + (1 - x ^ 2) * 2 = 2 - x ^ 2 := by ring
  rw [e2, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos h5, mul_comm (Real.log 2) c,
    mul_comm (Real.log (2 - x ^ 2)) c] at key
  nlinarith [key, h2]

theorem pair_scalar {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hc : a + b ≤ 1) :
    1 + 4 * a * b / (a + b) ^ 2 * (Real.exp ((a + b) * Real.log 2) - 1)
      < Real.exp (-(a * Real.log a) - b * Real.log b + (a + b) * Real.log (a + b)) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact pair_scalar_lt ha h hc
  · have key := pair_scalar_lt hb h (by linarith)
    have e1 : b + a = a + b := add_comm b a
    have e2 : 4 * b * a = 4 * a * b := by ring
    have e3 : -(b * Real.log b) - a * Real.log a = -(a * Real.log a) - b * Real.log b := by ring
    rw [e1, e2, e3] at key
    exact key

theorem esymm_update {n : ℕ} (f : Fin n → ℝ) (i : Fin n) (k : ℕ) (x : ℝ) :
    esymm (Function.update f i x) k
      = esymm (Function.update f i 0) k
        + x * (esymm (Function.update f i 1) k - esymm (Function.update f i 0) k) := by
  unfold esymm
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s
  · rw [Finset.prod_update_of_mem hi, Finset.prod_update_of_mem hi, Finset.prod_update_of_mem hi]
    ring
  · rw [Finset.prod_update_of_notMem hi, Finset.prod_update_of_notMem hi,
      Finset.prod_update_of_notMem hi]
    ring

theorem esymm_perm {n : ℕ} (f : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    esymm (fun l => f (σ l)) k = esymm f k := by
  unfold esymm
  apply Finset.sum_equiv (Equiv.finsetCongr σ)
  · intro s
    simp [Finset.mem_powersetCard]
  · intro s _
    simp [Equiv.finsetCongr_apply, Finset.prod_map]

theorem esymm_sym {n : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (k : ℕ) :
    esymm (Function.update (Function.update p j 1) i 0) k
      = esymm (Function.update (Function.update p j 0) i 1) k := by
  rw [← esymm_perm (Function.update (Function.update p j 0) i 1) (Equiv.swap i j) k]
  congr 1
  funext l
  by_cases hli : l = i
  · rw [hli]
    simp [hij.symm]
  · by_cases hlj : l = j
    · rw [hlj]
      simp [hij.symm]
    · simp [hli, hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]

theorem esymm_pair {n : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (k : ℕ) (x y : ℝ) :
    esymm (Function.update (Function.update p i x) j y) k
      = esymm (Function.update (Function.update p j 0) i 0) k
        + (esymm (Function.update (Function.update p j 0) i 1) k
            - esymm (Function.update (Function.update p j 0) i 0) k) * (x + y)
        + (esymm (Function.update (Function.update p j 1) i 1) k
            - 2 * esymm (Function.update (Function.update p j 0) i 1) k
            + esymm (Function.update (Function.update p j 0) i 0) k) * (x * y) := by
  rw [esymm_update (Function.update p i x) j k y, Function.update_comm hij x 0 p,
    Function.update_comm hij x 1 p, esymm_update (Function.update p j 0) i k x,
    esymm_update (Function.update p j 1) i k x, esymm_sym p hij k]
  ring

theorem bound_pair {n : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    ∃ A B D : ℝ, ∀ x y : ℝ,
      bound (Function.update (Function.update p i x) j y) = A + B * (x + y) + D * (x * y) := by
  refine ⟨∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (k.factorial : ℝ)
      * esymm (Function.update (Function.update p j 0) i 0) k,
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (k.factorial : ℝ)
      * (esymm (Function.update (Function.update p j 0) i 1) k
          - esymm (Function.update (Function.update p j 0) i 0) k),
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (k.factorial : ℝ)
      * (esymm (Function.update (Function.update p j 1) i 1) k
          - 2 * esymm (Function.update (Function.update p j 0) i 1) k
          + esymm (Function.update (Function.update p j 0) i 0) k), ?_⟩
  intro x y
  unfold bound
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [esymm_pair p hij k x y]
  ring

theorem sum_upd2 {n : ℕ} (g : ℝ → ℝ) (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (x y : ℝ) :
    ∑ l, g (Function.update (Function.update p i x) j y l)
      = ∑ l, g (p l) - g (p i) - g (p j) + g x + g y := by
  have h : ∀ l, g (Function.update (Function.update p i x) j y l)
      = g (p l) + (if l = i then g x - g (p i) else 0) + (if l = j then g y - g (p j) else 0) := by
    intro l
    by_cases hlj : l = j
    · rw [hlj]
      simp [hij.symm]
    · by_cases hli : l = i
      · rw [hli]
        simp [hij]
      · simp [hlj, hli]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem entropy_pair {n : ℕ} (p : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) (x y : ℝ) :
    entropy (Function.update (Function.update p i x) j y)
      = entropy p + p i * Real.log (p i) + p j * Real.log (p j) - x * Real.log x
        - y * Real.log y := by
  unfold entropy
  have h := sum_upd2 (fun t => t * Real.log t) p hij x y
  beta_reduce at h
  rw [h]
  ring

theorem gap_pair {n : ℕ} (p : Fin n → ℝ) (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l = 1) {i j : Fin n}
    (hi : 0 < p i) (hj : 0 < p j) (hne : p i ≠ p j) :
    ∃ (q0 q1 : Fin n → ℝ) (v : ℝ), (∀ l, 0 ≤ q0 l) ∧ ∑ l, q0 l = 1 ∧ (∀ l, 0 ≤ q1 l) ∧
      ∑ l, q1 l = 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      (1 - v) * (Real.exp (entropy q0) - bound q0) + v * (Real.exp (entropy q1) - bound q1)
        < Real.exp (entropy p) - bound p := by
  have hij : i ≠ j := by
    intro h
    exact hne (by rw [h])
  have hc0 : 0 < p i + p j := by linarith
  have hc1 : p i + p j ≤ 1 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset (Fin n)))
      (fun l _ _ => hp l)
    rw [Finset.sum_pair hij, hs] at h
    exact h
  have hq0 : ∀ l, 0 ≤ Function.update (Function.update p i (p i + p j)) j 0 l := by
    intro l
    rw [Function.update_apply, Function.update_apply]
    split_ifs
    · exact le_rfl
    · exact hc0.le
    · exact hp l
  have hq1 : ∀ l, 0 ≤ Function.update (Function.update p i ((p i + p j) / 2)) j ((p i + p j) / 2) l := by
    intro l
    rw [Function.update_apply, Function.update_apply]
    split_ifs
    · linarith
    · linarith
    · exact hp l
  have hs0 : ∑ l, Function.update (Function.update p i (p i + p j)) j 0 l = 1 := by
    have h := sum_upd2 (fun t => t) p hij (p i + p j) 0
    beta_reduce at h
    rw [h, hs]
    ring
  have hs1 : ∑ l, Function.update (Function.update p i ((p i + p j) / 2)) j ((p i + p j) / 2) l = 1 := by
    have h := sum_upd2 (fun t => t) p hij ((p i + p j) / 2) ((p i + p j) / 2)
    beta_reduce at h
    rw [h, hs]
    ring
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ, v = 4 * p i * p j / (p i + p j) ^ 2 := ⟨_, rfl⟩
  have hv0 : 0 ≤ v := by
    rw [hvdef]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hi.le) hj.le) (sq_nonneg _)
  have hv1 : v ≤ 1 := by
    rw [hvdef, div_le_one (pow_pos hc0 2)]
    nlinarith [sq_nonneg (p i - p j)]
  have hvc : v * (p i + p j) ^ 2 = 4 * p i * p j := by
    rw [hvdef]
    exact div_mul_cancel₀ _ (pow_pos hc0 2).ne'
  have hsc := pair_scalar hi hj hne hc1
  rw [← hvdef] at hsc
  obtain ⟨A, B, D, hbd⟩ := bound_pair p hij
  have hb0 := hbd (p i + p j) 0
  have hb1 := hbd ((p i + p j) / 2) ((p i + p j) / 2)
  have hbp := hbd (p i) (p j)
  rw [Function.update_eq_self, Function.update_eq_self] at hbp
  obtain ⟨H0, hH0⟩ : ∃ H0 : ℝ, H0 = entropy p + p i * Real.log (p i) + p j * Real.log (p j)
      - (p i + p j) * Real.log (p i + p j) := ⟨_, rfl⟩
  have x0 : Real.exp (entropy (Function.update (Function.update p i (p i + p j)) j 0))
      = Real.exp H0 := by
    rw [entropy_pair p hij (p i + p j) 0, hH0]
    congr 1
    ring
  have x1 : Real.exp (entropy (Function.update (Function.update p i ((p i + p j) / 2)) j
      ((p i + p j) / 2))) = Real.exp H0 * Real.exp ((p i + p j) * Real.log 2) := by
    rw [entropy_pair p hij ((p i + p j) / 2) ((p i + p j) / 2), ← Real.exp_add, hH0,
      Real.log_div hc0.ne' two_ne_zero]
    congr 1
    ring
  have xp : Real.exp (entropy p) = Real.exp H0 * Real.exp (-(p i * Real.log (p i))
      - p j * Real.log (p j) + (p i + p j) * Real.log (p i + p j)) := by
    rw [← Real.exp_add, hH0]
    congr 1
    ring
  have h2 := mul_lt_mul_of_pos_left hsc (Real.exp_pos H0)
  have hD : D * (v * (p i + p j) ^ 2) = D * (4 * p i * p j) := by rw [hvc]
  refine ⟨_, _, v, hq0, hs0, hq1, hs1, hv0, hv1, ?_⟩
  rw [x0, x1, xp, hb0, hb1, hbp]
  nlinarith [h2, hD]

theorem choose_rec (m k : ℕ) :
    (m.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (m.choose k : ℝ) * ((m : ℝ) - k) := by
  rcases le_or_gt k m with h | h
  · have h1 := Nat.choose_succ_right_eq m k
    have h2 : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := Nat.cast_sub h
    rw [← h2]
    exact_mod_cast h1
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem tele (m : ℕ) (x : ℝ) (hx : (m : ℝ) * x = 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (k.factorial : ℝ) * ((m.choose k : ℝ) * x ^ k)
      = m * (1 - ((N + 1).factorial : ℝ) * (m.choose (N + 1) : ℝ) * x ^ (N + 1)) := by
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    simp only [zero_add, Nat.factorial_one, Nat.choose_one_right, Nat.cast_one, pow_one, one_mul]
    rw [hx]
    ring
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ (N + 1), pow_succ x (N + 1)]
    have hrec := choose_rec m (N + 1)
    push_cast at hrec ⊢
    linear_combination ((m : ℝ) * ((N + 1).factorial : ℝ) * x ^ (N + 1) * x) * hrec
      + (((N + 1).factorial : ℝ) * (m.choose (N + 1) : ℝ) * x ^ (N + 1) * ((m : ℝ) - ((N : ℝ) + 1))) * hx

theorem esymm_uniform {n : ℕ} (p : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ)
    (h1 : ∀ l ∈ S, p l = x) (h0 : ∀ l, l ∉ S → p l = 0) (k : ℕ) :
    esymm p k = (S.card.choose k : ℝ) * x ^ k := by
  unfold esymm
  have hterm : ∀ s ∈ Finset.powersetCard k S, ∏ l ∈ s, p l = x ^ k := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    rw [Finset.prod_congr rfl (fun l hl => h1 l (hs.1 hl)), Finset.prod_const, hs.2]
  rw [← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ S)),
    Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  intro s hs hns
  rw [Finset.mem_powersetCard] at hs hns
  have hsub : ¬ s ⊆ S := fun h => hns ⟨h, hs.2⟩
  obtain ⟨l, hl, hlS⟩ := Finset.not_subset.mp hsub
  exact Finset.prod_eq_zero hl (h0 l hlS)

theorem gap_uniform {n : ℕ} (p : Fin n → ℝ) (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l = 1)
    (heq : ∀ i j, 0 < p i → 0 < p j → p i = p j) : bound p = Real.exp (entropy p) := by
  have hex : ∃ i, 0 < p i := by
    by_contra h
    have hz : ∀ l, p l = 0 := fun l => le_antisymm (not_lt.mp (fun hl => h ⟨l, hl⟩)) (hp l)
    rw [Finset.sum_congr rfl (fun l _ => hz l), Finset.sum_const_zero] at hs
    exact zero_ne_one hs
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), S = Finset.univ.filter (fun l => 0 < p l) := ⟨_, rfl⟩
  have hmemS : ∀ l, l ∈ S ↔ 0 < p l := by
    intro l
    rw [hS]
    simp
  have h1 : ∀ l ∈ S, p l = p i0 := fun l hl => heq l i0 ((hmemS l).mp hl) hi0
  have h0 : ∀ l, l ∉ S → p l = 0 :=
    fun l hl => le_antisymm (not_lt.mp (fun h => hl ((hmemS l).mpr h))) (hp l)
  have hsum : (S.card : ℝ) * p i0 = 1 := by
    rw [← hs, ← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => h0 l hl),
      Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have hent : entropy p = -Real.log (p i0) := by
    unfold entropy
    have hz : ∀ l ∈ (Finset.univ : Finset (Fin n)), l ∉ S → p l * Real.log (p l) = 0 := by
      intro l _ hl
      rw [h0 l hl, zero_mul]
    have hc : ∀ l ∈ S, p l * Real.log (p l) = p i0 * Real.log (p i0) := by
      intro l hl
      rw [h1 l hl]
    rw [← Finset.sum_subset (Finset.subset_univ S) hz, Finset.sum_congr rfl hc, Finset.sum_const,
      nsmul_eq_mul, ← mul_assoc, hsum, one_mul]
  have hexp : Real.exp (entropy p) = S.card := by
    rw [hent, Real.exp_neg, Real.exp_log hi0]
    exact (eq_inv_of_mul_eq_one_left hsum).symm
  have hlt : S.card < n + 1 := by
    have h := Finset.card_le_univ S
    rw [Fintype.card_fin] at h
    omega
  rw [hexp]
  unfold bound
  simp only [esymm_uniform p S (p i0) h1 h0]
  rw [tele S.card (p i0) hsum n, Nat.choose_eq_zero_of_lt hlt]
  simp

theorem gap_nonneg {n : ℕ} (p : Fin n → ℝ) (hp : ∀ l, 0 ≤ p l) (hs : ∑ l, p l = 1) :
    bound p ≤ Real.exp (entropy p) := by
  have c1 : Continuous fun q : Fin n → ℝ => entropy q := by
    unfold entropy
    apply Continuous.neg
    apply continuous_finsetSum
    intro i _
    exact Real.continuous_mul_log.comp (continuous_apply i)
  have c2 : ∀ k : ℕ, Continuous fun q : Fin n → ℝ => esymm q k := by
    intro k
    unfold esymm
    apply continuous_finsetSum
    intro s _
    apply continuous_finsetProd
    intro i _
    exact continuous_apply i
  have c3 : Continuous fun q : Fin n → ℝ => bound q := by
    unfold bound
    apply continuous_finsetSum
    intro k _
    exact continuous_const.mul (c2 k)
  have hcont : Continuous fun q : Fin n → ℝ => Real.exp (entropy q) - bound q :=
    (Real.continuous_exp.comp c1).sub c3
  have hmem : p ∈ stdSimplex ℝ (Fin n) := ⟨hp, hs⟩
  obtain ⟨m, hm, hmin⟩ := (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn ⟨p, hmem⟩ hcont.continuousOn
  have hmin' : ∀ q : Fin n → ℝ, (∀ l, 0 ≤ q l) → ∑ l, q l = 1 →
      Real.exp (entropy m) - bound m ≤ Real.exp (entropy q) - bound q :=
    fun q h1 h2 => isMinOn_iff.mp hmin q ⟨h1, h2⟩
  have heq : ∀ i j, 0 < m i → 0 < m j → m i = m j := by
    intro i j hi hj
    by_contra hne
    obtain ⟨q0, q1, v, h0, s0, h1, s1, hv0, hv1, hlt⟩ := gap_pair m hm.1 hm.2 hi hj hne
    have a0 := mul_le_mul_of_nonneg_left (hmin' q0 h0 s0) (sub_nonneg.mpr hv1)
    have a1 := mul_le_mul_of_nonneg_left (hmin' q1 h1 s1) hv0
    nlinarith [a0, a1]
  have hm0 := gap_uniform m hm.1 hm.2 heq
  have hfin := hmin' p hp hs
  linarith

theorem main' : 
    ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    bound p ≤ Real.exp (entropy p) ∧
      (bound p = Real.exp (entropy p) ↔ ∀ i j, 0 < p i → 0 < p j → p i = p j)
    := by
  intro n p hp hs
  have hle := gap_nonneg p hp hs
  refine ⟨hle, ?_, gap_uniform p hp hs⟩
  intro heq i j hi hj
  by_contra hne
  obtain ⟨q0, q1, v, h0, s0, h1, s1, hv0, hv1, hlt⟩ := gap_pair p hp hs hi hj hne
  have a0 := mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr (gap_nonneg q0 h0 s0))
  have a1 := mul_nonneg hv0 (sub_nonneg.mpr (gap_nonneg q1 h1 s1))
  rw [heq] at hlt
  linarith

end OMA.MSE5149777EXPONENTIALENTROPY

theorem OMA.solution : type_of% @OMA.S_mse_5149777_exponential_entropy.main := by
  exact OMA.MSE5149777EXPONENTIALENTROPY.main'
