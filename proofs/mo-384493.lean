import OMAStatements.S_mo_384493
import Mathlib

open OMA.S_mo_384493 Polynomial

namespace OMA.A384493

section reg
variable {S : Set Pt} {f g : Pt → ℂ}

theorem reg_congr (hf : IsRegular S f) (h : ∀ z ∈ S, g z = f z)
    (hS : ∀ z ∈ S, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → (s • z.1, t • z.2) ∈ S) : IsRegular S g := by
  obtain ⟨⟨A, B, h1⟩, h2⟩ := hf
  refine ⟨⟨A, B, fun z hz => ⟨(h1 z hz).1, by rw [h z hz, (h1 z hz).2]⟩⟩, fun z hz s t hs ht => ?_⟩
  rw [h _ (hS z hz s t hs ht), h z hz, h2 z hz s t hs ht]

theorem reg_const (c : ℂ) : IsRegular S fun _ => c :=
  ⟨⟨MvPolynomial.C c, 1, fun z _ => by simp⟩, fun _ _ _ _ _ _ => rfl⟩

theorem reg_add (hf : IsRegular S f) (hg : IsRegular S g) : IsRegular S fun z => f z + g z := by
  obtain ⟨⟨A, B, h1⟩, h2⟩ := hf
  obtain ⟨⟨A', B', h1'⟩, h2'⟩ := hg
  refine ⟨⟨A * B' + B * A', B * B', fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · obtain ⟨a, b⟩ := h1 z hz
    obtain ⟨a', b'⟩ := h1' z hz
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero a a', by rw [b, b', div_add_div _ _ a a']⟩
  · simp only [h2 z hz s t hs ht, h2' z hz s t hs ht]

theorem reg_mul (hf : IsRegular S f) (hg : IsRegular S g) : IsRegular S fun z => f z * g z := by
  obtain ⟨⟨A, B, h1⟩, h2⟩ := hf
  obtain ⟨⟨A', B', h1'⟩, h2'⟩ := hg
  refine ⟨⟨A * A', B * B', fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · obtain ⟨a, b⟩ := h1 z hz
    obtain ⟨a', b'⟩ := h1' z hz
    simp only [map_mul]
    exact ⟨mul_ne_zero a a', by rw [b, b', div_mul_div_comm]⟩
  · simp only [h2 z hz s t hs ht, h2' z hz s t hs ht]

theorem reg_neg (hf : IsRegular S f) : IsRegular S fun z => -f z := by
  have := reg_mul (reg_const (S := S) (-1)) hf
  simpa only [neg_one_mul] using this

theorem reg_inv (hf : IsRegular S f) (h0 : ∀ z ∈ S, f z ≠ 0) : IsRegular S fun z => (f z)⁻¹ := by
  obtain ⟨⟨A, B, h1⟩, h2⟩ := hf
  refine ⟨⟨B, A, fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · obtain ⟨a, b⟩ := h1 z hz
    refine ⟨fun hc => h0 z hz (by rw [b, hc, zero_div]), ?_⟩
    simp only [b, inv_div]
  · simp only [h2 z hz s t hs ht]

theorem reg_pow (hf : IsRegular S f) (m : ℕ) : IsRegular S fun z => f z ^ m := by
  induction m with
  | zero => simpa only [pow_zero] using reg_const (S := S) 1
  | succ m ih => simpa only [pow_succ] using reg_mul ih hf

theorem reg_zpow (hf : IsRegular S f) (h0 : ∀ z ∈ S, f z ≠ 0) (a : ℤ) :
    IsRegular S fun z => f z ^ a := by
  rcases a with m | m
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using reg_pow hf m
  · simpa only [zpow_negSucc] using reg_inv (reg_pow hf (m + 1)) fun z hz => pow_ne_zero _ (h0 z hz)

theorem reg_eval (hf : IsRegular S f) (p : ℂ[X]) : IsRegular S fun z => p.eval (f z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using reg_add hp hq
  | monomial m c => simpa only [eval_monomial] using reg_mul (reg_const c) (reg_pow hf m)

theorem reg_ax (h : ∀ z ∈ S, z.1 0 ≠ 0) : IsRegular S ax := by
  refine ⟨⟨MvPolynomial.X (Sum.inl 1), MvPolynomial.X (Sum.inl 0), fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · simpa [ax] using h z hz
  · simp only [ax, Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hs

theorem reg_y (i j : Fin 2) (h : ∀ z ∈ S, z.2 i ≠ 0) : IsRegular S fun z => z.2 j / z.2 i := by
  refine ⟨⟨MvPolynomial.X (Sum.inr j), MvPolynomial.X (Sum.inr i), fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · simpa using h z hz
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ ht

theorem reg_line (c : ℂ) (h : ∀ z ∈ S, z.1 1 - c * z.1 0 ≠ 0) :
    IsRegular S fun z => z.1 0 / (z.1 1 - c * z.1 0) := by
  refine ⟨⟨MvPolynomial.X (Sum.inl 0), MvPolynomial.X (Sum.inl 1) - MvPolynomial.C c * MvPolynomial.X (Sum.inl 0),
    fun z hz => ?_⟩, fun z hz s t hs ht => ?_⟩
  · simpa using h z hz
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show s * z.1 1 - c * (s * z.1 0) = s * (z.1 1 - c * z.1 0) by ring]
    exact mul_div_mul_left _ _ hs
end reg

variable {N : ℕ} (D : Data N)

theorem P_eval (x : ℂ) : D.P.eval x = ∏ i, (x - D.p i) := by
  simp [Data.P, eval_prod]

theorem dP_ne (i : Fin (N + 1)) : D.P.derivative.eval (D.p i) ≠ 0 := by
  have hs : D.P.Separable := by
    rw [Data.P]
    exact separable_prod_X_sub_C_iff.2 D.p_inj
  obtain ⟨a, b, h⟩ := hs
  have h1 := congrArg (eval (D.p i)) h
  have h2 : D.P.eval (D.p i) = 0 := by
    rw [P_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  rw [eval_add, eval_mul, eval_mul, h2, mul_zero, zero_add, eval_one] at h1
  intro h3
  rw [h3, mul_zero] at h1
  exact zero_ne_one h1

theorem u_eval (i : Fin (N + 1)) : D.u.eval (D.p i) = (D.P.derivative.eval (D.p i) * D.rho i)⁻¹ :=
  Lagrange.eval_interpolate_at_node _ D.p_inj.injOn (Finset.mem_univ i)

theorem r_eval (i : Fin (N + 1)) : D.r.eval (D.p i) = D.u.eval (D.p i) * D.q i :=
  Lagrange.eval_interpolate_at_node _ D.p_inj.injOn (Finset.mem_univ i)

theorem u_ne (i : Fin (N + 1)) : D.u.eval (D.p i) ≠ 0 := by
  rw [u_eval]
  exact inv_ne_zero (mul_ne_zero (dP_ne D i) (D.rho_ne i))

theorem mem0 {i : Fin 2} {z : Pt} : z ∈ D.chart (0, i) ↔ z.1 0 ≠ 0 ∧ z.2 i ≠ 0 := by
  constructor
  · rintro ⟨_, h2, h3⟩
    exact ⟨by simpa using h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 (by rw [h]; rfl), h2, by simpa using h1⟩

theorem mem1 {i : Fin 2} {z : Pt} : z ∈ D.chart (1, i) ↔
    (∀ j, z.1 1 - D.p j * z.1 0 ≠ 0) ∧ z.2 i ≠ 0 := by
  constructor
  · rintro ⟨_, h2, h3⟩
    exact ⟨by simpa using h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h => h1 0 (by rw [h]; simp), h2, by simpa using h1⟩

theorem P_ne {i j : Fin 2} {z : Pt} (h0 : z ∈ D.chart (0, i)) (h1 : z ∈ D.chart (1, j)) :
    D.P.eval (ax z) ≠ 0 := by
  rw [mem0] at h0
  rw [mem1] at h1
  rw [P_eval, Finset.prod_ne_zero_iff]
  intro l _ hl
  apply h1.1 l
  rw [ax, sub_eq_zero, div_eq_iff h0.1] at hl
  rw [hl, sub_self]

theorem tw_ne (a : ℤ) {i j : Fin 2} {z : Pt} (h0 : z ∈ D.chart (0, i)) (h1 : z ∈ D.chart (1, j)) :
    D.tw a z ≠ 0 := by
  rw [mem0] at h0
  rw [mem1] at h1
  exact zpow_ne_zero _ (div_ne_zero h0.1 (h1.1 0))

theorem smul_mem (al : Fin 2 × Fin 2) (z : Pt) (hz : z ∈ D.chart al) (s t : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) :
    (s • z.1, t • z.2) ∈ D.chart al := by
  obtain ⟨i, j⟩ := al
  fin_cases i
  · obtain ⟨h1, h2⟩ := (mem0 D).1 hz
    exact (mem0 D).2 ⟨mul_ne_zero hs h1, mul_ne_zero ht h2⟩
  · obtain ⟨h1, h2⟩ := (mem1 D).1 hz
    refine (mem1 D).2 ⟨fun l => ?_, mul_ne_zero ht h2⟩
    show s * z.1 1 - D.p l * (s * z.1 0) ≠ 0
    rw [show s * z.1 1 - D.p l * (s * z.1 0) = s * (z.1 1 - D.p l * z.1 0) by ring]
    exact mul_ne_zero hs (h1 l)

theorem cover (z : Pt) (h1 : z.1 ≠ 0) (h2 : z.2 ≠ 0) : ∃ al, z ∈ D.chart al := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h2
  by_cases h : z.1 0 = 0
  · refine ⟨(1, i), (mem1 D).2 ⟨fun j => ?_, hi⟩⟩
    rw [h, mul_zero, sub_zero]
    intro h3
    apply h1
    funext l
    fin_cases l
    · exact h
    · exact h3
  · exact ⟨(0, i), (mem0 D).2 ⟨h, hi⟩⟩

/-! ### The four shapes of the transition matrices -/

theorem t_same (a : ℤ) (c i j : Fin 2) (z : Pt) :
    D.trans a (c, i) (c, j) z = !![1, 0; 0, z.2 j / z.2 i] := by
  simp [Data.trans]

theorem t_10 (a : ℤ) (i j : Fin 2) (z : Pt) : D.trans a (1, i) (0, j) z =
    !![(D.P.eval (ax z))⁻¹, 0;
       -(D.tw a z * (z.2 j / z.2 i) * D.sig j z), D.tw a z * (z.2 j / z.2 i) * D.P.eval (ax z)] := by
  simp [Data.trans]

theorem t_01 (a : ℤ) (i j : Fin 2) (z : Pt) : D.trans a (0, i) (1, j) z =
    !![D.P.eval (ax z), 0;
       D.sig i z, (D.tw a z)⁻¹ * (z.2 j / z.2 i) * (D.P.eval (ax z))⁻¹] := by
  simp [Data.trans]

theorem cocycle (a : ℤ) (al be ga : Fin 2 × Fin 2) (z : Pt) (h1 : z ∈ D.chart al)
    (h2 : z ∈ D.chart be) (h3 : z ∈ D.chart ga) :
    D.trans a al be z * D.trans a be ga z = D.trans a al ga z := by
  obtain ⟨i, i'⟩ := al
  obtain ⟨j, j'⟩ := be
  obtain ⟨l, l'⟩ := ga
  have y1 : z.2 i' ≠ 0 := h1.2.1
  have y2 : z.2 j' ≠ 0 := h2.2.1
  have y3 : z.2 l' ≠ 0 := h3.2.1
  have key : ∀ {s t : Fin 2}, z ∈ D.chart (0, s) → z ∈ D.chart (1, t) →
      D.P.eval (ax z) ≠ 0 ∧ D.tw a z ≠ 0 := fun h h' => ⟨P_ne D h h', tw_ne D a h h'⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h1 h2 h3 ⊢ <;>
    first
      | (rw [t_same, t_same, t_same]
         ext r c
         fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp)
      | (have hh : D.P.eval (ax z) ≠ 0 ∧ D.tw a z ≠ 0 := by
           first | exact key h1 h2 | exact key h2 h1 | exact key h1 h3 | exact key h3 h1
         obtain ⟨hP, hT⟩ := hh
         simp only [t_same, t_10, t_01, Data.sig]
         ext r c
         fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
           (try field_simp) <;> (try ring))

theorem det (a : ℤ) (al be : Fin 2 × Fin 2) (z : Pt) (h1 : z ∈ D.chart al) (h2 : z ∈ D.chart be) :
    (D.trans a al be z).det = D.lineTrans a al be z := by
  obtain ⟨i, i'⟩ := al
  obtain ⟨j, j'⟩ := be
  have y1 : z.2 i' ≠ 0 := h1.2.1
  have y2 : z.2 j' ≠ 0 := h2.2.1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h1 h2 ⊢
  · have hx := zpow_ne_zero a ((mem0 D).1 h1).1
    rw [t_same, Matrix.det_fin_two_of]
    simp only [Data.lineTrans, if_true]
    field_simp
    ring
  · have hx := zpow_ne_zero a ((mem0 D).1 h1).1
    have hx' := zpow_ne_zero a (((mem1 D).1 h2).1 0)
    have hP := P_ne D h1 h2
    rw [t_01, Matrix.det_fin_two_of]
    simp only [Data.lineTrans, Data.tw, if_true, one_ne_zero, if_false, div_zpow]
    field_simp
    try ring
  · have hx := zpow_ne_zero a ((mem0 D).1 h2).1
    have hx' := zpow_ne_zero a (((mem1 D).1 h1).1 0)
    have hP := P_ne D h2 h1
    rw [t_10, Matrix.det_fin_two_of]
    simp only [Data.lineTrans, Data.tw, if_true, one_ne_zero, if_false, div_zpow]
    field_simp
    try ring
  · have hx' := zpow_ne_zero a (((mem1 D).1 h1).1 0)
    rw [t_same, Matrix.det_fin_two_of]
    simp only [Data.lineTrans, one_ne_zero, if_false]
    field_simp
    ring

theorem glue (a : ℤ) (al be : Fin 2 × Fin 2) (z : Pt) (h1 : z ∈ D.chart al) (h2 : z ∈ D.chart be) :
    (D.trans a al be z).mulVec (D.sec be z) = D.sec al z := by
  obtain ⟨i, i'⟩ := al
  obtain ⟨j, j'⟩ := be
  have y1 : z.2 i' ≠ 0 := h1.2.1
  have y2 : z.2 j' ≠ 0 := h2.2.1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at h1 h2 ⊢
  · rw [t_same]
    funext r
    fin_cases r <;> simp [Data.sec, Data.sig, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
  · rw [t_01]
    funext r
    fin_cases r <;> simp [Data.sec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hP := P_ne D h2 h1
    rw [t_10]
    funext r
    fin_cases r <;> simp [Data.sec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP]
    ring
  · rw [t_same]
    funext r
    fin_cases r <;> simp [Data.sec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem reg_sig {S : Set Pt} (i : Fin 2) (h : ∀ z ∈ S, z.1 0 ≠ 0) (h' : ∀ z ∈ S, z.2 i ≠ 0) :
    IsRegular S (D.sig i) := by
  have h1 := reg_add (reg_mul (reg_eval (reg_ax h) D.u) (reg_y i 1 h'))
    (reg_neg (reg_mul (reg_eval (reg_ax h) D.r) (reg_y i 0 h')))
  have : D.sig i = fun z => D.u.eval (ax z) * (z.2 1 / z.2 i) + -(D.r.eval (ax z) * (z.2 0 / z.2 i)) := by
    funext z
    rw [Data.sig]
    ring
  rw [this]
  exact h1

theorem reg_tw {S : Set Pt} (a : ℤ) (h : ∀ z ∈ S, z.1 0 ≠ 0) (h' : ∀ z ∈ S, z.1 1 - D.p 0 * z.1 0 ≠ 0) :
    IsRegular S (D.tw a) :=
  reg_zpow (reg_line (D.p 0) h') (fun z hz => div_ne_zero (h z hz) (h' z hz)) a

theorem reg_trans (a : ℤ) (al be : Fin 2 × Fin 2) (r c : Fin 2) :
    IsRegular (D.chart al ∩ D.chart be) fun z => D.trans a al be z r c := by
  obtain ⟨i, i'⟩ := al
  obtain ⟨j, j'⟩ := be
  have hy : ∀ z ∈ D.chart (i, i') ∩ D.chart (j, j'), z.2 i' ≠ 0 := fun z hz => hz.1.2.1
  have hy' : ∀ z ∈ D.chart (i, i') ∩ D.chart (j, j'), z.2 j' ≠ 0 := fun z hz => hz.2.2.1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hy hy' ⊢
  · simp only [t_same]
    fin_cases r <;> fin_cases c <;> simp
    · exact reg_const 1
    · exact reg_const 0
    · exact reg_const 0
    · exact reg_y i' j' hy
  · have hx : ∀ z ∈ D.chart (0, i') ∩ D.chart (1, j'), z.1 0 ≠ 0 := fun z hz => ((mem0 D).1 hz.1).1
    have hl : ∀ z ∈ D.chart (0, i') ∩ D.chart (1, j'), z.1 1 - D.p 0 * z.1 0 ≠ 0 :=
      fun z hz => ((mem1 D).1 hz.2).1 0
    have hP : ∀ z ∈ D.chart (0, i') ∩ D.chart (1, j'), D.P.eval (ax z) ≠ 0 := fun z hz => P_ne D hz.1 hz.2
    have hT : ∀ z ∈ D.chart (0, i') ∩ D.chart (1, j'), D.tw a z ≠ 0 := fun z hz => tw_ne D a hz.1 hz.2
    simp only [t_01]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact reg_eval (reg_ax hx) D.P
    · exact reg_const 0
    · exact reg_sig D i' hx hy
    · exact reg_mul (reg_mul (reg_inv (reg_tw D a hx hl) hT) (reg_y i' j' hy))
        (reg_inv (reg_eval (reg_ax hx) D.P) hP)
  · have hx : ∀ z ∈ D.chart (1, i') ∩ D.chart (0, j'), z.1 0 ≠ 0 := fun z hz => ((mem0 D).1 hz.2).1
    have hl : ∀ z ∈ D.chart (1, i') ∩ D.chart (0, j'), z.1 1 - D.p 0 * z.1 0 ≠ 0 :=
      fun z hz => ((mem1 D).1 hz.1).1 0
    have hP : ∀ z ∈ D.chart (1, i') ∩ D.chart (0, j'), D.P.eval (ax z) ≠ 0 := fun z hz => P_ne D hz.2 hz.1
    simp only [t_10]
    fin_cases r <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact reg_inv (reg_eval (reg_ax hx) D.P) hP
    · exact reg_const 0
    · exact reg_neg (reg_mul (reg_mul (reg_tw D a hx hl) (reg_y i' j' hy)) (reg_sig D j' hx hy'))
    · exact reg_mul (reg_mul (reg_tw D a hx hl) (reg_y i' j' hy)) (reg_eval (reg_ax hx) D.P)
  · simp only [t_same]
    fin_cases r <;> fin_cases c <;> simp
    · exact reg_const 1
    · exact reg_const 0
    · exact reg_const 0
    · exact reg_y i' j' hy

theorem reg_sec (al : Fin 2 × Fin 2) (r : Fin 2) : IsRegular (D.chart al) fun z => D.sec al z r := by
  obtain ⟨i, i'⟩ := al
  fin_cases i
  · have hx : ∀ z ∈ D.chart (0, i'), z.1 0 ≠ 0 := fun z hz => ((mem0 D).1 hz).1
    have hy : ∀ z ∈ D.chart (0, i'), z.2 i' ≠ 0 := fun z hz => ((mem0 D).1 hz).2
    fin_cases r
    · exact reg_eval (reg_ax hx) D.P
    · exact reg_sig D i' hx hy
  · fin_cases r
    · exact reg_const 1
    · exact reg_const 0

theorem zeros (al : Fin 2 × Fin 2) (z : Pt) (hz : z ∈ D.chart al) : D.sec al z = 0 ↔
    ∃ i, z.1 1 = D.p i * z.1 0 ∧ z.2 1 = D.q i * z.2 0 := by
  obtain ⟨c, i'⟩ := al
  fin_cases c
  · obtain ⟨hx, hy⟩ := (mem0 D).1 hz
    have e : D.sec (0, i') z = 0 ↔ D.P.eval (ax z) = 0 ∧ D.sig i' z = 0 := by
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨h1, h2⟩
        funext r
        fin_cases r
        · exact h1
        · exact h2
    have hp : ∀ i, z.1 1 = D.p i * z.1 0 ↔ ax z = D.p i := fun i => by rw [ax, div_eq_iff hx]
    refine e.trans ?_
    simp only [hp]
    have hs : ∀ i, ax z = D.p i → (D.sig i' z = 0 ↔ z.2 1 = D.q i * z.2 0) := by
      intro i hi
      rw [Data.sig, div_eq_zero_iff, or_iff_left hy, hi, r_eval, mul_assoc, ← mul_sub, mul_eq_zero,
        or_iff_right (u_ne D i), sub_eq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      rw [P_eval, Finset.prod_eq_zero_iff] at h1
      obtain ⟨i, _, hi⟩ := h1
      exact ⟨i, sub_eq_zero.1 hi, (hs i (sub_eq_zero.1 hi)).1 h2⟩
    · rintro ⟨i, h1, h2⟩
      refine ⟨?_, (hs i h1).2 h2⟩
      rw [P_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.2 h1)
  · constructor
    · intro h
      exact absurd (congrFun h 0) one_ne_zero
    · rintro ⟨i, h, _⟩
      exact absurd (sub_eq_zero.2 h) (((mem1 D).1 hz).1 i)

theorem residues (i : Fin (N + 1)) : ∃ fx fy gx gy : ℂ,
      HasDerivAt (fun x => D.sec (0, 0) (![1, x], ![1, D.q i]) 0) fx (D.p i) ∧
      HasDerivAt (fun y => D.sec (0, 0) (![1, D.p i], ![1, y]) 0) fy (D.q i) ∧
      HasDerivAt (fun x => D.sec (0, 0) (![1, x], ![1, D.q i]) 1) gx (D.p i) ∧
      HasDerivAt (fun y => D.sec (0, 0) (![1, D.p i], ![1, y]) 1) gy (D.q i) ∧
      fx * gy - fy * gx ≠ 0 ∧ (fx * gy - fy * gx)⁻¹ = D.rho i := by
  have e0 : ∀ x y, D.sec (0, 0) (![1, x], ![1, y]) 0 = D.P.eval x := by
    intro x y
    simp [Data.sec, ax]
  have e1 : ∀ x y, D.sec (0, 0) (![1, x], ![1, y]) 1 = D.u.eval x * y - D.r.eval x := by
    intro x y
    simp [Data.sec, ax, Data.sig]
  have hj : D.P.derivative.eval (D.p i) * D.u.eval (D.p i) = (D.rho i)⁻¹ := by
    rw [u_eval, mul_inv, ← mul_assoc, mul_inv_cancel₀ (dP_ne D i), one_mul]
  refine ⟨D.P.derivative.eval (D.p i), 0, D.u.derivative.eval (D.p i) * D.q i - D.r.derivative.eval (D.p i),
    D.u.eval (D.p i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e0]
    exact D.P.hasDerivAt _
  · simp only [e0]
    exact hasDerivAt_const _ _
  · simp only [e1]
    exact ((D.u.hasDerivAt _).mul_const _).sub (D.r.hasDerivAt _)
  · simp only [e1]
    have := ((hasDerivAt_id (D.q i)).const_mul (D.u.eval (D.p i))).sub_const (D.r.eval (D.p i))
    simpa using this
  · rw [zero_mul, sub_zero, hj]
    exact inv_ne_zero (D.rho_ne i)
  · rw [zero_mul, sub_zero, hj, inv_inv]

theorem diag (a : ℤ) (al : Fin 2 × Fin 2) (z : Pt) (h : z ∈ D.chart al) : D.trans a al al z = 1 := by
  obtain ⟨i, i'⟩ := al
  have y1 : z.2 i' ≠ 0 := h.2.1
  rw [t_same, div_self y1, Matrix.one_fin_two]

end OMA.A384493

theorem OMA.solution : type_of% @OMA.S_mo_384493.main := fun _ D a =>
  ⟨OMA.A384493.cover D, OMA.A384493.reg_trans D a, OMA.A384493.diag D a, OMA.A384493.cocycle D a,
    OMA.A384493.det D a, OMA.A384493.reg_sec D, OMA.A384493.glue D a, OMA.A384493.zeros D,
    OMA.A384493.residues D⟩
