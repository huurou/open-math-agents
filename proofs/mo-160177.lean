import OMAStatements.S_mo_160177

open OMA.S_mo_160177

namespace OMA.P160177

variable {n : ℕ}

/-- v followed by 0 -/
def up (v : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) v 0

/-- 0 followed by v -/
def dn (v : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.cons (α := fun _ => ℤ) 0 v

/-- the differences of v -/
def del (v : Fin n → ℤ) (k : Fin (n + 1)) : ℤ := up v k - dn v k

theorem up_cast (v : Fin n → ℤ) (k : Fin n) : up v k.castSucc = v k := Fin.snoc_castSucc (α := fun _ => ℤ) _ _ _

theorem up_last (v : Fin n → ℤ) : up v (Fin.last n) = 0 := Fin.snoc_last (α := fun _ => ℤ) _ _

theorem dn_succ (v : Fin n → ℤ) (k : Fin n) : dn v k.succ = v k := Fin.cons_succ (α := fun _ => ℤ) _ _ _

theorem dn_zero (v : Fin n → ℤ) : dn v 0 = 0 := Fin.cons_zero (α := fun _ => ℤ) _ _

theorem up_val (v : Fin n → ℤ) (k : Fin (n + 1)) : up v k = if h : k.val < n then v ⟨k.val, h⟩ else 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [up_last, dif_neg (by simp)]
  · rw [up_cast, dif_pos (by simp)]
    rfl

theorem dn_val (v : Fin n → ℤ) (k : Fin (n + 1)) :
    dn v k = if h : 0 < k.val then v ⟨k.val - 1, by omega⟩ else 0 := by
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [dn_zero, dif_neg (by simp)]
  · rw [dn_succ, dif_pos (by simp)]
    rfl

theorem nb (v : Fin n → ℤ) (i : Fin n) : ∑ j : Fin n, (if i.val + 1 = j.val then v j else 0) = up v i.succ := by
  rw [up_val]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.succ.val, h⟩ : Fin n)]
    · rw [if_pos (by simp)]
    · intro j _ hj
      rw [if_neg]
      intro h1
      exact hj (Fin.ext (by simp [← h1]))
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  · refine Finset.sum_eq_zero fun j _ => if_neg ?_
    intro h1
    have := j.isLt
    simp at h
    omega

theorem inter_eq (v : Fin n → ℤ) : inter v v = 2 * (∑ i, v i * up v i.succ) - 2 * ∑ i, v i * v i := by
  have h1 : ∀ i j : Fin n, v i * v j * (if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) =
      (if i = j then -2 * (v i * v j) else 0) + v i * (if i.val + 1 = j.val then v j else 0) +
        v j * (if j.val + 1 = i.val then v i else 0) := by
    intro i j
    by_cases h : i = j
    · subst h
      simp
      ring
    · have h' : i.val ≠ j.val := fun h1 => h (Fin.ext h1)
      rw [if_neg h, if_neg h]
      by_cases h2 : i.val + 1 = j.val
      · rw [if_pos (Or.inl h2), if_pos h2, if_neg (by omega)]
        ring
      · by_cases h3 : j.val + 1 = i.val
        · rw [if_pos (Or.inr h3), if_neg h2, if_pos h3]
          ring
        · rw [if_neg (by omega), if_neg h2, if_neg h3]
          ring
  unfold inter
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, v i * (if i.val + 1 = j.val then v j else 0) = ∑ i, v i * up v i.succ :=
    Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, nb]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, v j * (if j.val + 1 = i.val then v i else 0) = ∑ i, v i * up v i.succ := by
    rw [Finset.sum_comm]
    exact h2
  have h4 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then -2 * (v i * v j) else 0) = -2 * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  rw [h2, h3, h4]
  ring

theorem inter_del (v : Fin n → ℤ) : inter v v = -∑ k, del v k * del v k := by
  have h1 : ∀ k, del v k * del v k = up v k * up v k + dn v k * dn v k - 2 * (dn v k * up v k) := fun k => by
    unfold del
    ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Fin.sum_univ_castSucc (fun k => up v k * up v k), Fin.sum_univ_succ (fun k => dn v k * dn v k),
    Fin.sum_univ_succ (fun k => dn v k * up v k), inter_eq]
  simp only [up_cast, up_last, dn_succ, dn_zero]
  ring

theorem sum_del (v : Fin n → ℤ) : ∑ k, del v k = 0 := by
  unfold del
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun k => dn v k)]
  simp only [up_cast, up_last, dn_succ, dn_zero]
  ring

theorem del_inj {v w : Fin n → ℤ} (h : del v = del w) : v = w := by
  have h1 : ∀ k : ℕ, ∀ hk : k < n, v ⟨k, hk⟩ = w ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h2 := congrFun h ⟨0, by omega⟩
      unfold del at h2
      rw [up_val, up_val, dn_val, dn_val] at h2
      simpa [hk] using h2
    | succ k ih =>
      intro hk
      have h2 := congrFun h ⟨k + 1, by omega⟩
      have h3 := ih (by omega)
      unfold del at h2
      rw [up_val, up_val, dn_val, dn_val] at h2
      simp [hk] at h2
      linarith
  funext k
  exact h1 k.val k.isLt

theorem del_chain (i j k : Fin (n + 1)) :
    del (chain i j) k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  unfold del
  rw [up_val, dn_val]
  unfold chain
  simp only [Fin.ext_iff]
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  split_ifs <;> omega

theorem two (f : Fin (n + 1) → ℤ) (h0 : ∑ k, f k = 0) (h2 : ∑ k, f k * f k = 2) :
    ∃ i j, i ≠ j ∧ ∀ k, f k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  have hi : ∃ i, 0 < f i := by
    by_contra h
    push Not at h
    have h3 : ∀ k, f k = 0 := fun k => (Finset.sum_eq_zero_iff_of_nonpos fun k _ => h k).1 h0 k (Finset.mem_univ k)
    simp [h3] at h2
  have hj : ∃ j, f j < 0 := by
    by_contra h
    push Not at h
    have h3 : ∀ k, f k = 0 := fun k => (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h k).1 h0 k (Finset.mem_univ k)
    simp [h3] at h2
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  have hij : i ≠ j := by
    rintro rfl
    omega
  have h4 := Finset.add_sum_erase Finset.univ (fun k => f k * f k) (Finset.mem_univ i)
  have h5 := Finset.add_sum_erase (Finset.univ.erase i) (fun k => f k * f k)
    (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
  have h6 : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, f k * f k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have a1 : 1 ≤ f i * f i := by nlinarith
  have a2 : 1 ≤ f j * f j := by nlinarith
  have a3 : f i * f i = 1 := by linarith
  have a4 : f j * f j = 1 := by linarith
  have a5 : ∑ k ∈ (Finset.univ.erase i).erase j, f k * f k = 0 := by linarith
  have a6 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (f k)).1 a5
  refine ⟨i, j, hij, fun k => ?_⟩
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, if_neg hij]
    nlinarith
  · by_cases hkj : k = j
    · subst hkj
      rw [if_neg hki, if_pos rfl]
      nlinarith
    · rw [if_neg hki, if_neg hkj]
      have := a6 k (Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩⟩)
      simpa using this

theorem roots (v : Fin n → ℤ) : inter v v = -2 ↔ ∃ i j, i ≠ j ∧ v = chain i j := by
  constructor
  · intro h
    rw [inter_del] at h
    obtain ⟨i, j, hij, h1⟩ := two (del v) (sum_del v) (by linarith)
    exact ⟨i, j, hij, del_inj (funext fun k => by rw [h1, del_chain])⟩
  · rintro ⟨i, j, hij, rfl⟩
    rw [inter_del]
    simp only [del_chain]
    have h1 : ∀ k : Fin (n + 1), ((if k = i then 1 else 0) - (if k = j then 1 else 0) : ℤ) *
        ((if k = i then 1 else 0) - (if k = j then 1 else 0)) = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      intro k
      by_cases h : k = i
      · subst h
        simp [hij]
      · by_cases h' : k = j
        · rw [if_neg h, if_pos h']
          ring
        · rw [if_neg h, if_neg h']
          ring
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib]
    simp

theorem neg_even (v : Fin n → ℤ) (hv : v ≠ 0) : inter v v < 0 ∧ Even (inter v v) := by
  constructor
  · rw [inter_del]
    have h1 : 0 ≤ ∑ k, del v k * del v k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
    rcases h1.lt_or_eq with h | h
    · linarith
    · exfalso
      apply hv
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (del v k)).1 h.symm
      apply del_inj
      funext k
      have h3 : del v k = 0 := by simpa using h2 k (Finset.mem_univ k)
      rw [h3]
      unfold del
      rw [up_val, dn_val]
      simp
  · rw [inter_eq, ← mul_sub]
    exact even_two_mul _

theorem count : {v : Fin n → ℤ | inter v v = -2}.ncard = n * (n + 1) := by
  have h1 : {v : Fin n → ℤ | inter v v = -2} =
      (fun p : Fin (n + 1) × Fin (n + 1) => chain p.1 p.2) '' ((Finset.univ : Finset (Fin (n + 1))).offDiag : Set _) := by
    ext v
    rw [Set.mem_setOf_eq, roots]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨(i, j), by simpa using hij, rfl⟩
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      exact ⟨i, j, by simpa using hij, rfl⟩
  rw [h1, Set.ncard_image_of_injOn, Set.ncard_coe_finset, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  · have : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := by ring
    omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    have hij : i ≠ j := by simpa using hij
    have hij' : i' ≠ j' := by simpa using hij'
    have h2 : ∀ k, del (chain i j) k = del (chain i' j') k := fun k => by
      have h3 : chain i j = chain i' j' := h
      rw [h3]
    simp only [del_chain] at h2
    have e1 := h2 i
    have e2 := h2 j
    rw [if_pos rfl, if_neg hij] at e1
    rw [if_pos rfl, if_neg hij.symm] at e2
    have e3 : i = i' := by
      by_contra hne
      rw [if_neg hne] at e1
      split_ifs at e1 <;> omega
    have e4 : j = j' := by
      by_contra hne
      rw [if_neg hne] at e2
      split_ifs at e2 <;> omega
    rw [e3, e4]

theorem sl_dim : Module.finrank ℂ (LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℂ) = n + n * (n + 1) := by
  have h1 : Module.finrank ℂ (LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℂ) =
      Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ)) := rfl
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ)
  have h3 : LinearMap.range (Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    refine ⟨Matrix.single 0 0 z, ?_⟩
    simp
  rw [h3, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at h2
  rw [h1]
  have : (n + 1) * (n + 1) = 1 + (n + n * (n + 1)) := by ring
  omega

theorem area_eq (a : Fin (n + 1) → ℝ) (v : Fin n → ℤ) : area a v = ∑ k, (del v k : ℝ) * a k := by
  unfold area del
  have h1 : ∀ k, ((up v k - dn v k : ℤ) : ℝ) * a k = (up v k : ℝ) * a k - (dn v k : ℝ) * a k := fun k => by
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun k => (dn v k : ℝ) * a k)]
  simp only [up_cast, up_last, dn_succ, dn_zero, Int.cast_zero, zero_mul, add_zero, zero_add]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem area_chain (a : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : area a (chain i j) = a i - a j := by
  rw [area_eq]
  simp only [del_chain]
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp

theorem massive (a : Fin (n + 1) → ℝ) (ha : ∀ k : Fin n, 0 < a k.castSucc - a k.succ) (v : Fin n → ℤ)
    (hv : inter v v = -2) : area a v ≠ 0 := by
  obtain ⟨i, j, hij, rfl⟩ := (roots v).1 hv
  rw [area_chain]
  have h1 : StrictAnti a := Fin.strictAnti_iff_succ_lt.2 fun k => sub_pos.1 (ha k)
  intro h
  exact hij (h1.injective (sub_eq_zero.1 h))

end OMA.P160177

theorem OMA.solution : type_of% @OMA.S_mo_160177.main := fun _ =>
  ⟨OMA.P160177.neg_even, OMA.P160177.roots, OMA.P160177.count, by rw [OMA.P160177.count, OMA.P160177.sl_dim],
    OMA.P160177.area_chain, OMA.P160177.massive⟩
