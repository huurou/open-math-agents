import OMAStatements.S_mo_515373

namespace OMA.P_mo_515373

open OMA.S_mo_515373 Complex Topology

lemma perm_sum (z : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) : (z ∘ σ) 0 + (z ∘ σ) 1 + (z ∘ σ) 2 = z 0 + z 1 + z 2 := by
  have := Equiv.sum_comp σ z
  simpa [Fin.sum_univ_three] using this

lemma perm_prod (z : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) : (z ∘ σ) 0 * (z ∘ σ) 1 * (z ∘ σ) 2 = z 0 * z 1 * z 2 := by
  have := Equiv.prod_comp σ z
  simpa [Fin.prod_univ_three] using this

lemma perm_sq (z : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) :
    (z ∘ σ) 0 ^ 2 + (z ∘ σ) 1 ^ 2 + (z ∘ σ) 2 ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  have := Equiv.sum_comp σ (fun i => z i ^ 2)
  simpa [Fin.sum_univ_three] using this

abbrev e2 (z : Fin 3 → ℂ) : ℂ := z 0 * z 1 + z 0 * z 2 + z 1 * z 2
abbrev e3 (z : Fin 3 → ℂ) : ℂ := -(z 0 * z 1 * z 2)

lemma perm_e2 (z : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) : e2 (z ∘ σ) = e2 z := by
  have h1 := perm_sum z σ
  have h2 := perm_sq z σ
  have h3 : (2 : ℂ) * e2 (z ∘ σ) = 2 * e2 z := by
    have a : 2 * e2 (z ∘ σ) = ((z ∘ σ) 0 + (z ∘ σ) 1 + (z ∘ σ) 2) ^ 2 - ((z ∘ σ) 0 ^ 2 + (z ∘ σ) 1 ^ 2 + (z ∘ σ) 2 ^ 2) := by
      unfold e2; ring
    rw [a, h1, h2]; unfold e2; ring
  exact mul_left_cancel₀ two_ne_zero h3

lemma perm_e3 (z : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) : e3 (z ∘ σ) = e3 z := by
  unfold e3; rw [perm_prod]

lemma cas_def (z : Fin 3 → ℂ) : casimirs z = ((e2 z).re, (e3 z).re) := rfl

lemma perm_cas (z : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) : casimirs (z ∘ σ) = casimirs z := by
  rw [cas_def, cas_def, perm_e2, perm_e3]

/-- The Casimirs of a pair parameter. -/
lemma pair_cas {s x : ℝ} {z : Fin 3 → ℂ} {σ : Equiv.Perm (Fin 3)} (h : z ∘ σ = ![x + s * I, x - s * I, -2 * x]) :
    z 0 + z 1 + z 2 = 0 ∧ e2 z = ((s ^ 2 - 3 * x ^ 2 : ℝ) : ℂ) ∧ e3 z = ((2 * x * (x ^ 2 + s ^ 2) : ℝ) : ℂ) := by
  have hI : I ^ 2 = -1 := I_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [← perm_sum z σ, h]; simp; ring
  · rw [← perm_e2 z σ, h]; simp [e2]; linear_combination (-(s : ℂ) ^ 2) * hI
  · rw [← perm_e3 z σ, h]; simp [e3]; linear_combination (-2 * (x : ℂ) * s ^ 2) * hI

lemma trivial_cas {z : Fin 3 → ℂ} (h : IsTrivial z) :
    z 0 + z 1 + z 2 = 0 ∧ e2 z = ((1 : ℝ) : ℂ) ∧ e3 z = ((0 : ℝ) : ℂ) := by
  obtain ⟨σ, h⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← perm_sum z σ, h]; simp
  · rw [← perm_e2 z σ, h]; simp [e2]
  · rw [← perm_e3 z σ, h]; simp [e3]

lemma tempered_cas {z : Fin 3 → ℂ} (h : IsTempered z) :
    ∃ a b : ℝ, z 0 = a ∧ z 1 = b ∧ z 2 = ((-a - b : ℝ) : ℂ) ∧
      e2 z = ((-(a ^ 2 + a * b + b ^ 2) : ℝ) : ℂ) ∧ e3 z = ((a * b * (a + b) : ℝ) : ℂ) := by
  have h0 : z 0 = ((z 0).re : ℂ) := Complex.ext rfl (by simp [h.2 0])
  have h1 : z 1 = ((z 1).re : ℂ) := Complex.ext rfl (by simp [h.2 1])
  have h2 : z 2 = ((-(z 0).re - (z 1).re : ℝ) : ℂ) := by
    push_cast; rw [← h0, ← h1]; linear_combination h.1
  refine ⟨(z 0).re, (z 1).re, h0, h1, h2, ?_, ?_⟩
  · generalize (z 0).re = a at *
    generalize (z 1).re = b at *
    unfold e2; rw [h0, h1, h2]; push_cast; ring
  · generalize (z 0).re = a at *
    generalize (z 1).re = b at *
    unfold e3; rw [h0, h1, h2]; push_cast; ring

lemma params_real {z : Fin 3 → ℂ} (h : z ∈ Params) :
    z 0 + z 1 + z 2 = 0 ∧ e2 z = ((casimirs z).1 : ℂ) ∧ e3 z = ((casimirs z).2 : ℂ) := by
  have key : ∀ p q : ℝ, z 0 + z 1 + z 2 = 0 → e2 z = (p : ℂ) → e3 z = (q : ℂ) →
      z 0 + z 1 + z 2 = 0 ∧ e2 z = ((casimirs z).1 : ℂ) ∧ e3 z = ((casimirs z).2 : ℂ) := by
    intro p q h0 h1 h2
    refine ⟨h0, ?_, ?_⟩
    · rw [cas_def]; simp only [h1, ofReal_re]
    · rw [cas_def]; simp only [h2, ofReal_re]
  rcases h with h | ⟨s, _, _, x, σ, h⟩ | ⟨x, σ, h⟩ | h
  · obtain ⟨a, b, _, _, _, h1, h2⟩ := tempered_cas h
    exact key _ _ h.1 h1 h2
  · obtain ⟨h0, h1, h2⟩ := pair_cas h; exact key _ _ h0 h1 h2
  · obtain ⟨h0, h1, h2⟩ := pair_cas h; exact key _ _ h0 h1 h2
  · obtain ⟨h0, h1, h2⟩ := trivial_cas h; exact key _ _ h0 h1 h2

/-- A triple with sum zero and real Casimirs is real or of the form x + i s, x - i s, - 2 x. -/
lemma real_or_pair {z : Fin 3 → ℂ} {p q : ℝ} (h0 : z 0 + z 1 + z 2 = 0) (h2 : e2 z = p) (h3 : e3 z = q) :
    IsTempered z ∨ ∃ s : ℝ, 0 < s ∧ IsPair s z := by
  by_cases hr : ∀ j, (z j).im = 0
  · exact Or.inl ⟨h0, hr⟩
  right
  push Not at hr
  obtain ⟨i, hi⟩ := hr
  have cubic : ∀ w : ℂ, (w - z 0) * (w - z 1) * (w - z 2) = w ^ 3 + p * w + q := by
    intro w; rw [← h2, ← h3]; unfold e2 e3; linear_combination (-w ^ 2) * h0
  have root : z i ^ 3 + p * z i + q = 0 := by
    rw [← cubic]; fin_cases i <;> simp
  have root' : (starRingEnd ℂ (z i)) ^ 3 + p * starRingEnd ℂ (z i) + q = 0 := by
    have := congrArg (starRingEnd ℂ) root
    simpa using this
  rw [← cubic] at root'
  have hj : ∃ j, z j = starRingEnd ℂ (z i) := by
    rcases mul_eq_zero.1 root' with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨0, (sub_eq_zero.1 h).symm⟩
      · exact ⟨1, (sub_eq_zero.1 h).symm⟩
    · exact ⟨2, (sub_eq_zero.1 h).symm⟩
  obtain ⟨j, hj⟩ := hj
  have hij : i ≠ j := by
    rintro rfl
    have := congrArg Complex.im hj
    simp at this; exact hi (by linarith)
  have pos : ∃ i j, i ≠ j ∧ 0 < (z i).im ∧ z j = starRingEnd ℂ (z i) := by
    rcases lt_or_gt_of_ne hi with h | h
    · refine ⟨j, i, hij.symm, ?_, ?_⟩
      · rw [hj]; simpa using h
      · rw [hj]; simp
    · exact ⟨i, j, hij, h, hj⟩
  clear hj hij hi root root' i j
  obtain ⟨i, j, hij, hi, hj⟩ := pos
  obtain ⟨σ, s0, s1⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
    clear hi hj; revert i j; decide
  refine ⟨(z i).im, hi, (z i).re, σ, ?_⟩
  have a0 : (z ∘ σ) 0 = (z i).re + (z i).im * I := by
    simp [s0, re_add_im]
  have a1 : (z ∘ σ) 1 = (z i).re - (z i).im * I := by
    simp only [Function.comp, s1, hj]
    apply Complex.ext <;> simp
  have a2 : (z ∘ σ) 2 = -2 * (z i).re := by
    have := perm_sum z σ
    rw [h0, a0, a1] at this
    linear_combination this
  funext k
  fin_cases k
  · simpa using a0
  · simpa using a1
  · simpa using a2

/-- The inequality in terms of the parameters x and s. -/
lemma ineq_id (s x : ℝ) : (1 - 4 * (s ^ 2 - 3 * x ^ 2)) * (1 - (s ^ 2 - 3 * x ^ 2)) ^ 2 - 27 * (2 * x * (x ^ 2 + s ^ 2)) ^ 2
    = (1 - 4 * s ^ 2) * ((1 + 9 * x ^ 2 - s ^ 2) ^ 2 + 36 * x ^ 2 * s ^ 2) := by ring

lemma disc_id (s x : ℝ) : 4 * (s ^ 2 - 3 * x ^ 2) ^ 3 + 27 * (2 * x * (x ^ 2 + s ^ 2)) ^ 2
    = 4 * s ^ 2 * (s ^ 2 + 9 * x ^ 2) ^ 2 := by ring

lemma pair_trivial {z : Fin 3 → ℂ} {σ : Equiv.Perm (Fin 3)} {x s : ℝ} (h : z ∘ σ = ![x + s * I, x - s * I, -2 * x])
    (hx : x = 0) (hs : s = 1) : IsTrivial z := by
  subst hx; subst hs
  exact ⟨σ, by rw [h]; simp⟩

/-- The strata in terms of the Casimirs. -/
lemma classify {z : Fin 3 → ℂ} (h0 : z 0 + z 1 + z 2 = 0) {p q : ℝ} (h2 : e2 z = p) (h3 : e3 z = q)
    (h : 27 * q ^ 2 ≤ (1 - 4 * p) * (1 - p) ^ 2) :
    (IsTempered z ∧ 4 * p ^ 3 + 27 * q ^ 2 ≤ 0) ∨
    (IsComplementary z ∧ 0 < 4 * p ^ 3 + 27 * q ^ 2 ∧ 27 * q ^ 2 < (1 - 4 * p) * (1 - p) ^ 2) ∨
    (IsDegenerate z ∧ p ≤ 1 / 4 ∧ 27 * q ^ 2 = (1 - 4 * p) * (1 - p) ^ 2) ∨
    (IsTrivial z ∧ p = 1 ∧ q = 0) := by
  rcases real_or_pair h0 h2 h3 with ht | ⟨s, hs, x, σ, hz⟩
  · left
    refine ⟨ht, ?_⟩
    obtain ⟨a, b, _, _, _, e, e'⟩ := tempered_cas ht
    have hp : p = -(a ^ 2 + a * b + b ^ 2) := by exact_mod_cast h2.symm.trans e
    have hq : q = a * b * (a + b) := by exact_mod_cast h3.symm.trans e'
    have : 4 * p ^ 3 + 27 * q ^ 2 = -((a - b) * (2 * a + b) * (a + 2 * b)) ^ 2 := by rw [hp, hq]; ring
    rw [this]; nlinarith [sq_nonneg ((a - b) * (2 * a + b) * (a + 2 * b))]
  · right
    obtain ⟨_, e, e'⟩ := pair_cas hz
    have hp : p = s ^ 2 - 3 * x ^ 2 := by exact_mod_cast h2.symm.trans e
    have hq : q = 2 * x * (x ^ 2 + s ^ 2) := by exact_mod_cast h3.symm.trans e'
    have i1 := ineq_id s x
    have i2 := disc_id s x
    rw [← hp, ← hq] at i1 i2
    have dpos : 0 < 4 * p ^ 3 + 27 * q ^ 2 := by rw [i2]; positivity
    rcases lt_trichotomy s (1 / 2) with hs' | hs' | hs'
    · left
      refine ⟨⟨s, hs, hs', x, σ, hz⟩, dpos, ?_⟩
      have a1 : 0 < 1 - 4 * s ^ 2 := by nlinarith
      have a2 : 0 < (1 + 9 * x ^ 2 - s ^ 2) ^ 2 + 36 * x ^ 2 * s ^ 2 := by
        have : 0 < 1 + 9 * x ^ 2 - s ^ 2 := by nlinarith [sq_nonneg x]
        positivity
      nlinarith [mul_pos a1 a2]
    · right; left
      subst hs'
      refine ⟨⟨x, σ, hz⟩, by rw [hp]; nlinarith [sq_nonneg x], ?_⟩
      have : (1 : ℝ) - 4 * (1 / 2) ^ 2 = 0 := by norm_num
      rw [this, zero_mul] at i1; linarith
    · right; right
      have a1 : 1 - 4 * s ^ 2 < 0 := by nlinarith
      have a2 : (1 + 9 * x ^ 2 - s ^ 2) ^ 2 + 36 * x ^ 2 * s ^ 2 = 0 := by
        have b : 0 ≤ (1 + 9 * x ^ 2 - s ^ 2) ^ 2 + 36 * x ^ 2 * s ^ 2 := by positivity
        by_contra hne
        have := mul_neg_of_neg_of_pos a1 (lt_of_le_of_ne b (Ne.symm hne))
        linarith
      have b1 : 36 * x ^ 2 * s ^ 2 = 0 := by nlinarith [sq_nonneg (1 + 9 * x ^ 2 - s ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg s)]
      have hx : x = 0 := by
        have : s ^ 2 ≠ 0 := by positivity
        have : x ^ 2 = 0 := by
          rcases mul_eq_zero.1 b1 with h | h
          · linarith
          · exact absurd h this
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      have hs1 : s = 1 := by
        rw [hx] at a2
        have : (1 - s ^ 2) ^ 2 = 0 := by nlinarith
        have : 1 - s ^ 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
        nlinarith
      exact ⟨pair_trivial hz hx hs1, by rw [hp, hx, hs1]; norm_num, by rw [hq, hx]; ring⟩

/-- On the parameters the inequality holds. -/
lemma params_ineq {z : Fin 3 → ℂ} (h : z ∈ Params) :
    27 * (casimirs z).2 ^ 2 ≤ (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2 := by
  have pr := params_real h
  have pair : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → IsPair s z →
      27 * (casimirs z).2 ^ 2 ≤ (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2 := by
    rintro s h0 h1 ⟨x, σ, hz⟩
    obtain ⟨_, e, e'⟩ := pair_cas hz
    have hp : (casimirs z).1 = s ^ 2 - 3 * x ^ 2 := by exact_mod_cast pr.2.1.symm.trans e
    have hq : (casimirs z).2 = 2 * x * (x ^ 2 + s ^ 2) := by exact_mod_cast pr.2.2.symm.trans e'
    have i1 := ineq_id s x
    rw [← hp, ← hq] at i1
    have a1 : 0 ≤ 1 - 4 * s ^ 2 := by nlinarith
    have : 0 ≤ (1 - 4 * s ^ 2) * ((1 + 9 * x ^ 2 - s ^ 2) ^ 2 + 36 * x ^ 2 * s ^ 2) := by positivity
    linarith
  rcases h with h | ⟨s, h0, h1, h⟩ | h | h
  · obtain ⟨a, b, _, _, _, e, e'⟩ := tempered_cas h
    have hp : (casimirs z).1 = -(a ^ 2 + a * b + b ^ 2) := by exact_mod_cast pr.2.1.symm.trans e
    have hq : (casimirs z).2 = a * b * (a + b) := by exact_mod_cast pr.2.2.symm.trans e'
    rw [hp, hq]
    have : (1 - 4 * -(a ^ 2 + a * b + b ^ 2)) * (1 - -(a ^ 2 + a * b + b ^ 2)) ^ 2 - 27 * (a * b * (a + b)) ^ 2
        = (1 + 3 * (a ^ 2 + a * b + b ^ 2)) ^ 2 + ((a - b) * (2 * a + b) * (a + 2 * b)) ^ 2 := by ring
    nlinarith [sq_nonneg (1 + 3 * (a ^ 2 + a * b + b ^ 2)), sq_nonneg ((a - b) * (2 * a + b) * (a + 2 * b))]
  · exact pair s h0 h1.le h
  · exact pair (1 / 2) (by norm_num) le_rfl h
  · obtain ⟨_, e, e'⟩ := trivial_cas h
    have hp : (casimirs z).1 = 1 := by exact_mod_cast pr.2.1.symm.trans e
    have hq : (casimirs z).2 = 0 := by exact_mod_cast pr.2.2.symm.trans e'
    rw [hp, hq]; norm_num

lemma mem_params_iff (z : Fin 3 → ℂ) : z ∈ Params ↔ z 0 + z 1 + z 2 = 0 ∧ e2 z = ((casimirs z).1 : ℂ) ∧ e3 z = ((casimirs z).2 : ℂ) ∧
    27 * (casimirs z).2 ^ 2 ≤ (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2 := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := params_real h
    exact ⟨a, b, c, params_ineq h⟩
  · rintro ⟨a, b, c, d⟩
    rcases classify a b c d with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))

lemma continuous_e2 : Continuous e2 := by unfold e2; fun_prop
lemma continuous_e3 : Continuous e3 := by unfold e3; fun_prop
lemma continuous_casimirs : Continuous casimirs := by unfold casimirs; fun_prop

lemma isClosed_params : IsClosed Params := by
  have h1 : Continuous fun z : Fin 3 → ℂ => (casimirs z).1 := continuous_fst.comp continuous_casimirs
  have h2 : Continuous fun z : Fin 3 → ℂ => (casimirs z).2 := continuous_snd.comp continuous_casimirs
  have : Params = {z : Fin 3 → ℂ | z 0 + z 1 + z 2 = 0} ∩ ({z | e2 z = ((casimirs z).1 : ℂ)} ∩ ({z | e3 z = ((casimirs z).2 : ℂ)} ∩
      {z | 27 * (casimirs z).2 ^ 2 ≤ (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2})) := by
    ext z; exact mem_params_iff z
  rw [this]
  refine (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq continuous_e2 (by fun_prop)).inter
    ((isClosed_eq continuous_e3 (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))

/-- The Casimirs separate the orbits of the Weyl group. -/
lemma casimirs_inj {z w : Fin 3 → ℂ} (hz : z ∈ Params) (hw : w ∈ Params) (h : casimirs z = casimirs w) :
    ∃ σ : Equiv.Perm (Fin 3), z = w ∘ σ := by
  obtain ⟨a, b, c⟩ := params_real hz
  obtain ⟨a', b', c'⟩ := params_real hw
  have e : e2 z = e2 w := by rw [b, b', h]
  have e' : e3 z = e3 w := by rw [c, c', h]
  have cubic : ∀ x : ℂ, (x - z 0) * (x - z 1) * (x - z 2) = (x - w 0) * (x - w 1) * (x - w 2) := by
    intro x
    unfold e2 at e; unfold e3 at e'
    linear_combination (-x ^ 2) * a + x ^ 2 * a' + x * e + e'
  have hj : ∃ j, z 0 = w j := by
    have := cubic (z 0)
    rw [sub_self, zero_mul, zero_mul] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact ⟨0, sub_eq_zero.1 h⟩
      · exact ⟨1, sub_eq_zero.1 h⟩
    · exact ⟨2, sub_eq_zero.1 h⟩
  obtain ⟨j, hj⟩ := hj
  have hτ : ∀ j : Fin 3, ∃ τ : Equiv.Perm (Fin 3), τ 0 = j := by decide
  obtain ⟨τ, rfl⟩ := hτ j
  have s1 := (perm_sum w τ).trans a'
  have s2 := e.trans (perm_e2 w τ).symm
  have hu : ∀ k, (w ∘ τ) k = w (τ k) := fun _ => rfl
  unfold e2 at s2
  rw [hu, hu, hu] at s1 s2
  have q : (z 1 - w (τ 1)) * (z 1 - w (τ 2)) = 0 := by
    linear_combination (z 0 + z 1) * a - (z 1 + w (τ 0)) * s1 - s2 - (z 1 + w (τ 0) + z 0) * hj
  rcases mul_eq_zero.1 q with q | q
  · refine ⟨τ, funext fun k => ?_⟩
    have q' := sub_eq_zero.1 q
    fin_cases k
    · exact hj
    · exact q'
    · show z 2 = w (τ 2); linear_combination a - s1 - hj - q'
  · refine ⟨(Equiv.swap 1 2).trans τ, funext fun k => ?_⟩
    have q' := sub_eq_zero.1 q
    fin_cases k
    · show z 0 = w (τ (Equiv.swap 1 2 0)); rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; exact hj
    · show z 1 = w (τ (Equiv.swap 1 2 1)); rw [Equiv.swap_apply_left]; exact q'
    · show z 2 = w (τ (Equiv.swap 1 2 2)); rw [Equiv.swap_apply_right]; linear_combination a - s1 - hj - q'

/-- A bound for the parameters in terms of the Casimirs. -/
lemma params_bound {z : Fin 3 → ℂ} (h : z ∈ Params) (j : Fin 3) : ‖z j‖ ^ 2 ≤ 4 - 2 * (casimirs z).1 := by
  have pr := params_real h
  have pair : ∀ (s x : ℝ) (σ : Equiv.Perm (Fin 3)), s ^ 2 ≤ 1 → z ∘ σ = ![x + s * I, x - s * I, -2 * x] →
      ‖z j‖ ^ 2 ≤ 4 - 2 * (casimirs z).1 := by
    intro s x σ hs hz
    obtain ⟨_, e, _⟩ := pair_cas hz
    have hp : (casimirs z).1 = s ^ 2 - 3 * x ^ 2 := by exact_mod_cast pr.2.1.symm.trans e
    have hj : z j = (![x + s * I, x - s * I, -2 * x] : Fin 3 → ℂ) (σ⁻¹ j) := by rw [← hz]; simp
    rw [hj, hp, ← normSq_eq_norm_sq]
    generalize σ⁻¹ j = k
    fin_cases k <;> simp [normSq_apply] <;> nlinarith [sq_nonneg x, sq_nonneg s]
  rcases h with h | ⟨s, h0, h1, x, σ, h⟩ | ⟨x, σ, h⟩ | ⟨σ, h⟩
  · obtain ⟨a, b, z0, z1, z2, e, _⟩ := tempered_cas h
    have hp : (casimirs z).1 = -(a ^ 2 + a * b + b ^ 2) := by exact_mod_cast pr.2.1.symm.trans e
    rw [hp, ← normSq_eq_norm_sq]
    fin_cases j
    · simp only [Fin.zero_eta, z0, normSq_ofReal]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]
    · simp only [Fin.mk_one, z1, normSq_ofReal]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]
    · simp only [Fin.reduceFinMk, z2, normSq_ofReal]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a + b)]
  · exact pair s x σ (by nlinarith) h
  · exact pair (1 / 2) x σ (by norm_num) (by rw [h])
  · exact pair 1 0 σ (by norm_num) (by rw [h]; simp)

noncomputable def casS (z : Params) : ℝ × ℝ := casimirs z.1

lemma continuous_casS : Continuous casS := continuous_casimirs.comp continuous_subtype_val

lemma proper_casS : IsProperMap casS := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_casS, fun K hK => ?_⟩
  rw [Subtype.isCompact_iff]
  have hcl : IsClosed (Subtype.val '' (casS ⁻¹' K)) :=
    isClosed_params.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.isClosed.preimage continuous_casS)
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  rw [isBounded_iff_forall_norm_le]
  refine ⟨4 + 2 * C + 1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h1 := hC _ hz
  have h2 : |(casimirs z.1).1| ≤ C := le_trans (norm_fst_le (casimirs z.1)) h1
  have h3 := (abs_le.1 h2).1
  have h4 : 0 ≤ C := (abs_nonneg _).trans h2
  rw [pi_norm_le_iff_of_nonneg (by linarith)]
  intro j
  have h5 := params_bound z.2 j
  nlinarith [norm_nonneg (z.1 j)]

noncomputable def cas : SphericalDual → ℝ × ℝ :=
  Quotient.lift (s := weyl) casS (by
    rintro z w ⟨σ, h⟩
    show casimirs z.1 = casimirs w.1
    rw [h, perm_cas])

lemma cas_mk (z : Params) : cas (Quotient.mk weyl z) = casimirs z.1 := rfl

lemma closedEmbedding_cas : IsClosedEmbedding cas := by
  refine .of_continuous_injective_isClosedMap (continuous_casS.quotient_lift _) ?_ ?_
  · intro a b
    induction a using Quotient.inductionOn with | _ z
    induction b using Quotient.inductionOn with | _ w
    intro h
    exact Quotient.sound (s := weyl) (casimirs_inj z.2 w.2 h)
  · intro K hK
    have h1 : IsClosed (Quotient.mk weyl ⁻¹' K) := hK.preimage continuous_quotient_mk'
    have h2 := proper_casS.isClosedMap _ h1
    convert h2 using 1
    ext c; constructor
    · rintro ⟨a, ha, rfl⟩
      induction a using Quotient.inductionOn with | _ z
      exact ⟨z, ha, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, hz, rfl⟩

/-- Every point of the region comes from a parameter. -/
lemma exists_param (p q : ℝ) (h : 27 * q ^ 2 ≤ (1 - 4 * p) * (1 - p) ^ 2) : ∃ z : Params, casimirs z.1 = (p, q) := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a ^ 3 + p * a + q = 0 := by
    let P : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C (p : ℂ) * Polynomial.X + Polynomial.C (q : ℂ)
    have hd : P.degree = 3 := by unfold P; compute_degree!
    obtain ⟨a, ha⟩ := Complex.exists_root (f := P) (by rw [hd]; norm_num)
    exact ⟨a, by simpa [P] using ha⟩
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d ^ 2 = a ^ 2 - 4 * (a ^ 2 + p) := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  let z : Fin 3 → ℂ := ![a, (-a + d) / 2, (-a - d) / 2]
  have h0 : z 0 + z 1 + z 2 = 0 := by simp [z]; ring
  have h2 : e2 z = p := by simp only [e2, z]; simp; linear_combination (-1 / 4 : ℂ) * hd
  have h3 : e3 z = q := by simp only [e3, z]; simp; linear_combination (a / 4) * hd - ha
  have hc : casimirs z = (p, q) := by rw [cas_def, h2, h3]; simp
  refine ⟨⟨z, (mem_params_iff z).2 ⟨h0, ?_, ?_, ?_⟩⟩, hc⟩
  · rw [hc, h2]
  · rw [hc, h3]
  · rw [hc]; exact h

lemma range_cas : Set.range cas = {c | 27 * c.2 ^ 2 ≤ (1 - 4 * c.1) * (1 - c.1) ^ 2} := by
  ext ⟨p, q⟩; constructor
  · rintro ⟨a, ha⟩
    induction a using Quotient.inductionOn with | _ z
    rw [cas_mk] at ha
    have := params_ineq z.2
    rwa [ha] at this
  · intro h
    obtain ⟨z, hz⟩ := exists_param p q h
    exact ⟨Quotient.mk weyl z, hz⟩

/-- A stratum is the preimage of a set of the plane, if this holds for the parameters. -/
lemma stratum_eq (P : (Fin 3 → ℂ) → Prop) (T : Set (ℝ × ℝ)) (h : ∀ z ∈ Params, P z ↔ casimirs z ∈ T) :
    stratum P = cas ⁻¹' T := by
  ext a; constructor
  · rintro ⟨z, hz, rfl⟩; exact (h z.1 z.2).1 hz
  · intro ha
    induction a using Quotient.inductionOn with | _ z
    exact ⟨z, (h z.1 z.2).2 ha, rfl⟩

lemma tempered_disc {z : Fin 3 → ℂ} (hz : z ∈ Params) (h : IsTempered z) :
    4 * (casimirs z).1 ^ 3 + 27 * (casimirs z).2 ^ 2 ≤ 0 := by
  have pr := params_real hz
  obtain ⟨a, b, _, _, _, e, e'⟩ := tempered_cas h
  have hp : (casimirs z).1 = -(a ^ 2 + a * b + b ^ 2) := by exact_mod_cast pr.2.1.symm.trans e
  have hq : (casimirs z).2 = a * b * (a + b) := by exact_mod_cast pr.2.2.symm.trans e'
  have : 4 * (casimirs z).1 ^ 3 + 27 * (casimirs z).2 ^ 2 = -((a - b) * (2 * a + b) * (a + 2 * b)) ^ 2 := by rw [hp, hq]; ring
  rw [this]; nlinarith [sq_nonneg ((a - b) * (2 * a + b) * (a + 2 * b))]

lemma pair_ids {s : ℝ} {z : Fin 3 → ℂ} (hz : z ∈ Params) (h : IsPair s z) : ∃ x : ℝ, (casimirs z).1 = s ^ 2 - 3 * x ^ 2 ∧
    (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2 - 27 * (casimirs z).2 ^ 2
      = (1 - 4 * s ^ 2) * ((1 + 9 * x ^ 2 - s ^ 2) ^ 2 + 36 * x ^ 2 * s ^ 2) ∧
    4 * (casimirs z).1 ^ 3 + 27 * (casimirs z).2 ^ 2 = 4 * s ^ 2 * (s ^ 2 + 9 * x ^ 2) ^ 2 := by
  have pr := params_real hz
  obtain ⟨x, σ, h⟩ := h
  obtain ⟨_, e, e'⟩ := pair_cas h
  have hp : (casimirs z).1 = s ^ 2 - 3 * x ^ 2 := by exact_mod_cast pr.2.1.symm.trans e
  have hq : (casimirs z).2 = 2 * x * (x ^ 2 + s ^ 2) := by exact_mod_cast pr.2.2.symm.trans e'
  exact ⟨x, hp, by rw [hp, hq]; exact ineq_id s x, by rw [hp, hq]; exact disc_id s x⟩

lemma comp_ineq {z : Fin 3 → ℂ} (hz : z ∈ Params) (h : IsComplementary z) :
    0 < 4 * (casimirs z).1 ^ 3 + 27 * (casimirs z).2 ^ 2 ∧
    27 * (casimirs z).2 ^ 2 < (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2 := by
  obtain ⟨s, h0, h1, h⟩ := h
  obtain ⟨x, _, i1, i2⟩ := pair_ids hz h
  refine ⟨by rw [i2]; positivity, ?_⟩
  have a1 : 0 < 1 - 4 * s ^ 2 := by nlinarith
  have a2 : 0 < (1 + 9 * x ^ 2 - s ^ 2) ^ 2 + 36 * x ^ 2 * s ^ 2 := by
    have : 0 < 1 + 9 * x ^ 2 - s ^ 2 := by nlinarith [sq_nonneg x]
    positivity
  nlinarith [mul_pos a1 a2]

lemma deg_eq {z : Fin 3 → ℂ} (hz : z ∈ Params) (h : IsDegenerate z) : (casimirs z).1 ≤ 1 / 4 ∧
    27 * (casimirs z).2 ^ 2 = (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2 := by
  obtain ⟨x, hp, i1, _⟩ := pair_ids hz h
  refine ⟨by rw [hp]; nlinarith [sq_nonneg x], ?_⟩
  have : (1 : ℝ) - 4 * (1 / 2) ^ 2 = 0 := by norm_num
  rw [this, zero_mul] at i1; linarith

lemma triv_eq {z : Fin 3 → ℂ} (hz : z ∈ Params) (h : IsTrivial z) : (casimirs z).1 = 1 ∧ (casimirs z).2 = 0 := by
  have pr := params_real hz
  obtain ⟨_, e, e'⟩ := trivial_cas h
  exact ⟨by exact_mod_cast pr.2.1.symm.trans e, by exact_mod_cast pr.2.2.symm.trans e'⟩

/-- The strata are disjoint, in terms of the Casimirs. -/
lemma key (p q : ℝ) (h1 : 4 * p ^ 3 + 27 * q ^ 2 ≤ 0) (h2 : 27 * q ^ 2 = (1 - 4 * p) * (1 - p) ^ 2) (h3 : p ≤ 1 / 4) : False := by
  have : 4 * p ^ 3 + 27 * q ^ 2 = (1 - 3 * p) ^ 2 := by rw [h2]; ring
  nlinarith

lemma strata {z : Fin 3 → ℂ} (hz : z ∈ Params) :
    (IsTempered z ↔ 4 * (casimirs z).1 ^ 3 + 27 * (casimirs z).2 ^ 2 ≤ 0) ∧
    (IsComplementary z ↔ 0 < 4 * (casimirs z).1 ^ 3 + 27 * (casimirs z).2 ^ 2 ∧
      27 * (casimirs z).2 ^ 2 < (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2) ∧
    (IsDegenerate z ↔ (casimirs z).1 ≤ 1 / 4 ∧
      27 * (casimirs z).2 ^ 2 = (1 - 4 * (casimirs z).1) * (1 - (casimirs z).1) ^ 2) ∧
    (IsTrivial z ↔ (casimirs z).1 = 1 ∧ (casimirs z).2 = 0) := by
  obtain ⟨h0, h2, h3, h4⟩ := (mem_params_iff z).1 hz
  have c := classify h0 h2 h3 h4
  refine ⟨⟨tempered_disc hz, fun h => ?_⟩, ⟨comp_ineq hz, fun h => ?_⟩, ⟨deg_eq hz, fun h => ?_⟩, ⟨triv_eq hz, fun h => ?_⟩⟩
  · rcases c with c | c | c | c
    · exact c.1
    · linarith [c.2.1]
    · exact (key _ _ h c.2.2 c.2.1).elim
    · rw [c.2.1, c.2.2] at h; norm_num at h
  · rcases c with c | c | c | c
    · linarith [c.2, h.1]
    · exact c.1
    · linarith [c.2.2, h.2]
    · have := h.2; rw [c.2.1, c.2.2] at this; norm_num at this
  · rcases c with c | c | c | c
    · exact (key _ _ c.2 h.2 h.1).elim
    · linarith [c.2.2, h.2]
    · exact c.1
    · have := h.1; rw [c.2.1] at this; norm_num at this
  · rcases c with c | c | c | c
    · have := c.2; rw [h.1, h.2] at this; norm_num at this
    · have := c.2.2; rw [h.1, h.2] at this; norm_num at this
    · have := c.2.1; rw [h.1] at this; norm_num at this
    · exact c.1

/-- An open set which contains the point over (a^2, 0) contains points of the complementary series. -/
lemma nearby (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) (O : Set SphericalDual) (hO : IsOpen O) (π : SphericalDual) (hπ : π ∈ O)
    (hc : cas π = (a ^ 2, 0)) : ∃ π' ∈ O, ∃ s : ℝ, 0 < s ∧ s < 1 / 2 ∧ cas π' = (s ^ 2, 0) := by
  obtain ⟨U, hU, rfl⟩ := closedEmbedding_cas.isInducing.isOpen_iff.1 hO
  have hf : Continuous fun s : ℝ => ((s ^ 2, 0) : ℝ × ℝ) := by fun_prop
  have hV : IsOpen ((fun s : ℝ => ((s ^ 2, 0) : ℝ × ℝ)) ⁻¹' U) := hU.preimage hf
  have ha : a ∈ closure (Set.Ioo (0 : ℝ) (1 / 2)) := by
    rw [closure_Ioo (by norm_num)]; exact ⟨h0, h1⟩
  obtain ⟨s, hs, hs'⟩ := mem_closure_iff.1 ha _ hV (by show (a ^ 2, (0 : ℝ)) ∈ U; rw [← hc]; exact hπ)
  have : ((s ^ 2, 0) : ℝ × ℝ) ∈ Set.range cas := by
    rw [range_cas]
    have a1 : 0 < 1 - 4 * s ^ 2 := by nlinarith [hs'.1, hs'.2]
    show 27 * (0 : ℝ) ^ 2 ≤ (1 - 4 * s ^ 2) * (1 - s ^ 2) ^ 2
    have := mul_nonneg a1.le (sq_nonneg (1 - s ^ 2))
    linarith
  obtain ⟨π', h'⟩ := this
  exact ⟨π', by show cas π' ∈ U; rw [h']; exact hs, s, hs'.1, hs'.2, h'⟩

lemma point (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) : ∃ π, cas π = (a ^ 2, 0) := by
  have : ((a ^ 2, 0) : ℝ × ℝ) ∈ Set.range cas := by
    rw [range_cas]
    have a1 : 0 ≤ 1 - 4 * a ^ 2 := by nlinarith
    show 27 * (0 : ℝ) ^ 2 ≤ (1 - 4 * a ^ 2) * (1 - a ^ 2) ^ 2
    have := mul_nonneg a1 (sq_nonneg (1 - a ^ 2))
    linarith
  exact this

end OMA.P_mo_515373

open OMA.P_mo_515373 OMA.S_mo_515373 Topology in
theorem OMA.solution : type_of% @OMA.S_mo_515373.main := by
  have cc := closedEmbedding_cas.continuous
  have c1 : Continuous fun c : ℝ × ℝ => 4 * c.1 ^ 3 + 27 * c.2 ^ 2 := by fun_prop
  have c2 : Continuous fun c : ℝ × ℝ => 27 * c.2 ^ 2 := by fun_prop
  have c3 : Continuous fun c : ℝ × ℝ => (1 - 4 * c.1) * (1 - c.1) ^ 2 := by fun_prop
  have t1 : stratum IsTempered = cas ⁻¹' {c | 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ≤ 0} :=
    stratum_eq _ _ fun z hz => (strata hz).1
  have t2 : stratum IsComplementary = cas ⁻¹' {c | 0 < 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ∧ 27 * c.2 ^ 2 < (1 - 4 * c.1) * (1 - c.1) ^ 2} :=
    stratum_eq _ _ fun z hz => (strata hz).2.1
  have t3 : stratum IsDegenerate = cas ⁻¹' {c | c.1 ≤ 1 / 4 ∧ 27 * c.2 ^ 2 = (1 - 4 * c.1) * (1 - c.1) ^ 2} :=
    stratum_eq _ _ fun z hz => (strata hz).2.2.1
  have t4 : stratum IsTrivial = cas ⁻¹' {(1, 0)} :=
    stratum_eq _ _ fun z hz => (strata hz).2.2.2.trans (by rw [Set.mem_singleton_iff, Prod.ext_iff])
  refine ⟨cas, cas_mk, fun z hz => ⟨(params_real hz).2.1, (params_real hz).2.2⟩, closedEmbedding_cas, range_cas, t1, t2, t3, t4,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [t1]; exact (isClosed_le c1 continuous_const).preimage cc
  · intro h
    obtain ⟨π, hπ⟩ := point 0 le_rfl (by norm_num)
    obtain ⟨π', h1, s, s0, _, h2⟩ := nearby 0 le_rfl (by norm_num) _ h π (by rw [t1]; show 4 * (cas π).1 ^ 3 + 27 * (cas π).2 ^ 2 ≤ 0; rw [hπ]; norm_num) hπ
    rw [t1] at h1
    have h3 : 4 * (cas π').1 ^ 3 + 27 * (cas π').2 ^ 2 ≤ 0 := h1
    rw [h2] at h3
    have : 0 < 4 * (s ^ 2) ^ 3 + 27 * (0 : ℝ) ^ 2 := by positivity
    exact absurd h3 (not_le.2 this)
  · rw [t2]; exact ((isOpen_lt continuous_const c1).inter (isOpen_lt c2 c3)).preimage cc
  · intro h
    obtain ⟨π, hπ⟩ := point 0 le_rfl (by norm_num)
    obtain ⟨π', h1, s, s0, s1, h2⟩ := nearby 0 le_rfl (by norm_num) _ h.isOpen_compl π (by
      rw [t2]; intro h'
      have h' : 0 < 4 * (cas π).1 ^ 3 + 27 * (cas π).2 ^ 2 := h'.1
      rw [hπ] at h'; norm_num at h') hπ
    apply h1
    rw [t2]
    show 0 < 4 * (cas π').1 ^ 3 + 27 * (cas π').2 ^ 2 ∧ 27 * (cas π').2 ^ 2 < (1 - 4 * (cas π').1) * (1 - (cas π').1) ^ 2
    rw [h2]
    have a1 : 0 < 1 - 4 * s ^ 2 := by nlinarith
    have a2 : 0 < 1 - s ^ 2 := by nlinarith
    refine ⟨by positivity, ?_⟩
    have : 0 < (1 - 4 * s ^ 2) * (1 - s ^ 2) ^ 2 := by positivity
    simpa using this
  · rw [t3]; exact ((isClosed_le continuous_fst continuous_const).inter (isClosed_eq c2 c3)).preimage cc
  · intro h
    obtain ⟨π, hπ⟩ := point (1 / 2) (by norm_num) le_rfl
    obtain ⟨π', h1, s, s0, s1, h2⟩ := nearby (1 / 2) (by norm_num) le_rfl _ h π (by
      rw [t3]; show (cas π).1 ≤ 1 / 4 ∧ 27 * (cas π).2 ^ 2 = (1 - 4 * (cas π).1) * (1 - (cas π).1) ^ 2; rw [hπ]; norm_num) hπ
    rw [t3] at h1
    have h3 : 27 * (cas π').2 ^ 2 = (1 - 4 * (cas π').1) * (1 - (cas π').1) ^ 2 := h1.2
    rw [h2] at h3
    have a1 : 0 < 1 - 4 * s ^ 2 := by nlinarith
    have a2 : 0 < 1 - s ^ 2 := by nlinarith
    have : 0 < (1 - 4 * s ^ 2) * (1 - s ^ 2) ^ 2 := by positivity
    have h4 : 27 * (0 : ℝ) ^ 2 = (1 - 4 * s ^ 2) * (1 - s ^ 2) ^ 2 := h3
    linarith
  · have : ((1, 0) : ℝ × ℝ) ∈ Set.range cas := by rw [range_cas]; show 27 * (0 : ℝ) ^ 2 ≤ (1 - 4 * 1) * (1 - 1) ^ 2; norm_num
    obtain ⟨π, hπ⟩ := this
    refine ⟨π, ?_⟩
    rw [t4]; ext π'
    show cas π' = (1, 0) ↔ π' = π
    rw [← hπ]; exact closedEmbedding_cas.injective.eq_iff
  · rw [t4]; exact isClosed_singleton.preimage cc
  · have : stratum IsTrivial = cas ⁻¹' {c | 1 / 2 < c.1} := by
      rw [t4]; ext π
      have hr : cas π ∈ Set.range cas := ⟨π, rfl⟩
      rw [range_cas] at hr
      show cas π = (1, 0) ↔ 1 / 2 < (cas π).1
      constructor
      · intro h; rw [h]; norm_num
      · intro h
        have hr : 27 * (cas π).2 ^ 2 ≤ (1 - 4 * (cas π).1) * (1 - (cas π).1) ^ 2 := hr
        have e1 : (1 - (cas π).1) ^ 2 = 0 := by nlinarith [sq_nonneg (cas π).2, sq_nonneg (1 - (cas π).1)]
        have e2 : (cas π).2 ^ 2 = 0 := by rw [e1] at hr; nlinarith [sq_nonneg (cas π).2]
        have e3 : 1 - (cas π).1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 e1
        exact Prod.ext (by show (cas π).1 = 1; linarith) (pow_eq_zero_iff two_ne_zero |>.1 e2)
    rw [this]; exact (isOpen_lt continuous_const continuous_fst).preimage cc
