import OMAStatements.S_mo_295744

namespace OMA.P_mo_295744

open OMA.S_mo_295744 ComplexConjugate

/-- The standard character of Z_9. -/
noncomputable def ch : AddChar (ZMod 9) ℂ := ZMod.stdAddChar

lemma ch_inj {x y : ZMod 9} (h : ch x = ch y) : x = y := ZMod.injective_stdAddChar h

lemma ch_conj (x : ZMod 9) : conj (ch x) = ch (-x) := (AddChar.map_neg_eq_conj ch x).symm

lemma ch_norm (x : ZMod 9) : ‖ch x‖ = 1 := AddChar.norm_apply ch x

lemma ch_sum : 1 + ch 3 + ch 6 = 0 := by
  have h3 : ch 3 ^ 3 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, show (3 • (3 : ZMod 9)) = 0 by decide, AddChar.map_zero_eq_one]
  have h6 : ch 6 = ch 3 ^ 2 := by
    rw [← AddChar.map_nsmul_eq_pow]; congr 1
  have hne : ch 3 - 1 ≠ 0 := by
    intro h
    have : ch 3 = ch 0 := by rw [AddChar.map_zero_eq_one]; exact sub_eq_zero.1 h
    exact absurd (ch_inj this) (by decide)
  rw [h6]
  refine (mul_eq_zero.1 (?_ : (ch 3 - 1) * (1 + ch 3 + ch 3 ^ 2) = 0)).resolve_left hne
  linear_combination h3

/-- The exponent of omega. -/
def ex (a b c : ZMod 3) : ZMod 9 := ((a.val * (b.val + c.val - (b + c).val) : ℤ) : ZMod 9)

lemma omega_eq (a b c : ZMod 3) : omega a b c = ch (ex a b c) := rfl

lemma part1 (A : Type) [Fintype A] (d : A → ℝ) (θ : A → ℂ) (h : MirrorSymmetric d θ) :
    conj (gauss d θ) = gauss d θ ∧
      ∀ (D : ℝ) (c : ℤ), 0 < D → gauss d θ = D * Complex.exp (2 * Real.pi * Complex.I * c / 8) → 4 ∣ c := by
  obtain ⟨σ, hσ⟩ := h
  have h1 : conj (gauss d θ) = gauss d θ := by
    rw [gauss, map_sum]
    rw [← Equiv.sum_comp σ (fun a => (d a : ℂ) ^ 2 * θ a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hσ a).1, (hσ a).2, map_mul, map_pow, Complex.conj_ofReal]
  refine ⟨h1, fun D c hD hg => ?_⟩
  have h2 : (gauss d θ).im = 0 := Complex.conj_eq_iff_im.1 h1
  have h3 : (2 * Real.pi * Complex.I * c / 8 : ℂ) = ((c * Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hg, h3, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h2
  have h4 := (mul_eq_zero.1 h2).resolve_left hD.ne'
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h4
  refine ⟨n, ?_⟩
  have h5 : (c : ℝ) = 4 * n := by
    have := Real.pi_pos
    have h6 : Real.pi * ((c : ℝ) - 4 * n) = 0 := by linear_combination (-4 : ℝ) * hn
    linear_combination (mul_eq_zero.1 h6).resolve_left this.ne'
  exact_mod_cast h5

lemma not_equiv : ¬ ∃ (u : ZMod 3 ≃+ ZMod 3) (β : ZMod 3 → ZMod 3 → ℂ), (∀ a b, β a b ≠ 0) ∧
    ∀ a b c, omega (u a) (u b) (u c) = conj (omega a b c) * (β b c * β a (b + c)) / (β (a + b) c * β a b) := by
  rintro ⟨u, β, hβ, h⟩
  have e0 := h 1 0 1
  have e1 := h 1 1 1
  have e2 := h 1 2 1
  have u0 : u 0 = 0 := map_zero u
  have u2 : u 2 = u 1 + u 1 := by rw [← map_add]; congr 1
  have hu1 : u 1 ≠ 0 := fun h0 => absurd (u.injective (h0.trans u0.symm)) (by decide)
  rw [show (0 : ZMod 3) + 1 = 1 by decide, show (1 : ZMod 3) + 0 = 1 by decide] at e0
  rw [show (1 : ZMod 3) + 1 = 2 by decide] at e1
  rw [show (2 : ZMod 3) + 1 = 0 by decide, show (1 : ZMod 3) + 2 = 0 by decide] at e2
  have hp : omega (u 1) (u 0) (u 1) * omega (u 1) (u 1) (u 1) * omega (u 1) (u 2) (u 1) =
      conj (omega 1 0 1) * conj (omega 1 1 1) * conj (omega 1 2 1) := by
    rw [e0, e1, e2]
    have := hβ 0 1
    have := hβ 1 0
    have := hβ 1 1
    have := hβ 2 1
    have := hβ 1 2
    field_simp
  rw [u0, u2] at hp
  simp only [omega_eq, ch_conj, ← AddChar.map_add_eq_mul] at hp
  have hq := ch_inj hp
  generalize u 1 = v at hq hu1
  revert v
  decide

lemma lens_eq : lens omega = (1 / 3) * (1 + 2 * ch 3) := by
  have : ∀ g : ZMod 3, ∏ j : ZMod 3, omega g (j * g) g = ch (∑ j : ZMod 3, ex g (j * g) g) := by
    intro g
    have hp : ∀ F : ZMod 3 → ℂ, ∏ j, F j = F 0 * F 1 * F 2 := fun F => Fin.prod_univ_three F
    have hs : ∀ F : ZMod 3 → ZMod 9, ∑ j, F j = F 0 + F 1 + F 2 := fun F => Fin.sum_univ_three F
    rw [hp, hs, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    rfl
  rw [lens]
  congr 1
  simp only [this]
  have h0 : ∑ j : ZMod 3, ex 0 (j * 0) 0 = 0 := by decide
  have h1 : ∑ j : ZMod 3, ex 1 (j * 1) 1 = 3 := by decide
  have h2 : ∑ j : ZMod 3, ex 2 (j * 2) 2 = 3 := by decide
  have : ∀ F : ZMod 3 → ℂ, ∑ g, F g = F 0 + F 1 + F 2 := fun F => Fin.sum_univ_three F
  rw [this, h0, h1, h2, AddChar.map_zero_eq_one]
  ring

lemma ch6 : ch 6 = ch 3 ^ 2 := by
  rw [← AddChar.map_nsmul_eq_pow]; congr 1

lemma part2b : lens omega ^ 2 = -1 / 3 ∧ conj (lens omega) ≠ lens omega := by
  have hs := ch_sum
  rw [ch6] at hs
  have h1 : lens omega ^ 2 = -1 / 3 := by
    rw [lens_eq]
    linear_combination (4 / 9 : ℂ) * hs
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 h
  rw [hr] at h1
  have h2 : r ^ 2 = -1 / 3 := by exact_mod_cast h1
  nlinarith [sq_nonneg r]

lemma th9 (x : ZMod 9) : theta9 x = ch (x ^ 2) := rfl

lemma br9 (a b : ZMod 9) : braiding theta9 a b = ch (2 * a * b) := by
  rw [braiding, th9, th9, th9, ch_conj, ch_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

lemma sum9 (F : ZMod 9 → ℂ) : ∑ x, F x = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 := by
  exact (Fin.sum_univ_castSucc (n := 8) F).trans (congrArg (· + F 8) (Fin.sum_univ_eight _))

lemma part2c : IsMetric theta9 ∧ HasLagrangian theta9 ∧ gauss (fun _ => 1) theta9 = 3 ∧
    ¬ MirrorSymmetric (fun _ => 1) theta9 := by
  refine ⟨⟨fun a => ch_norm _, fun a => by rw [th9, th9, neg_sq], fun a b c => ?_, fun a h => ?_⟩, ?_, ?_, ?_⟩
  · rw [br9, br9, br9, ← AddChar.map_add_eq_mul]; congr 1; ring
  · have := h 1
    rw [br9, ← AddChar.map_zero_eq_one ch] at this
    have h2 := ch_inj this
    clear this h
    revert a
    decide
  · refine ⟨AddSubgroup.zmultiples 3, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      show theta9 (k • (3 : ZMod 9)) = 1
      rw [th9, ← AddChar.map_zero_eq_one ch]
      congr 1
      rw [zsmul_eq_mul, mul_pow, show (3 : ZMod 9) ^ 2 = 0 by decide, mul_zero]
    · rw [Nat.card_zmultiples, Nat.card_zmod, show (3 : ZMod 9) = ((3 : ℕ) : ZMod 9) by rfl, ZMod.addOrderOf_coe _ (by norm_num)]
      decide
  · rw [gauss, sum9]
    simp only [th9]
    rw [show (0 : ZMod 9) ^ 2 = 0 by decide, show (1 : ZMod 9) ^ 2 = 1 by decide, show (2 : ZMod 9) ^ 2 = 1 + 3 by decide,
      show (3 : ZMod 9) ^ 2 = 0 by decide, show (4 : ZMod 9) ^ 2 = 1 + 6 by decide, show (5 : ZMod 9) ^ 2 = 1 + 6 by decide,
      show (6 : ZMod 9) ^ 2 = 0 by decide, show (7 : ZMod 9) ^ 2 = 1 + 3 by decide, show (8 : ZMod 9) ^ 2 = 1 by decide,
      AddChar.map_zero_eq_one, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    push_cast
    linear_combination (2 * ch 1) * ch_sum
  · rintro ⟨σ, h⟩
    have h1 := (h 1).2
    rw [th9, th9, ch_conj] at h1
    have := ch_inj h1
    generalize σ 1 = y at this
    revert y
    decide

/-- The integer values of theta4. -/
def t4 (x : ZMod 2 × ZMod 2) : ℤ := if x = 0 then 1 else -1

lemma th4 (x : ZMod 2 × ZMod 2) : theta4 x = (t4 x : ℂ) := rfl

lemma br4 (a b : ZMod 2 × ZMod 2) : braiding theta4 a b = ((t4 (a + b) * t4 a * t4 b : ℤ) : ℂ) := by
  rw [braiding, th4, th4, th4, map_intCast, map_intCast]
  push_cast
  ring

lemma part3 : IsMetric theta4 ∧ ¬ HasLagrangian theta4 ∧ gauss (fun _ => 1) theta4 = -2 ∧
    MirrorSymmetric (fun _ => 1) theta4 := by
  refine ⟨⟨fun a => ?_, fun a => ?_, fun a b c => ?_, fun a h => ?_⟩, ?_, ?_, ?_⟩
  · rw [th4, Complex.norm_intCast]
    have : |t4 a| = 1 := by revert a; decide
    exact_mod_cast this
  · rw [th4, th4]
    have : t4 (-a) = t4 a := by revert a; decide
    rw [this]
  · rw [br4, br4, br4, ← Int.cast_mul]
    congr 1
    revert a b c
    decide
  · have h' : ∀ b, t4 (a + b) * t4 a * t4 b = 1 := by
      intro b
      have := h b
      rw [br4] at this
      exact_mod_cast this
    clear h
    revert a
    decide
  · rintro ⟨L, h1, h2⟩
    have hL : L = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      have := h1 a ha
      rw [th4] at this
      have h3 : t4 a = 1 := by exact_mod_cast this
      have h4 : a = 0 := by clear ha this; revert a; decide
      exact h4
    rw [hL] at h2
    simp at h2
  · have : (∑ a, t4 a) = -2 := by decide
    rw [gauss]
    simp only [th4]
    have h2 : ((∑ a, t4 a : ℤ) : ℂ) = -2 := by rw [this]; norm_num
    rw [← h2]
    push_cast
    exact Finset.sum_congr rfl fun a _ => by ring
  · exact ⟨Equiv.refl _, fun a => ⟨rfl, by
      show ((t4 a : ℤ) : ℂ) = conj ((t4 a : ℤ) : ℂ)
      rw [map_intCast]⟩⟩

theorem OMA_main : type_of% @OMA.S_mo_295744.main := by
  refine ⟨fun A _ d θ h => part1 A d θ h, ⟨?_, ?_, not_equiv⟩, part2b, part2c, part3⟩
  · intro a b c d
    simp only [omega_eq, ← AddChar.map_add_eq_mul]
    congr 1
    revert a b c d
    decide
  · intro a b
    simp only [omega_eq]
    rw [← AddChar.map_zero_eq_one ch]
    refine ⟨congrArg ch ?_, congrArg ch ?_, congrArg ch ?_⟩ <;> revert a b <;> decide

end OMA.P_mo_295744

theorem OMA.solution : type_of% @OMA.S_mo_295744.main := OMA.P_mo_295744.OMA_main
