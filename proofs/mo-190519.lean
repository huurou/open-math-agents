import OMAStatements.S_mo_190519

open OMA.S_mo_190519

namespace OMA.P190519

variable {G : Type} [Group G]

theorem mul_single (c : G → G → Circle) (g h : G) (a b : ℂ) :
    mul c (Finsupp.single g a) (Finsupp.single h b) = Finsupp.single (g * h) (a * b * (c g h : ℂ)) := by
  unfold mul
  rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
  · simp
  · simp

theorem mul_add_left (c : G → G → Circle) (x x' y : G →₀ ℂ) : mul c (x + x') y = mul c x y + mul c x' y := by
  unfold mul
  rw [Finsupp.sum_add_index']
  · intro g
    simp
  · intro g a a'
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun h _ => ?_
    rw [← Finsupp.single_add]
    congr 1
    ring

theorem mul_add_right (c : G → G → Circle) (x y y' : G →₀ ℂ) : mul c x (y + y') = mul c x y + mul c x y' := by
  unfold mul
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Finsupp.sum_add_index']
  · intro h
    simp
  · intro h a a'
    rw [← Finsupp.single_add]
    congr 1
    ring

theorem zero_mul' (c : G → G → Circle) (y : G →₀ ℂ) : mul c 0 y = 0 := by
  simp [mul]

theorem mul_zero' (c : G → G → Circle) (x : G →₀ ℂ) : mul c x 0 = 0 := by
  simp [mul]

theorem left_single (c : G → G → Circle) (g h k : G) (x y z : ℂ) :
    mul c (mul c (Finsupp.single g x) (Finsupp.single h y)) (Finsupp.single k z) =
      Finsupp.single (g * h * k) (x * y * z * ((c g h * c (g * h) k : Circle) : ℂ)) := by
  rw [mul_single, mul_single, Circle.coe_mul]
  congr 1
  ring

theorem right_single (c : G → G → Circle) (g h k : G) (x y z : ℂ) :
    mul c (Finsupp.single g x) (mul c (Finsupp.single h y) (Finsupp.single k z)) =
      Finsupp.single (g * h * k) (x * y * z * ((c h k * c g (h * k) : Circle) : ℂ)) := by
  rw [mul_single, mul_single, Circle.coe_mul, mul_assoc g h k]
  congr 1
  ring

theorem assoc_iff (c : G → G → Circle) : (∀ x y z, mul c (mul c x y) z = mul c x (mul c y z)) ↔
    ∀ g h k, c g h * c (g * h) k = c h k * c g (h * k) := by
  constructor
  · intro h g h' k
    have h1 := h (Finsupp.single g 1) (Finsupp.single h' 1) (Finsupp.single k 1)
    rw [left_single, right_single] at h1
    have h2 := Finsupp.single_injective _ h1
    simp only [one_mul] at h2
    exact Circle.ext h2
  · intro h x y z
    induction x using Finsupp.induction_linear with
    | zero => rw [zero_mul', zero_mul', zero_mul']
    | add x x' h1 h2 => rw [mul_add_left, mul_add_left, mul_add_left, h1, h2]
    | single g a =>
      induction y using Finsupp.induction_linear with
      | zero => rw [mul_zero', zero_mul', mul_zero']
      | add x x' h1 h2 => rw [mul_add_right, mul_add_left, mul_add_left, mul_add_right, h1, h2]
      | single h' b =>
        induction z using Finsupp.induction_linear with
        | zero => rw [mul_zero', mul_zero', mul_zero']
        | add x x' h1 h2 => rw [mul_add_right, mul_add_right, mul_add_right, h1, h2]
        | single k d => rw [left_single, right_single, h]

theorem realizes_iff (c : G → G → Circle) (ω : G → G → G → Circle) :
    Realizes c ω ↔ ∀ g h k, ω g h k = c g h * c (g * h) k / (c h k * c g (h * k)) := by
  unfold Realizes e
  refine forall_congr' fun g => forall_congr' fun h => forall_congr' fun k => ?_
  rw [left_single, right_single, Finsupp.smul_single, eq_div_iff_mul_eq']
  simp only [one_mul, smul_eq_mul]
  rw [← Circle.coe_mul]
  constructor
  · intro h1
    exact (Circle.ext (Finsupp.single_injective _ h1)).symm
  · intro h1
    rw [h1]

theorem pentagon (c : G → G → Circle) (ω : G → G → G → Circle) (h : Realizes c ω) : IsPentagon ω := by
  rw [realizes_iff] at h
  intro g h' k l
  simp only [h, mul_assoc g h' k, mul_assoc h' k l]
  refine Circle.ext ?_
  simp only [Circle.coe_mul, Circle.coe_div]
  have hz : ∀ z : Circle, (z : ℂ) ≠ 0 := fun z => Circle.coe_ne_zero z
  have n1 := hz (c h' k)
  have n2 := hz (c g (h' * k))
  have n3 := hz (c (h' * k) l)
  have n4 := hz (c g (h' * (k * l)))
  have n5 := hz (c k l)
  have n6 := hz (c h' (k * l))
  have n7 := hz (c (g * h') (k * l))
  field_simp

/-- the sign of the nontrivial class -/
noncomputable def om (g h k : Multiplicative (ZMod 2)) : Circle :=
  if g ≠ 1 ∧ h ≠ 1 ∧ k ≠ 1 then -1 else 1

theorem neg_one_ne : (-1 : Circle) ≠ 1 := by
  intro h
  have h1 := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_neg, Circle.coe_one] at h1
  norm_num at h1

theorem pow_two_mod (n : ℕ) : (-1 : Circle) ^ n = (-1) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

theorem om_pentagon : IsPentagon om := by
  have key : ∀ g h k l : Multiplicative (ZMod 2),
      (((if g ≠ 1 ∧ h ≠ 1 ∧ k ≠ 1 then 1 else 0) + (if g ≠ 1 ∧ h * k ≠ 1 ∧ l ≠ 1 then 1 else 0) +
        (if h ≠ 1 ∧ k ≠ 1 ∧ l ≠ 1 then 1 else 0) : ℕ)) % 2 =
      (((if g * h ≠ 1 ∧ k ≠ 1 ∧ l ≠ 1 then 1 else 0) + (if g ≠ 1 ∧ h ≠ 1 ∧ k * l ≠ 1 then 1 else 0) : ℕ)) % 2 := by
    decide
  have h1 : ∀ g h k, om g h k = (-1) ^ (if g ≠ 1 ∧ h ≠ 1 ∧ k ≠ 1 then 1 else 0 : ℕ) := by
    intro g h k
    unfold om
    split_ifs <;> simp
  intro g h k l
  rw [h1, h1, h1, h1, h1, ← pow_add, ← pow_add, ← pow_add, pow_two_mod, key, ← pow_two_mod]

theorem om_not (c : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle) : ¬ Realizes c om := by
  rw [realizes_iff]
  intro h
  let s : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hs : s ≠ 1 := by decide
  have hss : s * s = 1 := by decide
  have h1 := h s s s
  have h2 := h 1 1 s
  have h3 := h s 1 1
  rw [om, if_pos ⟨hs, hs, hs⟩, hss] at h1
  rw [om, if_neg (by simp)] at h2 h3
  simp only [one_mul, mul_one] at h2 h3
  have h4 : c 1 s = c 1 1 := by
    have := eq_of_div_eq_one h2.symm
    exact (mul_right_cancel this).symm
  have h5 : c s 1 = c 1 1 := by
    have := eq_of_div_eq_one h3.symm
    exact mul_right_cancel this
  rw [h4, h5, div_self'] at h1
  exact neg_one_ne h1

theorem om_sq (g h k : Multiplicative (ZMod 2)) : om g h k ^ 2 = 1 := by
  unfold om
  split_ifs <;> simp

end OMA.P190519

theorem OMA.solution : type_of% @OMA.S_mo_190519.main :=
  ⟨fun _ _ c => OMA.P190519.assoc_iff c, fun _ _ c ω => ⟨OMA.P190519.realizes_iff c ω, OMA.P190519.pentagon c ω⟩,
    OMA.P190519.om, OMA.P190519.om_pentagon, OMA.P190519.om_sq, OMA.P190519.om_not⟩
