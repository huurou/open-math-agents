import OMAStatements.S_mo_83809

open OMA.S_mo_83809 MvPolynomial Topology

namespace OMA.P_mo_83809

section algebra
variable {R : Type} [CommRing R] {x y z : R}

theorem pow_cancel (h0 : ∀ a, x * a = 0 → a = 0) (k : ℕ) : ∀ a, x ^ k * a = 0 → a = 0 := by
  induction k with
  | zero => intro a h; simpa using h
  | succ k ih => intro a h; exact ih a (h0 _ (by rw [← h]; ring))

theorem dvd1 (h0 : ∀ a, x * a = 0 → a = 0) (h1 : ∀ a, x ∣ y * a → x ∣ a) (k : ℕ) :
    ∀ a, x ^ k ∣ y * a → x ^ k ∣ a := by
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    rintro a ⟨b, hb⟩
    obtain ⟨a1, rfl⟩ := h1 a ⟨x ^ k * b, by rw [hb]; ring⟩
    have : y * a1 = x ^ k * b := by
      have := h0 (y * a1 - x ^ k * b) (by linear_combination hb)
      linear_combination this
    obtain ⟨c, hc⟩ := ih a1 ⟨b, this⟩
    exact ⟨c, by rw [hc]; ring⟩

theorem dvd2 (h0 : ∀ a, x * a = 0 → a = 0) (h1 : ∀ a, x ∣ y * a → x ∣ a) (k l : ℕ) :
    ∀ a, x ^ k ∣ y ^ l * a → x ^ k ∣ a := by
  induction l with
  | zero => intro a h; simpa using h
  | succ l ih =>
    intro a h
    refine ih a (dvd1 h0 h1 k _ ?_)
    rwa [← mul_assoc, ← pow_succ']

theorem two1 (h0 : ∀ a, x * a = 0 → a = 0) (h1 : ∀ a, x ∣ y * a → x ∣ a)
    (h2 : ∀ a, (∃ s t, z * a = x * s + y * t) → ∃ s t, a = x * s + y * t) (l : ℕ) :
    ∀ a, (∃ s t, z * a = x * s + y ^ l * t) → ∃ s t, a = x * s + y ^ l * t := by
  induction l with
  | zero => intro a _; exact ⟨0, a, by simp⟩
  | succ l ih =>
    rintro a ⟨s, t, h⟩
    obtain ⟨s', t', rfl⟩ := ih a ⟨s, y * t, by rw [h]; ring⟩
    have h3 : x ^ 1 ∣ y ^ l * (z * t' - y * t) := ⟨s - z * s', by linear_combination h⟩
    obtain ⟨w, hw⟩ := dvd2 h0 h1 1 l _ h3
    obtain ⟨p, q, hq⟩ := h2 t' ⟨w, t, by linear_combination hw⟩
    exact ⟨s' + y ^ l * p, q, by rw [hq]; ring⟩

theorem two2 (h0 : ∀ a, x * a = 0 → a = 0) (h1 : ∀ a, x ∣ y * a → x ∣ a)
    (h2 : ∀ a, (∃ s t, z * a = x * s + y * t) → ∃ s t, a = x * s + y * t) (k l : ℕ) :
    ∀ a, (∃ s t, z * a = x ^ k * s + y ^ l * t) → ∃ s t, a = x ^ k * s + y ^ l * t := by
  induction k with
  | zero => intro a _; exact ⟨a, 0, by simp⟩
  | succ k ih =>
    rintro a ⟨s, t, h⟩
    obtain ⟨s', t', rfl⟩ := ih a ⟨x * s, t, by rw [h]; ring⟩
    have h3 : x ^ k ∣ y ^ l * (t - z * t') := ⟨z * s' - x * s, by linear_combination -h⟩
    obtain ⟨w, hw⟩ := dvd2 h0 h1 k l _ h3
    have h4 := pow_cancel h0 k (z * s' - x * s - y ^ l * w) (by
      linear_combination h + y ^ l * hw)
    obtain ⟨p, q, hq⟩ := two1 h0 h1 h2 l s' ⟨s, w, by linear_combination h4⟩
    exact ⟨p, x ^ k * q + t', by rw [hq]; ring⟩

theorem two3 (h0 : ∀ a, x * a = 0 → a = 0) (h1 : ∀ a, x ∣ y * a → x ∣ a)
    (h2 : ∀ a, (∃ s t, z * a = x * s + y * t) → ∃ s t, a = x * s + y * t) (k l m : ℕ) :
    ∀ a, (∃ s t, z ^ m * a = x ^ k * s + y ^ l * t) → ∃ s t, a = x ^ k * s + y ^ l * t := by
  induction m with
  | zero => rintro a h; simpa using h
  | succ m ih =>
    rintro a ⟨s, t, h⟩
    exact ih a (two2 h0 h1 h2 k l _ ⟨s, t, by rw [← h]; ring⟩)

theorem cech1 (h0 : ∀ a, x * a = 0 → a = 0) (h1 : ∀ a, x ∣ y * a → x ∣ a)
    (h2 : ∀ a, (∃ s t, z * a = x * s + y * t) → ∃ s t, a = x * s + y * t) (k : ℕ)
    (a01 a02 a12 : R) (h : a01 * z ^ k + a12 * x ^ k - a02 * y ^ k = 0) :
    ∃ b0 b1 b2 : R, a01 = b1 * x ^ k - b0 * y ^ k ∧ a02 = b2 * x ^ k - b0 * z ^ k ∧
      a12 = b2 * y ^ k - b1 * z ^ k := by
  obtain ⟨b1, b0, h3⟩ := two3 h0 h1 h2 k k k a01 ⟨-a12, a02, by linear_combination h⟩
  have h4 : x ^ k ∣ y ^ k * (a02 - z ^ k * b0) := ⟨z ^ k * b1 + a12, by
    rw [h3] at h; linear_combination -h⟩
  obtain ⟨b2, h5⟩ := dvd2 h0 h1 k k _ h4
  have h6 := pow_cancel h0 k (z ^ k * b1 + a12 - y ^ k * b2) (by
    rw [h3] at h; linear_combination h + y ^ k * h5)
  exact ⟨-b0, b1, b2, by rw [h3]; ring, by linear_combination h5, by linear_combination h6⟩
end algebra

section graded
variable {n : ℕ} {I : Ideal (Poly n)}

theorem comp_mem (hI : ∀ F ∈ I, ∀ m : ℕ, homogeneousComponent m F ∈ I) (m : ℕ)
    {F : Poly n} (hF : F ∈ I) : homogeneousComponent m F ∈ I :=
  hI F hF m

theorem comp_mul {i : ℕ} (j : ℕ) {f : Poly n} (hf : f.IsHomogeneous i) (g : Poly n) :
    homogeneousComponent (i + j) (g * f) = homogeneousComponent j g * f := by
  classical
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  have h := DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin (n + 1)) ℂ)
    (i := i) (j := j) (a := f) (b := g) hf
  have h1 : ∀ (φ : Poly n) (i : ℕ), (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) ℂ) φ i :
      Poly n) = homogeneousComponent i φ := fun φ i => decomposition.decompose'_apply φ i
  rw [h1, h1] at h
  rw [mul_comm g f, h, mul_comm]

theorem mk_reg {f : Poly n} (h : ∀ a, f * a ∈ I → a ∈ I) :
    ∀ a : Poly n ⧸ I, Ideal.Quotient.mk I f * a = 0 → a = 0 := by
  intro a ha
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at ha
  exact Ideal.Quotient.eq_zero_iff_mem.2 (h a ha)

theorem mem1 {f a : Poly n} : a ∈ I ⊔ Ideal.span {f} ↔
    Ideal.Quotient.mk I f ∣ Ideal.Quotient.mk I a := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  constructor
  · rintro ⟨c, b, hb, rfl⟩
    exact ⟨Ideal.Quotient.mk I c, by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hb, add_zero, map_mul, mul_comm]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq] at hc
    exact ⟨c, _, hc, by ring⟩

theorem mem2 {f g a : Poly n} : a ∈ I ⊔ Ideal.span {f, g} ↔
    ∃ s t, Ideal.Quotient.mk I a = Ideal.Quotient.mk I f * s + Ideal.Quotient.mk I g * t := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨b, hb, c, hc, rfl⟩
    obtain ⟨s, t, rfl⟩ := Ideal.mem_span_pair.1 hc
    exact ⟨Ideal.Quotient.mk I s, Ideal.Quotient.mk I t, by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hb, zero_add, map_add, map_mul, map_mul]; ring⟩
  · rintro ⟨s, t, h⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq] at h
    exact ⟨_, h, f * s + g * t, Ideal.mem_span_pair.2 ⟨s, t, by ring⟩, by ring⟩

theorem lift_eq (hI : ∀ F ∈ I, ∀ m : ℕ, homogeneousComponent m F ∈ I) {m : ℕ}
    {a p q u v : Poly n} (ha : a.IsHomogeneous (m + m)) (hu : u.IsHomogeneous m)
    (hv : v.IsHomogeneous m) (h : a - (p * u - q * v) ∈ I) :
    a - (homogeneousComponent m p * u - homogeneousComponent m q * v) ∈ I := by
  have := comp_mem hI (m + m) h
  rwa [map_sub, map_sub, comp_mul m hu, comp_mul m hv, homogeneousComponent_eq_self ha] at this
end graded

section topology
variable {n : ℕ} {I : Ideal (Poly n)}

theorem quot : IsQuotientMap (pt (I := I)) := isQuotientMap_quotient_mk'

theorem holo_int {U : Set (X I)} (hU : IsOpen U) {c : X I → ℤ} (hc : ContinuousOn c U) :
    Holo U (fun y => (c y : ℂ)) := by
  intro v hv
  refine ⟨fun _ => (c (pt v) : ℂ), analyticAt_const, ?_⟩
  have h1 : ContinuousAt (fun w : Cone I => c (pt w)) v :=
    ContinuousAt.comp (f := pt) (hc.continuousAt (hU.mem_nhds hv)) quot.continuous.continuousAt
  have h2 := h1.eventually (IsOpen.mem_nhds (isOpen_discrete {c (pt v)}) rfl)
  filter_upwards [h2] with w hw
  rw [Set.mem_singleton_iff.1 hw]

theorem int_holo {U : Set (X I)} (hU : IsOpen U) {f : X I → ℂ} (hf : Holo U f) (a : ℂ)
    {N : X I → ℤ} (hN : ∀ y ∈ U, (N y : ℂ) = f y - a) : ContinuousOn N U := by
  rw [quot.continuousOn_isOpen_iff hU]
  intro v hv
  apply ContinuousAt.continuousWithinAt
  rw [Int.isClosedEmbedding_coe_real.isInducing.continuousAt_iff]
  obtain ⟨g, hg, hfg⟩ := hf v hv
  have h1 : ContinuousAt (fun w : Cone I => (g w.1 - a).re) v :=
    Complex.continuous_re.continuousAt.comp
      ((ContinuousAt.comp (f := fun w : Cone I => w.1) hg.continuousAt
        continuous_subtype_val.continuousAt).sub continuousAt_const)
  refine h1.congr ?_
  have hopen : ∀ᶠ w : Cone I in 𝓝 v, pt w ∈ U := (hU.preimage quot.continuous).mem_nhds hv
  filter_upwards [hfg, hopen] with w hw hwU
  rw [← hw, ← hN _ hwU]
  simp

theorem expo (hH : CechH1Zero (Holo (I := I)))
    (hconst : ∀ f : X I → ℂ, Holo Set.univ f → ∃ c, ∀ y, f y = c) :
    CechH1Zero (fun (U : Set (X I)) (c : X I → ℤ) => ContinuousOn c U) := by
  intro ι U hU hcov c hc hcoc
  obtain ⟨b, hb, hbc⟩ := hH ι U hU hcov (fun i j y => (c i j y : ℂ))
    (fun i j => holo_int ((hU i).inter (hU j)) (hc i j))
    (fun i j k y hy => by exact_mod_cast hcoc i j k y hy)
  choose i hi using hcov
  let T : ℂ := 2 * Real.pi * Complex.I
  have hT : T ≠ 0 := Complex.two_pi_I_ne_zero
  have hG : ∀ j y, y ∈ U j → Complex.exp (b (i y) y * T) = Complex.exp (b j y * T) := by
    intro j y hy
    have h1 := hbc j (i y) y ⟨hy, hi y⟩
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨c j (i y) y, by
      change _ = b j y * T + _ * T
      rw [h1]; ring⟩
  obtain ⟨C, hC⟩ := hconst (fun y => Complex.exp (b (i y) y * T)) (by
    intro v _
    obtain ⟨g, hg, hfg⟩ := hb (i (pt v)) v (hi _)
    refine ⟨fun w => Complex.exp (g w * T), (hg.mul analyticAt_const).cexp, ?_⟩
    have hopen : ∀ᶠ w : Cone I in 𝓝 v, pt w ∈ U (i (pt v)) :=
      ((hU _).preimage quot.continuous).mem_nhds (hi (pt v))
    filter_upwards [hfg, hopen] with w hw hwU
    rw [hG _ _ hwU, hw])
  let a : ℂ := Complex.log C / T
  have hex : ∀ j y, ∃ m : ℤ, y ∈ U j → (m : ℂ) = b j y - a := by
    intro j y
    by_cases hy : y ∈ U j
    · have h1 : Complex.exp (b j y * T) = C := by rw [← hG j y hy]; exact hC y
      have hC0 : C ≠ 0 := h1 ▸ Complex.exp_ne_zero _
      have h2 : Complex.exp (b j y * T) = Complex.exp (a * T) := by
        rw [h1, div_mul_cancel₀ _ hT, Complex.exp_log hC0]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      refine ⟨m, fun _ => ?_⟩
      apply mul_right_cancel₀ hT
      rw [sub_mul, hm]
      change (m : ℂ) * T = a * T + m * T - a * T
      ring
    · exact ⟨0, fun h => absurd h hy⟩
  choose N hN using hex
  refine ⟨N, fun j => int_holo (hU j) (hb j) a (hN j), fun j k y hy => ?_⟩
  have h1 := hbc j k y hy
  have h2 : ((c j k y : ℤ) : ℂ) = ((N k y - N j y : ℤ) : ℂ) := by
    rw [h1, Int.cast_sub, hN k y hy.2, hN j y hy.1]; ring
  exact_mod_cast h2

theorem lifting {Y : Type} [TopologicalSpace Y]
    (hH : CechH1Zero (fun (U : Set Y) (c : Y → ℤ) => ContinuousOn c U)) (h : C(Y, Circle)) :
    ∃ θ : C(Y, ℝ), ∀ y, h y = Circle.exp (θ y) := by
  let U : Y → Set Y := fun x => {y | ((h y / h x : Circle) : ℂ) ∈ Complex.slitPlane}
  let t : Y → Y → ℝ := fun x y => Complex.arg ((h y / h x : Circle) : ℂ) + Complex.arg (h x : ℂ)
  have hcontU : ∀ x, Continuous fun y => ((h y / h x : Circle) : ℂ) := fun x =>
    continuous_subtype_val.comp (h.continuous.div' continuous_const)
  have hU : ∀ x, IsOpen (U x) := fun x => Complex.isOpen_slitPlane.preimage (hcontU x)
  have hmem : ∀ x, x ∈ U x := fun x => by
    change ((h x / h x : Circle) : ℂ) ∈ Complex.slitPlane
    rw [div_self', Circle.coe_one]; exact Complex.one_mem_slitPlane
  have ht : ∀ x, ContinuousOn (t x) (U x) := fun x y hy =>
    (((Complex.continuousAt_arg hy).comp (f := fun y => ((h y / h x : Circle) : ℂ))
      (hcontU x).continuousAt).add continuousAt_const).continuousWithinAt
  have hexp : ∀ x y, Circle.exp (t x y) = h y := by
    intro x y
    change Circle.exp (_ + _) = _
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, div_mul_cancel]
  have hex : ∀ x x' y, ∃ m : ℤ, t x' y = t x y + m * (2 * Real.pi) := fun x x' y =>
    Circle.exp_eq_exp.1 ((hexp x' y).trans (hexp x y).symm)
  choose c hc using hex
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨b, hb, hbc⟩ := hH Y U hU (fun y => ⟨y, hmem y⟩) c (by
    intro x x'
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    have h1 : ContinuousOn (fun y => (t x' y - t x y) / (2 * Real.pi)) (U x ∩ U x') :=
      (((ht x').mono Set.inter_subset_right).sub ((ht x).mono Set.inter_subset_left)).div_const _
    refine h1.congr fun y _ => ?_
    change ((c x x' y : ℤ) : ℝ) = (t x' y - t x y) / (2 * Real.pi)
    rw [hc x x' y]; field_simp; ring) (by
    intro x x' x'' y _
    have h1 := hc x x' y
    have h2 := hc x' x'' y
    have h3 := hc x x'' y
    have h4 : ((c x x' y : ℝ) + c x' x'' y) * (2 * Real.pi) = c x x'' y * (2 * Real.pi) := by
      linear_combination h3 - h2 - h1
    exact_mod_cast mul_right_cancel₀ hpi h4)
  let Θ : Y → ℝ := fun y => t y y - b y y * (2 * Real.pi)
  have hΘ : ∀ x y, y ∈ U x → Θ y = t x y - b x y * (2 * Real.pi) := by
    intro x y hy
    have h1 := hbc x y y ⟨hy, hmem y⟩
    have h2 := hc x y y
    change t y y - b y y * (2 * Real.pi) = _
    rw [h2, h1]; push_cast; ring
  refine ⟨⟨Θ, continuous_iff_continuousAt.2 fun x => ?_⟩, fun y => ?_⟩
  · have hn := (hU x).mem_nhds (hmem x)
    have h1 : ContinuousAt (fun y => t x y - (b x y : ℝ) * (2 * Real.pi)) x :=
      ((ht x).continuousAt hn).sub
        ((Int.isClosedEmbedding_coe_real.continuous.continuousAt.comp
          ((hb x).continuousAt hn)).mul continuousAt_const)
    refine h1.congr ?_
    filter_upwards [hn] with y hy
    exact (hΘ x y hy).symm
  · change h y = Circle.exp (t y y - b y y * (2 * Real.pi))
    rw [Circle.exp_sub, hexp, Circle.exp_int_mul_two_pi, div_one]
end topology

end OMA.P_mo_83809

open OMA.P_mo_83809

theorem OMA.solution : type_of% @OMA.S_mo_83809.main := by
  intro n I hI
  refine ⟨?_, fun hH hc => ⟨expo hH hc, lifting (expo hH hc)⟩⟩
  intro d f0 f1 f2 h0 h1 h2 r0 r1 r2 k
  have p0 : (f0 ^ k).IsHomogeneous (k * d) := mul_comm d k ▸ h0.pow k
  have p1 : (f1 ^ k).IsHomogeneous (k * d) := mul_comm d k ▸ h1.pow k
  have p2 : (f2 ^ k).IsHomogeneous (k * d) := mul_comm d k ▸ h2.pow k
  have q0 := mk_reg r0
  have q1 : ∀ a : Poly n ⧸ I, Ideal.Quotient.mk I f0 ∣ Ideal.Quotient.mk I f1 * a →
      Ideal.Quotient.mk I f0 ∣ a := by
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul] at ha
    exact mem1.1 (r1 a (mem1.2 ha))
  have q2 : ∀ a : Poly n ⧸ I, (∃ s t, Ideal.Quotient.mk I f2 * a =
      Ideal.Quotient.mk I f0 * s + Ideal.Quotient.mk I f1 * t) →
      ∃ s t, a = Ideal.Quotient.mk I f0 * s + Ideal.Quotient.mk I f1 * t := by
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_mul] at ha
    exact mem2.1 (r2 a (mem2.2 ha))
  constructor
  · intro a0 a1 ha0 ha1 h
    have h3 : Ideal.Quotient.mk I a0 * Ideal.Quotient.mk I f1 ^ k =
        Ideal.Quotient.mk I a1 * Ideal.Quotient.mk I f0 ^ k := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      exact Ideal.Quotient.eq.2 h
    obtain ⟨q, hq⟩ := dvd2 q0 q1 k k (Ideal.Quotient.mk I a0) ⟨Ideal.Quotient.mk I a1, by
      linear_combination h3⟩
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    have h4 : a0 - q * f0 ^ k ∈ I := by
      apply Ideal.Quotient.eq.1
      rw [hq, map_mul, map_pow, mul_comm]
    have h5 := comp_mem hI (k * d + 0) h4
    rw [map_sub, comp_mul 0 p0, add_zero, homogeneousComponent_eq_self ha0,
      homogeneousComponent_zero] at h5
    refine ⟨_, h5, ?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.1
    apply pow_cancel q0 k
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    have := I.sub_mem (I.mul_mem_right (f1 ^ k) h5) h
    convert this using 1
    ring
  · intro a01 a02 a12 g01 g02 g12 h
    obtain ⟨b0, b1, b2, e1, e2, e3⟩ := cech1 q0 q1 q2 k (Ideal.Quotient.mk I a01)
      (Ideal.Quotient.mk I a02) (Ideal.Quotient.mk I a12) (by
        rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.2 h)
    obtain ⟨b0, rfl⟩ := Ideal.Quotient.mk_surjective b0
    obtain ⟨b1, rfl⟩ := Ideal.Quotient.mk_surjective b1
    obtain ⟨b2, rfl⟩ := Ideal.Quotient.mk_surjective b2
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_sub] at e1 e2 e3
    exact ⟨_, _, _, homogeneousComponent_isHomogeneous _ b0, homogeneousComponent_isHomogeneous _ b1,
      homogeneousComponent_isHomogeneous _ b2, lift_eq hI g01 p0 p1 (Ideal.Quotient.eq.1 e1),
      lift_eq hI g02 p0 p2 (Ideal.Quotient.eq.1 e2), lift_eq hI g12 p1 p2 (Ideal.Quotient.eq.1 e3)⟩
