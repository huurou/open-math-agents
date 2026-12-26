import OMAStatements.S_mo_498573

private abbrev MN (A : Type*) [AddCommGroup A] (n : ℕ) : Type _ :=
  OMA.S_mo_498573.ModN A n

private lemma bidual_zmod (d n : ℕ) [NeZero d] [NeZero n] :
    Function.Bijective (OMA.S_mo_498573.evalModN (ZMod d) n) := by
  let g := Nat.gcd d n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (NeZero.pos n)
  have hgd : g ∣ d := Nat.gcd_dvd_left d n
  have hgn : g ∣ n := Nat.gcd_dvd_right d n
  let q := n / g
  have hgn_mul : g * q = n := Nat.mul_div_cancel' hgn
  have hq_pos : 0 < q := by
    by_contra h
    push_neg at h
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero h
    rw [hq0, mul_zero] at hgn_mul
    exact NeZero.ne n hgn_mul.symm
  -- Canonical character χ₀ : ZMod d →+ ZMod n sending 1 ↦ q
  let χ₀ : ZMod d →+ ZMod n :=
    ZMod.lift d ⟨(nsmulAddMonoidHom q).comp (Int.castAddHom (ZMod n)), by
      simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, nsmulAddMonoidHom_apply,
        nsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm, ZMod.natCast_eq_zero_iff]
      rcases hgd with ⟨d', hd'⟩
      rw [hd']
      exact ⟨d', by rw [← hgn_mul]; ring⟩⟩
  have hχ₀_nat : ∀ k : ℕ, χ₀ (k : ZMod d) = ((k * q : ℕ) : ZMod n) := by
    intro k
    have : χ₀ ((k : ℤ) : ZMod d) = q • ((k : ℤ) : ZMod n) := by
      dsimp only [χ₀]
      rw [ZMod.lift_coe]
      simp [nsmul_eq_mul]
    rw [Int.cast_natCast] at this
    rw [this, nsmul_eq_mul, Int.cast_natCast, mul_comm, ← Nat.cast_mul]
  have hχ₀_one : χ₀ (1 : ZMod d) = (q : ZMod n) := by
    simpa using hχ₀_nat 1
  have hχ₀_ord : g • χ₀ = 0 := by
    ext x
    have hx : x = ((x.val : ℕ) : ZMod d) := (ZMod.natCast_zmod_val x).symm
    change g • χ₀ x = 0
    rw [hx, hχ₀_nat, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨x.val, ?_⟩
    calc g * (x.val * q) = (g * q) * x.val := by ring
      _ = n * x.val := by rw [hgn_mul]
  -- Every character χ : ZMod d →+ ZMod n is a scalar multiple of χ₀
  have hchar_span : ∀ χ : ZMod d →+ ZMod n, ∃ c : ℕ, χ = c • χ₀ := by
    intro χ
    have hd0 : d • χ 1 = 0 := by
      rw [← map_nsmul]
      have : d • (1 : ZMod d) = 0 := by
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
      rw [this, map_zero]
    rw [← ZMod.natCast_zmod_val (χ 1), nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at hd0
    have hq_dvd : q ∣ (χ 1).val := by
      have hcop : Nat.Coprime (d / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
      have h1 : g * q ∣ g * ((d / g) * (χ 1).val) := by
        have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hgd
        rw [hgn_mul, ← mul_assoc, hd_eq]
        exact hd0
      have h2 : q ∣ (d / g) * (χ 1).val := (mul_dvd_mul_iff_left (Nat.ne_of_gt hg_pos)).mp h1
      exact hcop.symm.dvd_of_dvd_mul_left h2
    rcases hq_dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext x
    have hx : x = x.val • (1 : ZMod d) := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [hx, map_nsmul]
    change x.val • χ 1 = c • χ₀ x
    conv_rhs => rw [hx, map_nsmul]
    rw [hχ₀_one, ← ZMod.natCast_zmod_val (χ 1), hc]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  constructor
  · -- Injectivity
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    have ha : χ₀ a = 0 := congrFun (congrArg DFunLike.coe hx) χ₀
    rw [← ZMod.natCast_zmod_val a, hχ₀_nat, ZMod.natCast_eq_zero_iff] at ha
    have hg_dvd : g ∣ a.val := by
      rw [← hgn_mul] at ha
      have ha' : q * g ∣ q * a.val := by
        rw [mul_comm q g, mul_comm q a.val]
        exact ha
      exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hq_pos)).mp ha'
    rcases hg_dvd with ⟨m, hm⟩
    have hbez : (g : ℤ) = (d : ℤ) * Nat.gcdA d n + (n : ℤ) * Nat.gcdB d n :=
      Nat.gcd_eq_gcd_ab d n
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨((m : ℤ) * Nat.gcdB d n : ℤ) • (1 : ZMod d), ?_⟩
    change n • (((m : ℤ) * Nat.gcdB d n : ℤ) • (1 : ZMod d)) = a
    rw [← ZMod.natCast_zmod_val a, hm]
    have hcast : ((g * m : ℕ) : ZMod d) = ((m : ℤ) * (g : ℤ) : ZMod d) := by
      push_cast; ring
    rw [hcast, hbez]
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
    push_cast
    ring
  · -- Surjectivity
    intro Φ
    have hgΦ : g • Φ χ₀ = 0 := by
      rw [← map_nsmul, hχ₀_ord, map_zero]
    rw [← ZMod.natCast_zmod_val (Φ χ₀), nsmul_eq_mul, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at hgΦ
    have hq_dvd : q ∣ (Φ χ₀).val := by
      rcases hgΦ with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      have h1 : g * (Φ χ₀).val = g * (q * r) := by
        calc g * (Φ χ₀).val = n * r := hr
          _ = (g * q) * r := by rw [← hgn_mul]
          _ = g * (q * r) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    rcases hq_dvd with ⟨r, hr⟩
    refine ⟨QuotientAddGroup.mk (r : ZMod d), ?_⟩
    ext χ
    obtain ⟨c, rfl⟩ := hchar_span χ
    change (c • χ₀) (r : ZMod d) = Φ (c • χ₀)
    rw [map_nsmul]
    change c • χ₀ (r : ZMod d) = c • Φ χ₀
    rw [hχ₀_nat, ← ZMod.natCast_zmod_val (Φ χ₀), hr, mul_comm q r]

private lemma bidual_pi {ι : Type*} [Fintype ι] (F : ι → Type*)
    [∀ i, AddCommGroup (F i)] (n : ℕ)
    (hF : ∀ i, Function.Bijective (OMA.S_mo_498573.evalModN (F i) n)) :
    Function.Bijective (OMA.S_mo_498573.evalModN (∀ i, F i) n) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hf : ∀ i, (QuotientAddGroup.mk (f i) : MN (F i) n) = 0 := by
      intro i
      apply (hF i).1
      ext χ
      have h := congrFun (congrArg DFunLike.coe hx) (χ.comp (Pi.evalAddMonoidHom F i))
      rw [map_zero]
      exact h
    rw [QuotientAddGroup.eq_zero_iff]
    have hmem : ∀ i, ∃ g : F i, n • g = f i := fun i =>
      (QuotientAddGroup.eq_zero_iff _).mp (hf i)
    choose g hg using hmem
    refine ⟨g, ?_⟩
    ext i
    exact hg i
  · intro Φ
    have hcomp : ∀ i, ∃ x : MN (F i) n, OMA.S_mo_498573.evalModN (F i) n x =
        { toFun := fun χ => Φ (χ.comp (Pi.evalAddMonoidHom F i))
          map_zero' := by
            have : (0 : F i →+ ZMod n).comp (Pi.evalAddMonoidHom F i) = 0 := by ext; rfl
            rw [this, map_zero]
          map_add' := fun χ₁ χ₂ => by
            have : (χ₁ + χ₂).comp (Pi.evalAddMonoidHom F i) =
                χ₁.comp (Pi.evalAddMonoidHom F i) + χ₂.comp (Pi.evalAddMonoidHom F i) := by
              ext; rfl
            rw [this, map_add] } := fun i => (hF i).2 _
    choose x hx using hcomp
    have hrep : ∀ i, ∃ a : F i, (QuotientAddGroup.mk a : MN (F i) n) = x i := fun i =>
      QuotientAddGroup.mk_surjective (x i)
    choose a ha using hrep
    refine ⟨QuotientAddGroup.mk a, ?_⟩
    ext χ
    have hsplit : χ = ∑ i : ι, (χ.comp (AddMonoidHom.single F i)).comp
        (Pi.evalAddMonoidHom F i) := by
      apply AddMonoidHom.ext
      intro f
      rw [AddMonoidHom.finsetSum_apply]
      have hf : f = ∑ i : ι, Pi.single i (f i) := by
        ext j
        rw [Finset.sum_apply]
        simp [Pi.single_apply]
      conv_lhs => rw [hf, map_sum]
      rfl
    change χ a = Φ χ
    conv_rhs => rw [hsplit, map_sum]
    have hterm : ∀ i : ι, Φ ((χ.comp (AddMonoidHom.single F i)).comp (Pi.evalAddMonoidHom F i)) =
        χ (Pi.single i (a i)) := by
      intro i
      have h := congrFun (congrArg DFunLike.coe (hx i)) (χ.comp (AddMonoidHom.single F i))
      rw [← ha i] at h
      exact h.symm
    simp_rw [hterm]
    rw [← map_sum]
    congr 1
    ext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]

private lemma bidual_equiv {G H : Type*} [AddCommGroup G] [AddCommGroup H] (n : ℕ)
    (e : G ≃+ H) (hG : Function.Bijective (OMA.S_mo_498573.evalModN G n)) :
    Function.Bijective (OMA.S_mo_498573.evalModN H n) := by
  let f : MN G n →+ MN H n := OMA.S_mo_498573.mapModN n e.toAddMonoidHom
  let g : MN H n →+ MN G n := OMA.S_mo_498573.mapModN n e.symm.toAddMonoidHom
  have hfg : ∀ y : MN H n, f (g y) = y := by
    intro y
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective y
    change QuotientAddGroup.mk (e (e.symm h)) = QuotientAddGroup.mk h
    simp
  have hcomm : ∀ x : MN G n, ∀ ψ : H →+ ZMod n,
      OMA.S_mo_498573.evalModN H n (f x) ψ =
        OMA.S_mo_498573.evalModN G n x (ψ.comp e.toAddMonoidHom) := by
    intro x ψ
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y hy
    rw [← hfg y]
    have hx : OMA.S_mo_498573.evalModN G n (g y) = 0 := by
      ext χ
      have h := congrFun (congrArg DFunLike.coe hy) (χ.comp e.symm.toAddMonoidHom)
      rw [← hfg y] at h
      rw [hcomm] at h
      have hcomp : (χ.comp e.symm.toAddMonoidHom).comp e.toAddMonoidHom = χ := by
        ext a; simp
      rw [hcomp] at h
      exact h
    have hg0 : g y = 0 := hG.1 (by simpa using hx)
    rw [hg0, map_zero]
  · intro Φ
    let Ψ : (G →+ ZMod n) →+ ZMod n :=
      { toFun := fun χ => Φ (χ.comp e.symm.toAddMonoidHom)
        map_zero' := by
          have : (0 : G →+ ZMod n).comp e.symm.toAddMonoidHom = 0 := by ext; rfl
          rw [this, map_zero]
        map_add' := fun χ₁ χ₂ => by
          have : (χ₁ + χ₂).comp e.symm.toAddMonoidHom =
              χ₁.comp e.symm.toAddMonoidHom + χ₂.comp e.symm.toAddMonoidHom := by ext; rfl
          rw [this, map_add] }
    obtain ⟨x, hx⟩ := hG.2 Ψ
    refine ⟨f x, ?_⟩
    ext ψ
    rw [hcomm]
    have h := congrFun (congrArg DFunLike.coe hx) (ψ.comp e.toAddMonoidHom)
    have hcomp : (ψ.comp e.toAddMonoidHom).comp e.symm.toAddMonoidHom = ψ := by
      ext b; simp
    have hΨ : Ψ (ψ.comp e.toAddMonoidHom) = Φ ψ := by
      change Φ ((ψ.comp e.toAddMonoidHom).comp e.symm.toAddMonoidHom) = Φ ψ
      rw [hcomp]
    rw [h, hΨ]

private lemma bidual_finite (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] :
    Function.Bijective (OMA.S_mo_498573.evalModN G n) := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  obtain ⟨ι, hι, p, hp, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (G := G)
  haveI : Fintype ι := hι
  let e' : G ≃+ ∀ i : ι, ZMod (p i) :=
    e.trans (DirectSum.addEquivProd _)
  refine bidual_equiv n e'.symm ?_
  refine bidual_pi (fun i => ZMod (p i)) n fun i => ?_
  haveI : NeZero (p i) := ⟨(hp i).ne_zero⟩
  exact bidual_zmod (p i) n

theorem OMA.solution : type_of% @OMA.S_mo_498573.main := by
  refine ⟨?_, bidual_finite, ?_⟩
  · -- (1) Bockstein exact sequence
    intro A E B _ _ _ n q d hq hd hb
    have hker : (nsmulAddMonoidHom n : A →+ A).range ≤ q.ker := by
      rintro _ ⟨x, rfl⟩
      exact (hq _).mpr ⟨x, rfl⟩
    let qbar : MN A n →+ E := QuotientAddGroup.lift _ q hker
    have hinj : Function.Injective qbar := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      change q a = 0 at hx
      rw [QuotientAddGroup.eq_zero_iff]
      exact (hq a).mp hx
    have hrange : qbar.range = d.ker := by
      ext e
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
        change d (q a) = 0
        exact (hd (q a)).mpr ⟨a, rfl⟩
      · intro he
        obtain ⟨a, rfl⟩ := (hd e).mp he
        exact ⟨QuotientAddGroup.mk a, rfl⟩
    have hsurj_d : ∀ b : B, n • b = 0 → ∃ e : E, d e = b := fun b hbn =>
      (hb b).mp hbn
    refine ⟨qbar, hinj, hrange, hsurj_d, ?_⟩
    intro hBn
    refine ⟨hinj, fun e => ?_⟩
    have hde : d e = 0 := hBn (d e) ((hb (d e)).mpr ⟨e, rfl⟩)
    have hmem : e ∈ qbar.range := by
      rw [hrange]
      exact hde
    exact hmem
  · -- (3) Reciprocity compatibility and dual-of-reciprocity identity
    intro A G _ _ _ n _ r
    refine ⟨fun a χ => rfl, fun χ a => rfl, ?_⟩
    have hbij_ev := bidual_finite G n
    constructor
    · intro h
      exact (Function.Bijective.of_comp_iff' hbij_ev _).mp h
    · intro h
      exact hbij_ev.comp h
