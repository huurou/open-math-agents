import OMAStatements.S_mo_374140

namespace OMA.P_mo_374140

open OMA.S_mo_374140 TensorProduct MulOpposite

section general
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

lemma act (a : A) (b : Aᵐᵒᵖ) (x : A) : (a ⊗ₜ[k] b : A ⊗[k] Aᵐᵒᵖ) • x = (a * (x : A) * b.unop : A) :=
  AlgHom.mulLeftRight_apply k A a b x

/-- An additive map which commutes with pure tensors is linear. -/
def mkLin {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module (A ⊗[k] Aᵐᵒᵖ) X] [Module (A ⊗[k] Aᵐᵒᵖ) Y] (g : X →+ Y)
    (h : ∀ (a : A) (b : Aᵐᵒᵖ) (x : X), g ((a ⊗ₜ[k] b : A ⊗[k] Aᵐᵒᵖ) • x) = (a ⊗ₜ[k] b : A ⊗[k] Aᵐᵒᵖ) • g x) :
    X →ₗ[A ⊗[k] Aᵐᵒᵖ] Y where
  toFun := g
  map_add' := g.map_add
  map_smul' r x := by
    induction r using TensorProduct.induction_on with
    | zero => exact (congrArg g (zero_smul (A ⊗[k] Aᵐᵒᵖ) x)).trans (g.map_zero.trans (zero_smul (A ⊗[k] Aᵐᵒᵖ) (g x)).symm)
    | tmul a b => exact h a b x
    | add r s hr hs => simp only [RingHom.id_apply] at hr hs ⊢; rw [add_smul, map_add, hr, hs, add_smul]

lemma diag_finite : Module.Finite (A ⊗[k] Aᵐᵒᵖ) A := by
  refine ⟨⟨{(1 : A)}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  rw [Finset.coe_singleton, Submodule.mem_span_singleton]
  refine ⟨(x : A) ⊗ₜ 1, ?_⟩
  rw [act]; simp

end general

section kron
variable {k : Type} [Field k] {m : ℕ}

lemma ext' {k : Type} {m : ℕ} {x y : Kronecker k m} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : ∀ i, x.v i = y.v i) : x = y := by
  cases x; cases y; simp only [Kronecker.mk.injEq]; exact ⟨h1, h2, funext h3⟩

@[simp] lemma zero_a : (0 : Kronecker k m).a = 0 := rfl
@[simp] lemma zero_b : (0 : Kronecker k m).b = 0 := rfl
@[simp] lemma zero_v (i : Fin m) : (0 : Kronecker k m).v i = 0 := rfl
@[simp] lemma one_a : (1 : Kronecker k m).a = 1 := rfl
@[simp] lemma one_b : (1 : Kronecker k m).b = 1 := rfl
@[simp] lemma one_v (i : Fin m) : (1 : Kronecker k m).v i = 0 := rfl
@[simp] lemma add_a (x y : Kronecker k m) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Kronecker k m) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_v (x y : Kronecker k m) (i : Fin m) : (x + y).v i = x.v i + y.v i := rfl
@[simp] lemma neg_a (x : Kronecker k m) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Kronecker k m) : (-x).b = -x.b := rfl
@[simp] lemma neg_v (x : Kronecker k m) (i : Fin m) : (-x).v i = -x.v i := rfl
@[simp] lemma smul_a (c : k) (x : Kronecker k m) : (c • x).a = c * x.a := rfl
@[simp] lemma smul_b (c : k) (x : Kronecker k m) : (c • x).b = c * x.b := rfl
@[simp] lemma smul_v (c : k) (x : Kronecker k m) (i : Fin m) : (c • x).v i = c * x.v i := rfl
@[simp] lemma mul_a (x y : Kronecker k m) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_b (x y : Kronecker k m) : (x * y).b = x.b * y.b := rfl
@[simp] lemma mul_v (x y : Kronecker k m) (i : Fin m) : (x * y).v i = x.a * y.v i + x.v i * y.b := rfl

abbrev T (k : Type) (m : ℕ) := Kronecker k m
abbrev R (k : Type) [Field k] (m : ℕ) := T k m ⊗[k] (T k m)ᵐᵒᵖ

/-- A subset of the algebra which is a two-sided ideal, as a sub-bimodule. -/
def sub (S : AddSubgroup (T k m)) (h : ∀ a x b : T k m, x ∈ S → a * x * b ∈ S) : Submodule (R k m) (T k m) where
  carrier := {x | (x : T k m) ∈ S}
  add_mem' := S.add_mem
  zero_mem' := S.zero_mem
  smul_mem' r x hx := by
    induction r using TensorProduct.induction_on with
    | zero => exact (congrArg (· ∈ S) (zero_smul (R k m) x)).mpr S.zero_mem
    | tmul a b => rw [act]; exact h _ _ _ hx
    | add r s hr hs => rw [add_smul]; exact S.add_mem hr hs

def I1 (k : Type) [Field k] (m : ℕ) : Submodule (R k m) (T k m) :=
  sub { carrier := {x | x.b = 0}, add_mem' := fun {x y} hx hy => by simp_all, zero_mem' := by simp,
        neg_mem' := fun {x} hx => (neg_eq_zero.2 hx : -x.b = 0) }
    (fun a x b hx => by have hx : x.b = 0 := hx; show (a * x * b).b = 0; simp [hx])

def I2 (k : Type) [Field k] (m : ℕ) : Submodule (R k m) (T k m) :=
  sub { carrier := {x | x.a = 0}, add_mem' := fun {x y} hx hy => by simp_all, zero_mem' := by simp,
        neg_mem' := fun {x} hx => (neg_eq_zero.2 hx : -x.a = 0) }
    (fun a x b hx => by have hx : x.a = 0 := hx; show (a * x * b).a = 0; simp [hx])

lemma mem1 (x : T k m) : x ∈ I1 k m ↔ (x : T k m).b = 0 := Iff.rfl
lemma mem2 (x : T k m) : x ∈ I2 k m ↔ (x : T k m).a = 0 := Iff.rfl

def e1 : T k m := ⟨1, 0, 0⟩
def e2 : T k m := ⟨0, 1, 0⟩
def ev (i : Fin m) : T k m := ⟨0, 0, Pi.single i 1⟩

@[simp] lemma e1a : (e1 : T k m).a = 1 := rfl
@[simp] lemma e1b : (e1 : T k m).b = 0 := rfl
@[simp] lemma e1v (i : Fin m) : (e1 : T k m).v i = 0 := rfl
@[simp] lemma e2a : (e2 : T k m).a = 0 := rfl
@[simp] lemma e2b : (e2 : T k m).b = 1 := rfl
@[simp] lemma e2v (i : Fin m) : (e2 : T k m).v i = 0 := rfl

lemma proj1 : Module.Finite (R k m) (I1 k m) ∧ Module.Projective (R k m) (I1 k m) := by
  let g : I1 k m →+ R k m :=
    { toFun := fun x => (e1 : T k m) ⊗ₜ op x.1
      map_zero' := by show (e1 : T k m) ⊗ₜ[k] op (0 : T k m) = 0; rw [op_zero, tmul_zero]
      map_add' := fun x y => by
        show (e1 : T k m) ⊗ₜ[k] op (x.1 + y.1) = _
        rw [op_add, tmul_add] }
  let s : I1 k m →ₗ[R k m] R k m := mkLin g (by
    intro a b x
    show (e1 : T k m) ⊗ₜ[k] op (((a ⊗ₜ[k] b : R k m) • x.1 : T k m) : T k m) = (a ⊗ₜ[k] b) * ((e1 : T k m) ⊗ₜ[k] op x.1)
    rw [act, Algebra.TensorProduct.tmul_mul_tmul]
    have h1 : a * e1 = a.a • (e1 : T k m) := ext' (by simp) (by simp) (fun i => by simp)
    have hx : x.1.b = 0 := x.2
    have h2 : a * x.1 * b.unop = a.a • (x.1 * b.unop) :=
      ext' (by simp; ring) (by simp [hx]) (fun i => by simp [hx]; ring)
    rw [h1, h2, op_smul, tmul_smul, smul_tmul', op_mul, op_unop])
  let x0 : I1 k m := ⟨(e1 : T k m), (mem1 _).2 rfl⟩
  let p : R k m →ₗ[R k m] I1 k m := LinearMap.toSpanSingleton _ _ x0
  have hps : p.comp s = LinearMap.id := by
    ext x
    show (((e1 : T k m) ⊗ₜ[k] op x.1 : R k m) • (e1 : T k m) : T k m) = x.1
    rw [act]
    have hx : x.1.b = 0 := x.2
    exact ext' (by simp) (by simp [hx]) (fun i => by simp)
  exact ⟨Module.Finite.of_surjective p fun x => ⟨s x, LinearMap.congr_fun hps x⟩, Module.Projective.of_split s p hps⟩

lemma proj2 : Module.Finite (R k m) (I2 k m) ∧ Module.Projective (R k m) (I2 k m) := by
  let g : I2 k m →+ R k m :=
    { toFun := fun x => x.1 ⊗ₜ op (e2 : T k m)
      map_zero' := by show (0 : T k m) ⊗ₜ[k] op (e2 : T k m) = 0; rw [zero_tmul]
      map_add' := fun x y => by
        show (x.1 + y.1) ⊗ₜ[k] op (e2 : T k m) = _
        rw [add_tmul] }
  let s : I2 k m →ₗ[R k m] R k m := mkLin g (by
    intro a b x
    show (((a ⊗ₜ[k] b : R k m) • x.1 : T k m) : T k m) ⊗ₜ[k] op (e2 : T k m) = (a ⊗ₜ[k] b) * (x.1 ⊗ₜ[k] op (e2 : T k m))
    rw [act, Algebra.TensorProduct.tmul_mul_tmul]
    have h1 : b * op e2 = b.unop.b • op (e2 : T k m) :=
      unop_injective (ext' (by simp) (by simp) (fun i => by simp))
    have hx : x.1.a = 0 := x.2
    have h2 : a * x.1 * b.unop = b.unop.b • (a * x.1) :=
      ext' (by simp [hx]) (by simp; ring) (fun i => by simp [hx]; ring)
    rw [h1, h2, tmul_smul, smul_tmul'])
  let x0 : I2 k m := ⟨(e2 : T k m), (mem2 _).2 rfl⟩
  let p : R k m →ₗ[R k m] I2 k m := LinearMap.toSpanSingleton _ _ x0
  have hps : p.comp s = LinearMap.id := by
    ext x
    show ((x.1 ⊗ₜ[k] op (e2 : T k m) : R k m) • (e2 : T k m) : T k m) = x.1
    rw [act]
    have hx : x.1.a = 0 := x.2
    exact ext' (by simp [hx]) (by simp) (fun i => by simp)
  exact ⟨Module.Finite.of_surjective p fun x => ⟨s x, LinearMap.congr_fun hps x⟩, Module.Projective.of_split s p hps⟩

lemma sum_v (f : Fin m → T k m) (i : Fin m) : (∑ j, f j).v i = ∑ j, (f j).v i := by
  let φ : T k m →+ k := { toFun := fun x => x.v i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum φ f _
lemma sum_a (f : Fin m → T k m) : (∑ j, f j).a = ∑ j, (f j).a := by
  let φ : T k m →+ k := { toFun := fun x => x.a, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum φ f _
lemma sum_b (f : Fin m → T k m) : (∑ j, f j).b = ∑ j, (f j).b := by
  let φ : T k m →+ k := { toFun := fun x => x.b, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum φ f _

lemma proj12 : Module.Finite (R k m) ↥(I1 k m ⊓ I2 k m) ∧ Module.Projective (R k m) ↥(I1 k m ⊓ I2 k m) := by
  let g : ↥(I1 k m ⊓ I2 k m) →+ (Fin m → R k m) :=
    { toFun := fun x i => x.1.v i • ((e1 : T k m) ⊗ₜ[k] op (e2 : T k m))
      map_zero' := by funext i; exact zero_smul k _
      map_add' := fun x y => by funext i; exact add_smul _ _ _ }
  let s : ↥(I1 k m ⊓ I2 k m) →ₗ[R k m] (Fin m → R k m) := mkLin g (by
    intro a b x
    funext i
    show (((a ⊗ₜ[k] b : R k m) • x.1 : T k m) : T k m).v i • ((e1 : T k m) ⊗ₜ[k] op (e2 : T k m))
      = (a ⊗ₜ[k] b) * (x.1.v i • ((e1 : T k m) ⊗ₜ[k] op (e2 : T k m)))
    rw [act, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
    have h0 : b * op e2 = b.unop.b • op (e2 : T k m) :=
      unop_injective (ext' (by simp) (by simp) (fun i => by simp))
    have h1 : a * e1 = a.a • (e1 : T k m) := ext' (by simp) (by simp) (fun i => by simp)
    have hx : x.1.a = 0 := x.2.2
    have hx' : x.1.b = 0 := x.2.1
    have h2 : (a * x.1 * b.unop).v i = x.1.v i * (b.unop.b * a.a) := by simp [hx, hx']; ring
    rw [h0, h1, h2, tmul_smul, ← smul_tmul', smul_smul, smul_smul, mul_assoc])
  let x0 : Fin m → ↥(I1 k m ⊓ I2 k m) := fun i => ⟨(ev i : T k m), rfl, rfl⟩
  let p : (Fin m → R k m) →ₗ[R k m] ↥(I1 k m ⊓ I2 k m) := Fintype.linearCombination (R k m) x0
  have hps : p.comp s = LinearMap.id := by
    ext x
    have hx : x.1.a = 0 := x.2.2
    have hx' : x.1.b = 0 := x.2.1
    show ((Fintype.linearCombination (R k m) x0 (s x) : ↥(I1 k m ⊓ I2 k m)) : T k m) = x.1
    rw [Fintype.linearCombination_apply, AddSubmonoidClass.coe_finsetSum]
    have h1 : ∀ i, ((s x i • x0 i : ↥(I1 k m ⊓ I2 k m)) : T k m) = (x.1.v i • ev i : T k m) := by
      intro i
      show (x.1.v i • ((e1 : T k m) ⊗ₜ[k] op (e2 : T k m)) : R k m) • (ev i : T k m) = _
      rw [smul_tmul', act]
      exact ext' (by simp [ev]) (by simp [ev]) (fun j => by simp [ev])
    simp only [h1]
    refine ext' ((sum_a _).trans ?_) ((sum_b _).trans ?_) (fun j => (sum_v _ j).trans ?_)
    · rw [hx]; exact Finset.sum_eq_zero fun i _ => by simp [ev]
    · rw [hx']; exact Finset.sum_eq_zero fun i _ => by simp [ev]
    · simp [ev, Pi.single_apply]
  exact ⟨Module.Finite.of_surjective p fun x => ⟨s x, LinearMap.congr_fun hps x⟩, Module.Projective.of_split s p hps⟩

/-- The map from the sum of the two ideals to the algebra. -/
noncomputable def cov (k : Type) [Field k] (m : ℕ) : (I1 k m × I2 k m) →ₗ[R k m] T k m := (I1 k m).subtype.coprod (I2 k m).subtype

lemma cov_apply (x : I1 k m × I2 k m) : cov k m x = x.1.1 + x.2.1 := by simp [cov]

lemma cov_surj : Function.Surjective (cov k m) := by
  intro x
  let y : T k m := ⟨0, x.b, 0⟩
  let z : T k m := ⟨x.a, 0, x.v⟩
  refine ⟨(⟨z, rfl⟩, ⟨y, rfl⟩), ?_⟩
  rw [cov_apply]
  exact ext' (add_zero _) (zero_add _) (fun i => add_zero _)

/-- The kernel is the intersection of the two ideals. -/
noncomputable def kerEquiv : ↥(I1 k m ⊓ I2 k m) ≃ₗ[R k m] LinearMap.ker (cov k m) where
  toFun x := ⟨(⟨x.1, x.2.1⟩, -⟨x.1, x.2.2⟩), by rw [LinearMap.mem_ker, cov_apply]; exact add_neg_cancel _⟩
  invFun y := ⟨y.1.1.1, y.1.1.2, by
    have h := y.2
    rw [LinearMap.mem_ker, cov_apply] at h
    rw [eq_neg_of_add_eq_zero_left h]
    exact (I2 k m).neg_mem y.1.2.2⟩
  map_add' x y := Subtype.ext (Prod.ext rfl (Subtype.ext (neg_add x.1 y.1)))
  map_smul' r x := Subtype.ext (Prod.ext rfl (Subtype.ext (smul_neg r x.1).symm))
  left_inv x := rfl
  right_inv y := by
    have h := y.2
    rw [LinearMap.mem_ker, cov_apply] at h
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact (eq_neg_of_add_eq_zero_right h).symm

lemma kron_res : HasPerfectResolution (R k m) 1 (T k m) := by
  obtain ⟨a1, b1⟩ := proj1 (k := k) (m := m)
  obtain ⟨a2, b2⟩ := proj2 (k := k) (m := m)
  obtain ⟨a3, b3⟩ := proj12 (k := k) (m := m)
  exact ⟨I1 k m × I2 k m, inferInstance, inferInstance, cov k m, inferInstance, inferInstance, cov_surj,
    Module.Finite.equiv kerEquiv, Module.Projective.of_equiv kerEquiv⟩

lemma kron_finite : Module.Finite k (T k m) := by
  let φ : (k × k × (Fin m → k)) →ₗ[k] T k m :=
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective φ fun x => ⟨(x.a, x.b, x.v), rfl⟩

lemma kron_not (hm : 0 < m) : ¬ UnderivedFullyDualizable k (T k m) := by
  rintro ⟨_, h⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (cov k m) LinearMap.id cov_surj
  have h1 : cov k m (s (1 : T k m)) = (1 : T k m) := LinearMap.congr_fun hs _
  let x : T k m := (s (1 : T k m)).1.1
  let y : T k m := (s (1 : T k m)).2.1
  have hx : x.b = 0 := (s (1 : T k m)).1.2
  have hy : y.a = 0 := (s (1 : T k m)).2.2
  have hxy : x + y = 1 := by rw [cov_apply] at h1; exact h1
  have comm : ∀ t : T k m, t * x = x * t := by
    intro t
    have e : (t ⊗ₜ[k] 1 : R k m) • (1 : T k m) = (1 ⊗ₜ[k] op t : R k m) • (1 : T k m) := by
      rw [act, act]; simp
    have e' := congrArg (fun p => (s p).1.1) e
    simp only [map_smul] at e'
    have l : ∀ r : R k m, (r • s (1 : T k m)).1.1 = r • x := fun r => rfl
    rw [l, l, act, act] at e'
    simpa using e'
  have xa : x.a = 1 := by
    have := congrArg (fun z : T k m => z.a) hxy
    simpa [hy] using this
  have c := congrArg (fun z : T k m => z.v ⟨0, hm⟩) (comm (ev ⟨0, hm⟩))
  simp [ev, hx, xa] at c

end kron

section loc
variable {k A : Type} [Field k] [CommRing A] [Nontrivial A] [Algebra k A]

lemma scalar_nil (h : ∀ a : A, ∃ c : k, IsNilpotent (a - algebraMap k A c)) (r : A ⊗[k] Aᵐᵒᵖ) :
    ∃ c : k, IsNilpotent (r - algebraMap k (A ⊗[k] Aᵐᵒᵖ) c) := by
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a b =>
    obtain ⟨c, hc⟩ := h a
    obtain ⟨d, hd⟩ := h b.unop
    refine ⟨c * d, ?_⟩
    have e1 : IsNilpotent (a ⊗ₜ[k] (1 : Aᵐᵒᵖ) - algebraMap k (A ⊗[k] Aᵐᵒᵖ) c) := by
      have := hc.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] Aᵐᵒᵖ)
      rwa [map_sub, AlgHom.commutes] at this
    have e2 : IsNilpotent ((1 : A) ⊗ₜ[k] b - algebraMap k (A ⊗[k] Aᵐᵒᵖ) d) := by
      have hd' : IsNilpotent (b - algebraMap k Aᵐᵒᵖ d) := by
        obtain ⟨n, hn⟩ := hd
        exact ⟨n, unop_injective (by rw [unop_pow]; exact hn)⟩
      have := hd'.map (Algebra.TensorProduct.includeRight : Aᵐᵒᵖ →ₐ[k] A ⊗[k] Aᵐᵒᵖ)
      rwa [map_sub, AlgHom.commutes] at this
    have e3 : a ⊗ₜ[k] b - algebraMap k (A ⊗[k] Aᵐᵒᵖ) (c * d) =
        (a ⊗ₜ[k] (1 : Aᵐᵒᵖ) - algebraMap k (A ⊗[k] Aᵐᵒᵖ) c) * ((1 : A) ⊗ₜ[k] b) +
        algebraMap k (A ⊗[k] Aᵐᵒᵖ) c * ((1 : A) ⊗ₜ[k] b - algebraMap k (A ⊗[k] Aᵐᵒᵖ) d) := by
      have : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[k] b) := by simp
      rw [this, map_mul]; ring
    rw [e3]
    exact (Commute.all _ _).isNilpotent_add ((Commute.all _ _).isNilpotent_mul_right e1) ((Commute.all _ _).isNilpotent_mul_left e2)
  | add r s hr hs =>
    obtain ⟨c, hc⟩ := hr
    obtain ⟨d, hd⟩ := hs
    refine ⟨c + d, ?_⟩
    have : r + s - algebraMap k (A ⊗[k] Aᵐᵒᵖ) (c + d) =
      (r - algebraMap k (A ⊗[k] Aᵐᵒᵖ) c) + (s - algebraMap k (A ⊗[k] Aᵐᵒᵖ) d) := by rw [map_add]; ring
    rw [this]; exact (Commute.all _ _).isNilpotent_add hc hd

lemma loc_env [Module.Finite k A] (h : ∀ a : A, ∃ c : k, IsNilpotent (a - algebraMap k A c)) : IsLocalRing (A ⊗[k] Aᵐᵒᵖ) := by
  have : Module.Finite k Aᵐᵒᵖ := Module.Finite.equiv (opLinearEquiv k)
  have : Nontrivial (A ⊗[k] Aᵐᵒᵖ) := by
    apply Module.nontrivial_of_finrank_pos (R := k)
    rw [Module.finrank_tensorProduct]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  refine .of_isUnit_or_isUnit_one_sub_self fun r => ?_
  obtain ⟨c, hc⟩ := scalar_nil h r
  by_cases h0 : c = 0
  · right
    rw [h0, map_zero, sub_zero] at hc
    exact hc.isUnit_one_sub
  · left
    have h1 : IsUnit (algebraMap k (A ⊗[k] Aᵐᵒᵖ) c) := (IsUnit.mk0 c h0).map _
    have := hc.isUnit_add_left_of_commute h1 (Commute.all _ _)
    simpa using this

/-- Over a local ring R which is finite over k, the dimension of R divides the dimension of each module with a perfect resolution. -/
lemma dvd (R : Type) [CommRing R] [IsLocalRing R] [Algebra k R] [Module.Finite k R] (n : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M], HasPerfectResolution R n M →
      Module.finrank k R ∣ Module.finrank k M := by
  have free : ∀ (P : Type) [AddCommGroup P] [Module R P] [Module k P] [IsScalarTower k R P], Module.Finite R P → Module.Projective R P →
      Module.finrank k R ∣ Module.finrank k P := by
    intro P _ _ _ _ h1 h2
    have : Module.Free R P := Module.free_of_flat_of_isLocalRing
    exact ⟨_, (Module.finrank_mul_finrank k R P).symm⟩
  induction n with
  | zero => intro M _ _ _ _ h; exact free M h.1 h.2
  | succ n ih =>
    intro M _ _ _ _ h
    obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := h
    let : Module k P := Module.compHom P (algebraMap k R)
    have : IsScalarTower k R P := .of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite k P := Module.Finite.trans R P
    have e1 := free P h1 h2
    have e2 := ih (LinearMap.ker f) h4
    have e3 := LinearMap.finrank_range_add_finrank_ker (f.restrictScalars k)
    have e4 : LinearMap.range (f.restrictScalars k) = ⊤ := LinearMap.range_eq_top.2 h3
    rw [e4, finrank_top] at e3
    have e5 : Module.finrank k (LinearMap.ker (f.restrictScalars k)) = Module.finrank k (LinearMap.ker f) := rfl
    rw [e5] at e3
    exact (Nat.dvd_add_left e2).1 (e3 ▸ e1)

lemma local_case (h : ∀ a : A, ∃ c : k, IsNilpotent (a - algebraMap k A c)) (hA : DerivedFullyDualizable k A) :
    Function.Bijective (algebraMap k A) := by
  obtain ⟨h1, n, h2⟩ := hA
  have := loc_env h
  let : Module k A := inferInstanceAs (Module k A)
  have : IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) A := .of_algebraMap_smul fun c x => by
    have e : algebraMap k (A ⊗[k] Aᵐᵒᵖ) c = algebraMap k A c ⊗ₜ[k] (1 : Aᵐᵒᵖ) := rfl
    rw [e, act (k := k) (A := A)]
    show algebraMap k A c * x * 1 = _
    rw [mul_one]; exact (Algebra.smul_def c (x : A)).symm
  have : Module.Finite k Aᵐᵒᵖ := Module.Finite.equiv (opLinearEquiv k)
  have h3 := dvd (k := k) (A ⊗[k] Aᵐᵒᵖ) n A h2
  have h4 : Module.finrank k A = Module.finrank k A := rfl
  have h5 : Module.finrank k Aᵐᵒᵖ = Module.finrank k A := (opLinearEquiv k).finrank_eq.symm
  rw [Module.finrank_tensorProduct, h4, h5] at h3
  have h6 : 0 < Module.finrank k A := Module.finrank_pos
  have h7 : Module.finrank k A = 1 := by
    have := Nat.le_of_dvd h6 h3
    nlinarith
  refine ⟨(algebraMap k A).injective, fun a => ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : A) one_ne_zero).1 h7 a
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one, hc]⟩

end loc

lemma dual_case (k : Type) [Field k] : Module.Finite k (DualNumber k) ∧ ¬ DerivedFullyDualizable k (DualNumber k) := by
  refine ⟨inferInstanceAs (Module.Finite k (k × k)), fun h => ?_⟩
  have h1 := local_case (k := k) (A := DualNumber k) (fun a => ⟨a.fst, 2, by
    ext
    · simp [pow_two, TrivSqZeroExt.algebraMap_eq_inl]
    · simp [pow_two, TrivSqZeroExt.algebraMap_eq_inl]⟩) h
  obtain ⟨c, hc⟩ := h1.2 DualNumber.eps
  have := congrArg TrivSqZeroExt.snd hc
  simp [TrivSqZeroExt.algebraMap_eq_inl] at this

lemma sep_smooth (k A : Type) [Field k] [Ring A] [Algebra k A] (h : UnderivedFullyDualizable k A) : DerivedFullyDualizable k A :=
  ⟨h.1, 0, diag_finite, h.2⟩

end OMA.P_mo_374140

theorem OMA.solution : type_of% @OMA.S_mo_374140.main :=
  ⟨fun k A _ _ _ => OMA.P_mo_374140.sep_smooth k A,
    fun _ _ _ hm => ⟨⟨OMA.P_mo_374140.kron_finite, 1, OMA.P_mo_374140.kron_res⟩, OMA.P_mo_374140.kron_res, OMA.P_mo_374140.kron_not hm⟩,
    fun _ _ _ _ _ _ => OMA.P_mo_374140.local_case,
    fun k _ => ⟨(OMA.P_mo_374140.dual_case k).1, (OMA.P_mo_374140.dual_case k).2,
      fun h => (OMA.P_mo_374140.dual_case k).2 (OMA.P_mo_374140.sep_smooth _ _ h)⟩⟩
