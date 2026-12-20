import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Intervals


/-!
# Four gains for half-turn boards at the intermediate odd sizes

This file is adapted for the odd sizes from @yi908478-oss's even-size proof
PR #326438 (commit 2a6b76596c9b33a9ceaf4f20d2df109b94c55741).
The adaptation uses its parity-independent four_gain theorem unchanged.

This file adapts the five-anchor argument of @mathceo for n >= 790001,
proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H3.lean in commit
ae64b809011b9fbc8f57f377d4f4c5124d81e137, Apache 2.0. See also
the version in scsa007316's PR #257541 used for the common lemmas
and the shorter H3 file in PR #285848. In particular we keep the
ranked selection of anchors, bisectors and the swap geometry.

Changes for the present range:
* Count all hits on old colours from an anchor as a single budget.
* Use a single boundary row at very small radius, then a parity
  argument up to deficit sum 710.
* Bound the other hits by the second moment of representations on a
  triangular set. Code each nontrivial collision by a primitive direction,
  an orientation, a scale and an interval index. Complete the square
  to combine this bound with the number of possible old colours.

ChatGPT 6.3 Astra Pro suggested the second moment and the boundary row.
Codex and its subagents refined these arguments and constants, wrote
the Lean proof, and checked the arithmetic independently. The theorem
four_gain uses neither parity of n nor the upper bound in H4. The result
counts colours gained, independently of how many old colours are lost.
-/

noncomputable section
namespace H2UniformCorners

private theorem square_mod_two (z : ℤ) : z^2 % 2 = z % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

theorem deficit_sum_parity (N a b : ℤ) :
    ((N-a)^2+(N-b)^2) % 2 = (a+b) % 2 := by
  rw [Int.add_emod, square_mod_two, square_mod_two]
  omega

/-- The sum of deficits and the color determine the unordered coordinates. -/
theorem ordered_coordinates (N a b c d : ℤ) (sums : a+b = c+d)
    (colors : (N-a)^2+(N-b)^2 = (N-c)^2+(N-d)^2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [show b = c+d-a by omega] at colors
  have prod : (a-c)*(a-d) = 0 := by nlinarith only [colors]
  rcases mul_eq_zero.mp prod with h | h
  · left; omega
  · right; omega

/-- A fixed color in a deficit-sum interval of width h occupies at most
h+2 lattice points. The coding assigns the two possible orders of each sum
to adjacent integer slots. Consecutive eligible sums differ by at least two. -/
theorem circle_points (S : Finset (ℕ × ℕ)) (N lo hi : ℕ) (color : ℤ)
    (bounds : ∀ p ∈ S, lo ≤ p.1+p.2 ∧ p.1+p.2 ≤ hi)
    (norm : ∀ p ∈ S, ((N:ℤ)-p.1)^2+((N:ℤ)-p.2)^2 = color) :
    S.card ≤ hi-lo+2 := by
  let code (p : ℕ × ℕ) := p.1+p.2-lo + if p.1 ≤ p.2 then 0 else 1
  suffices S.card ≤ (Finset.range (hi-lo+2)).card by simpa using this
  apply Finset.card_le_card_of_injOn code
  · intro p hp
    apply Finset.mem_range.mpr
    obtain ⟨hl, hh⟩ := bounds p hp
    dsimp [code]
    split <;> omega
  · intro p hp q hq heq
    have bp := bounds p hp
    have bq := bounds q hq
    have eqNorm := (norm p hp).trans (norm q hq).symm
    have eqParity : ((p.1:ℤ)+p.2)%2 = ((q.1:ℤ)+q.2)%2 := by
      rw [← deficit_sum_parity N p.1 p.2, ← deficit_sum_parity N q.1 q.2, eqNorm]
    dsimp [code] at heq
    split at heq <;> split at heq
    all_goals
      have sums : (p.1:ℤ)+p.2 = (q.1:ℤ)+q.2 := by omega
      rcases ordered_coordinates N p.1 p.2 q.1 q.2 sums eqNorm with h | h <;>
        apply Prod.ext <;> omega

end H2UniformCorners
end

noncomputable section
/- Finite incidence argument for the half-turn problem.
   Geometry is an explicit input: this file does not assert the four-gain conjecture. -/
namespace H2Counting

open Finset

variable {X A C : Type*} [LinearOrder A] [DecidableEq C]

def pairs (a : Finset A) := (a ×ˢ a).filter (fun p => p.1 < p.2)

def ties (a : Finset A) (f : A → C) :=
  (pairs a).filter (fun p => f p.1 = f p.2)

theorem distinct_plus_ties (a : Finset A) (f : A → C) :
    a.card ≤ (a.image f).card + (ties a f).card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert x a hx ih =>
    have mono : ties a f ⊆ ties (insert x a) f := by
      intro p h
      simp only [ties, pairs, mem_filter, mem_product, mem_insert] at *
      exact ⟨⟨⟨Or.inr h.1.1.1, Or.inr h.1.1.2⟩, h.1.2⟩, h.2⟩
    rw [card_insert_of_notMem hx, image_insert]
    by_cases ex : f x ∈ a.image f
    · rw [insert_eq_of_mem ex]
      obtain ⟨y, hy, eq⟩ := mem_image.mp ex
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      have strict : ties a f ⊂ ties (insert x a) f := by
        refine ⟨mono, ?_⟩
        intro sub
        rcases lt_or_gt_of_ne hxy with lt | gt
        · have h := sub (show (x,y) ∈ ties (insert x a) f by simp [ties, pairs, lt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
        · have h := sub (show (y,x) ∈ ties (insert x a) f by simp [ties, pairs, gt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      have := card_lt_card strict
      omega
    · rw [card_insert_of_notMem ex]
      have := card_le_card mono
      omega

private theorem count_by_columns {Y : Type*} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop) [DecidableRel' : ∀ x y, Decidable (p x y)]
    (b : ℕ) (cap : ∀ y ∈ t, (s.filter (fun x => p x y)).card ≤ b) :
    ∑ x ∈ s, (t.filter (p x)).card ≤ t.card * b := by
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, if p x y then 1 else 0 := by simp
    _ = ∑ y ∈ t, (s.filter (fun x => p x y)).card := by rw [sum_comm]; simp
    _ ≤ ∑ _y ∈ t, b := sum_le_sum cap
    _ = _ := by simp

/-- At a candidate cell x, f x gives the color of each anchor.
    A fixed anchor has at most B old hits. A fixed pair
    of anchors ties at most L times. The budget forces four fresh colors. -/
theorem exists_four (s : Finset X) (a : Finset A) (old : Finset C)
    (f : X → A → C) (B L : ℕ)
    (circle : ∀ i ∈ a, (s.filter (fun x => f x i ∈ old)).card ≤ B)
    (line : ∀ p ∈ pairs a, (s.filter (fun x => f x p.1 = f x p.2)).card ≤ L)
    (budget : 3 * s.card + a.card * B + a.card.choose 2 * L < a.card * s.card) :
    ∃ x ∈ s, 4 ≤ (a.image (f x) \ old).card := by
  have totalOld := count_by_columns s a (fun x i => f x i ∈ old) B circle
  have totalTies : ∑ x ∈ s, (ties a (f x)).card ≤ a.card.choose 2 * L := by
    have h := count_by_columns s (pairs a) (fun x p => f x p.1 = f x p.2) L line
    rw [show (pairs a).card = a.card.choose 2 from card_product_filter_lt] at h
    exact h
  by_contra! bad
  have one (x : X) (hx : x ∈ s) :
      a.card ≤ 3 + (a.filter (fun i => f x i ∈ old)).card + (ties a (f x)).card := by
    have hsub : a.image (f x) ∩ old ⊆ (a.filter (fun i => f x i ∈ old)).image (f x) := by
      intro c hc
      obtain ⟨hmem, hold⟩ := mem_inter.mp hc
      obtain ⟨i, hi, eq⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, eq.symm ▸ hold⟩, eq⟩
    have hm := (card_le_card hsub).trans card_image_le
    have he := card_sdiff_add_card_inter (a.image (f x)) old
    have hd := distinct_plus_ties a (f x)
    have hb := bad x hx
    omega
  have tot := sum_le_sum one
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    Nat.mul_comm s.card a.card, Nat.mul_comm s.card 3] at tot
  omega

end H2Counting
end

noncomputable section
namespace H2Bridge

open Finset H2Counting

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def view {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  ((p.1 : ℤ) - i)^2 + ((σ p.2 : ℤ) - σ i)^2

/-- Two different anchors can tie at most once in each candidate row. -/
theorem bisector_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y z i j : Fin n}
    (hne : i ≠ j) (h : view σ (x,y) i = view σ (x,y) j)
    (h' : view σ (x,z) i = view σ (x,z) j) : y = z := by
  dsimp only [view] at h h'
  have eq : ((σ y : ℤ) - σ z) * ((σ i : ℤ) - σ j) = 0 := by
    nlinarith only [h, h']
  rcases mul_eq_zero.mp eq with e | e
  · apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)
  · apply False.elim
    apply hne
    apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)

theorem bisector_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n × Fin n)) {i j : Fin n} (hne : i ≠ j) :
    (s.filter (fun p => view σ p i = view σ p j)).card ≤ (s.image Prod.fst).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_image_of_mem _ (mem_filter.mp hp).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hq he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (bisector_unique σ hne (mem_filter.mp hp).2 (mem_filter.mp hq).2)

/-- The hypotheses still to be instantiated by the geometry. A cell (x,σ y)
    is encoded by (x,y). Only old colors seen from the candidate cells matter. -/
def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (s : Finset (Fin n × Fin n)) (a : Finset (Fin n)) (old : Finset ℤ) (B L : ℕ),
    (∀ p ∈ s, p.1 ≠ p.2 ∧
      (∀ i : Fin n, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2))) ∧
    (∀ p ∈ s, ∀ i ∈ a, i ≠ p.1 ∧ i ≠ p.2) ∧
    (∀ p ∈ s, ∀ i ∈ a, view σ p i ∈ colors σ → view σ p i ∈ old) ∧
    (∀ i ∈ a, (s.filter (fun p => view σ p i ∈ old)).card ≤ B) ∧
    (s.image Prod.fst).card ≤ L ∧
    3 * s.card + a.card * B + a.card.choose 2 * L < a.card * s.card

theorem visible {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y i : Fin n)
    (hx : i ≠ x) (hy : i ≠ y) :
    view σ (x,y) i ∈ colors (σ * Equiv.swap x y) := by
  have e : (σ * Equiv.swap x y) i = σ i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have ex : (σ * Equiv.swap x y) x = σ y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨(i,x), by simp [h], ?_⟩
    dsimp only [view]
    rw [e, ex]
    ring
  · refine ⟨(x,i), by simp [h], ?_⟩
    dsimp only [view]
    rw [ex, e]

theorem certified_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : certificate σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨s, a, old, B, L, good, fixed, cover, circle, line, budget⟩ := h
  have tiesCap (ij : Fin n × Fin n) (hij : ij ∈ pairs a) :
      (s.filter (fun p => view σ p ij.1 = view σ p ij.2)).card ≤ L :=
    (bisector_bound σ s (mem_filter.mp hij).2.ne).trans line
  obtain ⟨⟨x,y⟩, hv, gain⟩ := exists_four s a old (view σ) B L circle tiesCap budget
  refine ⟨x, y, (good _ hv).1, (good _ hv).2, gain.trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  obtain ⟨hx, hy⟩ := fixed _ hv i hi
  exact mem_sdiff.mpr ⟨visible σ x y i hx hy, fun hold => hn (cover _ hv i hi hold)⟩

end H2Bridge
end

noncomputable section
/- Selecting upper-half representatives and corner anchors on a half-turn
invariant rook board. The integer weight below equals N times the normalized
weight P in the corner proof. The parameter k gives rank 2k+1. -/

namespace H2CornerAnchors
open Finset

variable {N : ℕ}

def weight (σ : Equiv.Perm (Fin (N+1))) (i : Fin (N+1)) : ℤ :=
  (i:ℤ)*(N-i)+(σ i:ℤ)*(N-σ i)

def upper (N : ℕ) : Finset (Fin (N+1)) :=
  univ.filter (fun i => i < i.rev)

def below (σ : Equiv.Perm (Fin (N+1))) (t : ℤ) : Finset (Fin (N+1)) :=
  (upper N).filter (fun i => weight σ i < t)

def edge (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) : ℤ :=
  ((i:ℤ)-j)^2+((σ i:ℤ)-σ j)^2

theorem reverse_column (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin (N+1)) :
    σ i.rev = (σ i).rev := by
  have h := DFunLike.congr_fun hs i.rev
  change (σ i.rev.rev).rev = σ i.rev at h
  simpa only [Fin.rev_rev] using h.symm

private theorem revval (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have h : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

theorem weight_rev (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin (N+1)) :
    weight σ i.rev = weight σ i := by
  unfold weight
  rw [reverse_column σ hs, revval, revval]
  ring

theorem edge_rev (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (i j : Fin (N+1)) :
    edge σ i.rev j.rev = edge σ i j := by
  unfold edge
  simp only [reverse_column σ hs, revval]
  ring

private theorem first_rows_cap (σ : Equiv.Perm (Fin (N+1))) (k : ℕ)
    (i : Fin (N+1)) (hi : i.val ≤ 2*k) :
    4*weight σ i ≤ (N:ℤ)^2+8*k*N := by
  have le : (i:ℤ) ≤ 2*(k:ℤ) := by exact_mod_cast hi
  have h := mul_nonneg (Int.natCast_nonneg N) (sub_nonneg.mpr le)
  unfold weight
  nlinarith only [h, sq_nonneg (i:ℤ), sq_nonneg ((N:ℤ)-2*σ i)]

/-- Among upper rows the (2k+1)st weight admits k+1 upper anchors in a
single strict quadrant. The estimate on the strict lower set allows ties.
The first 2k+1 rows give an explicit cap on the weight. -/
theorem rank (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (k : ℕ) (hn : 4*k < N) :
    ∃ (t : ℤ) (R A : Finset (Fin (N+1))),
      R.card = 2*k+1 ∧ below σ t ⊆ R ∧
      R ⊆ (upper N).filter (fun i => weight σ i ≤ t) ∧
      A ⊆ R ∧ A.card = k+1 ∧ (below σ t).card ≤ 2*k ∧
      4*t ≤ (N:ℤ)^2+8*k*N ∧
      (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
      ((∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) := by
  let emb (r : Fin (2*k+1)) : Fin (N+1) := ⟨r.val, by have := r.isLt; omega⟩
  let U := (univ : Finset (Fin (2*k+1))).image emb
  have cardU : U.card = 2*k+1 := by
    have inj : Function.Injective emb := by
      intro i j h
      exact Fin.ext (congrArg (fun z : Fin (N+1) => z.val) h)
    rw [show U = univ.image emb from rfl, card_image_of_injective _ inj, card_univ,
      Fintype.card_fin]
  have upperU (i : Fin (N+1)) (hi : i ∈ U) : i ∈ upper N ∧ i.val ≤ 2*k := by
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    have rlt := r.isLt
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change r.val < (emb r).rev.val
      rw [Fin.val_rev]
      change r.val < N+1-(r.val+1)
      omega
    · change r.val ≤ 2*k
      omega
  let B := fun t : ℤ => (upper N).filter (fun i => weight σ i ≤ t)
  let T := (upper N).filter (fun i => 2*k+1 ≤ (B (weight σ i)).card)
  obtain ⟨j, jU, largest⟩ := U.exists_max_image (weight σ) (card_pos.mp (by omega))
  have jT : j ∈ T := by
    apply mem_filter.mpr
    refine ⟨(upperU j jU).1, ?_⟩
    rw [← cardU]
    exact card_le_card (fun i hi => mem_filter.mpr ⟨(upperU i hi).1, largest i hi⟩)
  obtain ⟨r, rT, least⟩ := T.exists_min_image (weight σ) ⟨j,jT⟩
  let t := weight σ r
  have many : 2*k+1 ≤ (B t).card := (mem_filter.mp rT).2
  have few : (below σ t).card ≤ 2*k := by
    by_contra! bad
    obtain ⟨v, hv, largestV⟩ :=
      (below σ t).exists_max_image (weight σ) (card_pos.mp (by omega))
    have sub : below σ t ⊆ B (weight σ v) :=
      fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, largestV i hi⟩
    have vT : v ∈ T :=
      mem_filter.mpr ⟨(mem_filter.mp hv).1, le_trans (by omega) (card_le_card sub)⟩
    exact ((mem_filter.mp hv).2).not_ge (least v vT)
  have cap : 4*t ≤ (N:ℤ)^2+8*k*N := by
    have low := least j jT
    have high := first_rows_cap σ k j (upperU _ jU).2
    change 4*weight σ r ≤ _
    linarith
  have lowSet : below σ t ⊆ B t := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
  have tieSize := card_sdiff_add_card_eq_card lowSet
  have room : 2*k+1-(below σ t).card ≤ (B t \ below σ t).card := by omega
  obtain ⟨E, subE, sizeE⟩ := exists_subset_card_eq room
  let R := below σ t ∪ E
  have dis : Disjoint (below σ t) E :=
    disjoint_left.mpr (fun _ hi he => (mem_sdiff.mp (subE he)).2 hi)
  have sizeR : R.card = 2*k+1 := by
    change (below σ t ∪ E).card = _
    rw [card_union_of_disjoint dis]
    omega
  have lowR : below σ t ⊆ R := subset_union_left
  have subR : R ⊆ B t :=
    union_subset lowSet (fun _ hi => (mem_sdiff.mp (subE hi)).1)
  let L := R.filter (fun i => σ i < (σ i).rev)
  have splitCard := card_sdiff_add_card_eq_card (show L ⊆ R from filter_subset _ _)
  have members (A : Finset (Fin (N+1))) (sub : A ⊆ B t) (i : Fin (N+1)) (hi : i ∈ A) :
      i < i.rev ∧ weight σ i ≤ t := by
    obtain ⟨hup, hle⟩ := mem_filter.mp (sub hi)
    exact ⟨(mem_filter.mp hup).2, hle⟩
  by_cases left : k+1 ≤ L.card
  · obtain ⟨A, sub, size⟩ := exists_subset_card_eq left
    have aR : A ⊆ R := sub.trans (filter_subset _ _)
    exact ⟨t, R, A, sizeR, lowR, subR, aR, size, few, cap, members A (aR.trans subR),
      Or.inl (fun i hi => (mem_filter.mp (sub hi)).2)⟩
  · have right : k+1 ≤ (R \ L).card := by omega
    obtain ⟨A, sub, size⟩ := exists_subset_card_eq right
    have aR : A ⊆ R := fun i hi => (mem_sdiff.mp (sub hi)).1
    have bA : A ⊆ B t := aR.trans subR
    refine ⟨t, R, A, sizeR, lowR, subR, aR, size, few, cap, members A bA, Or.inr ?_⟩
    intro i hi
    have hm := mem_sdiff.mp (sub hi)
    have neq : σ i ≠ (σ i).rev := by
      intro eq
      exact (members A bA i hi).1.ne (σ.injective (eq.trans (reverse_column σ hs i).symm))
    exact lt_of_le_of_ne (le_of_not_gt (fun h => hm.2 (mem_filter.mpr ⟨hm.1,h⟩))) neq.symm

/-- Every row strictly below a threshold at most the central weight has
an upper representative strictly below it. -/
theorem rare_representative (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (ht : 2*t ≤ (N:ℤ)^2)
    (i : Fin (N+1)) (hi : weight σ i < t) : i ∈ below σ t ∨ i.rev ∈ below σ t := by
  rcases lt_trichotomy i i.rev with h | h | h
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hi⟩)
  · exfalso
    have e : σ i = (σ i).rev := (congrArg σ h).trans (reverse_column σ hs i)
    have h₁ := revval i
    have h₂ := revval (σ i)
    rw [← h] at h₁
    rw [← e] at h₂
    have center : 2*weight σ i = (N:ℤ)^2 := by
      unfold weight
      nlinarith only [congrArg (fun x : ℤ => x^2) (show (N:ℤ)-2*i = 0 by omega),
        congrArg (fun x : ℤ => x^2) (show (N:ℤ)-2*σ i = 0 by omega)]
    omega
  · right
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simpa using h⟩,
      by rwa [weight_rev σ hs]⟩

/-- An actual long old-edge color is realized from a rare upper row after
at most one half-turn. Both endpoints and the color live on the original board. -/
theorem edge_from_rare (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (ht : 2*t ≤ (N:ℤ)^2)
    (i j : Fin (N+1)) (far : 2*(N:ℤ)^2-4*t < edge σ i j) :
    ∃ r ∈ below σ t, ∃ w, edge σ r w = edge σ i j := by
  have low : weight σ i < t ∨ weight σ j < t := by
    by_contra! bad
    unfold weight at bad
    unfold edge at far
    nlinarith only [bad.1, bad.2, far, sq_nonneg ((N:ℤ)-i-j),
      sq_nonneg ((N:ℤ)-σ i-σ j)]
  have comm : edge σ j i = edge σ i j := by unfold edge; ring
  rcases low with hi | hj
  · rcases rare_representative σ hs ht i hi with h | h
    · exact ⟨i,h,j,rfl⟩
    · exact ⟨i.rev,h,j.rev,edge_rev σ hs i j⟩
  · rcases rare_representative σ hs ht j hj with h | h
    · exact ⟨j,h,i,comm⟩
    · exact ⟨j.rev,h,i.rev,(edge_rev σ hs j i).trans comm⟩

def farPartners (σ : Equiv.Perm (Fin (N+1))) (r : Fin (N+1)) (t : ℤ) :
    Finset (Fin (N+1)) :=
  univ.filter (fun j => 2*(N:ℤ)^2-4*t < edge σ r j)

def highColors (σ : Equiv.Perm (Fin (N+1))) (t : ℤ) : Finset ℤ :=
  ((univ : Finset (Fin (N+1) × Fin (N+1))).filter (fun p =>
    p.1 < p.2 ∧ 2*(N:ℤ)^2-4*t < edge σ p.1 p.2)).image (fun p => edge σ p.1 p.2)

private theorem prefix_card (S : Finset (Fin (N+1))) (m : ℕ)
    (bound : ∀ i ∈ S, i.val < m) : S.card ≤ m := by
  rw [← card_range m]
  exact card_le_card_of_injOn Fin.val (fun i hi => mem_range.mpr (bound i hi))
    (fun _ _ _ _ h => Fin.ext h)

private theorem double_short (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (cap : 4*t ≤ (N:ℤ)^2+32*N)
    (r j : Fin (N+1)) (ordered : j ≤ j.rev)
    (one : j ∈ farPartners σ r t) (two : j.rev ∈ farPartners σ r t) : j.val < 64 := by
  have h₁ := (mem_filter.mp one).2
  have h₂ := (mem_filter.mp two).2
  have para : edge σ r j + edge σ r j.rev =
      2*(N:ℤ)^2-2*(weight σ r+weight σ j) := by
    unfold edge weight
    rw [reverse_column σ hs, revval, revval]
    ring
  have nonneg (i : Fin (N+1)) : 0 ≤ (i:ℤ)*((N:ℤ)-i) := by
    have h := i.isLt
    exact mul_nonneg (Int.natCast_nonneg _) (by omega)
  have rpos : 0 ≤ weight σ r := add_nonneg (nonneg r) (nonneg (σ r))
  have half : (j:ℤ) ≤ (j.rev:ℤ) := by exact_mod_cast ordered
  rw [revval] at half
  have rowBound : (N:ℤ)*j ≤ 2*weight σ j := by
    unfold weight
    nlinarith only [nonneg (σ j),
      mul_nonneg (Int.natCast_nonneg j.val) (show 0 ≤ (N:ℤ)-2*j by omega)]
  by_contra! h
  have deep : (64:ℤ) ≤ j := by exact_mod_cast h
  have scaled := mul_nonneg (Int.natCast_nonneg N) (sub_nonneg.mpr deep)
  nlinarith only [h₁, h₂, para, cap, rpos, rowBound, scaled]

/-- At the ninth-weight threshold every first row has at most N/2+65
possible far partners, counting both orientations and a central singleton. -/
theorem far_partners_card (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (cap : 4*t ≤ (N:ℤ)^2+32*N)
    (r : Fin (N+1)) : (farPartners σ r t).card ≤ N/2+65 := by
  let E := farPartners σ r t
  let U := E.filter (fun j => j ≤ j.rev)
  let V := (E \ U).image Fin.rev
  have subsetU : U ⊆ E := filter_subset _ _
  have inject : Function.Injective (Fin.rev : Fin (N+1) → Fin (N+1)) := by
    intro i j h
    simpa only [Fin.rev_rev] using congrArg Fin.rev h
  have cardV : V.card = (E \ U).card := card_image_of_injective _ inject
  have upperV (i : Fin (N+1)) (hi : i ∈ V) : i ≤ i.rev := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := mem_sdiff.mp hj
    have hlt : j.rev < j := lt_of_not_ge (fun le => h.2 (mem_filter.mpr ⟨h.1,le⟩))
    simpa only [Fin.rev_rev] using hlt.le
  have unionCap : (U ∪ V).card ≤ N/2+1 := by
    apply prefix_card
    intro i hi
    have h : i ≤ i.rev := (mem_union.mp hi).elim (fun h => (mem_filter.mp h).2) (upperV i)
    change i.val ≤ i.rev.val at h
    rw [Fin.val_rev] at h
    have := i.isLt
    omega
  have interCap : (U ∩ V).card ≤ 64 := by
    apply prefix_card
    intro i hi
    obtain ⟨ui, vi⟩ := mem_inter.mp hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp vi
    have jmem : j ∈ E := (mem_sdiff.mp hj).1
    have revmem : i.rev ∈ E := by rwa [← eq, Fin.rev_rev]
    exact double_short σ hs cap r i (mem_filter.mp ui).2 (subsetU ui) revmem
  have h₁ := card_union_add_card_inter U V
  have h₂ := card_sdiff_add_card_eq_card subsetU
  change E.card ≤ N/2+65
  omega

/-- Count actual old colors of all long edges of the half-turn board. -/
theorem high_colors_card (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} (hn : 32 ≤ N)
    (cap : 4*t ≤ (N:ℤ)^2+32*N) (few : (below σ t).card ≤ 8) :
    (highColors σ t).card ≤ 4*N+520 := by
  have cap' : 2*t ≤ (N:ℤ)^2 := by
    have h : 0 ≤ (N:ℤ)-32 := by omega
    nlinarith only [cap, mul_nonneg (Int.natCast_nonneg N) h]
  let C := fun r : Fin (N+1) => (farPartners σ r t).image (edge σ r)
  have sub : highColors σ t ⊆ (below σ t).biUnion C := by
    intro c hc
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
    have far := (mem_filter.mp hij).2.2
    obtain ⟨r,hr,w,eq⟩ := edge_from_rare σ hs cap' i j far
    apply mem_biUnion.mpr
    exact ⟨r,hr,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩⟩
  have one (r : Fin (N+1)) : (C r).card ≤ N/2+65 :=
    card_image_le.trans (far_partners_card σ hs cap r)
  calc
    _ ≤ ((below σ t).biUnion C).card := card_le_card sub
    _ ≤ ∑ r ∈ below σ t, (C r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ below σ t, (N/2+65) := sum_le_sum (fun r _ => one r)
    _ = (below σ t).card*(N/2+65) := by simp
    _ ≤ 8*(N/2+65) := Nat.mul_le_mul_right _ few
    _ ≤ _ := by omega

/-- The five upper-quadrant anchors and the uniform global old-color count
for their ninth-weight threshold on the actual board. -/
theorem five_anchors (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 32 ≤ N := by omega) :
    ∃ (t : ℤ) (R A : Finset (Fin (N+1))),
      R.card = 9 ∧ below σ t ⊆ R ∧
      R ⊆ (upper N).filter (fun i => weight σ i ≤ t) ∧ A ⊆ R ∧
      A.card = 5 ∧ (below σ t).card ≤ 8 ∧ 4*t ≤ (N:ℤ)^2+32*N ∧
      (∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t) ∧
      ((∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) ∧
      (highColors σ t).card ≤ 4*N+520 := by
  obtain ⟨t,R,A,sizeR,low,sub,aR,size,few,cap,members,side⟩ := rank σ hs 4 (by omega)
  have cap' : 4*t ≤ (N:ℤ)^2+32*N := by simpa using cap
  exact ⟨t,R,A,sizeR,low,sub,aR,size,few,cap',members,side,high_colors_card σ hs hn cap' few⟩

end H2CornerAnchors
end

noncomputable section
/- A corner cell specifies an ordered pair of rows. The first row carries
the rook whose distances are tested. Reversing the order may describe the same
transposition, while specifying a different cell. -/
namespace H2CornerCells
open Finset

variable {N : ℕ}

/-- For upper-left anchors the candidate column is measured from the right. -/
def flip (left : Bool) (j : Fin (N+1)) : Fin (N+1) := if left then j.rev else j

def anchorSide (left : Bool) (j : Fin (N+1)) : Prop :=
  if left then j < j.rev else j.rev < j

theorem common_side (σ : Equiv.Perm (Fin (N+1))) (A : Finset (Fin (N+1)))
    (side : (∀ i ∈ A, σ i < (σ i).rev) ∨ (∀ i ∈ A, (σ i).rev < σ i)) :
    ∃ left, ∀ i ∈ A, anchorSide left (σ i) := by
  rcases side with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

def offsets (N h : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  univ.filter (fun d => d.1.val+d.2.val < h)

/-- Place the new rook at physical row d₁.rev and physical column flip left d₂. -/
def toRows (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) : Fin (N+1) × Fin (N+1) :=
  (d.1.rev, σ.symm (flip left d.2))

theorem toRows_injective (σ : Equiv.Perm (Fin (N+1))) (left : Bool) :
    Function.Injective (toRows σ left) := by
  intro p q h
  have h₁ := congrArg (fun z : Fin (N+1) × Fin (N+1) => z.1.rev) h
  have h₂ := congrArg (fun z : Fin (N+1) × Fin (N+1) => flip left (σ z.2)) h
  apply Prod.ext
  · simpa [toRows] using h₁
  · cases left <;> simpa [toRows,flip] using h₂

def triangle (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :=
  (offsets N h).image (toRows σ left)

def cells (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :=
  (triangle σ left h).filter (fun p => p.1 ≠ p.2 ∧ p.1.rev ≠ p.2)

/-- The exact integer triangle size; h can be the ceiling of a real cutoff. -/
theorem triangle_card (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ)
    (fits : h ≤ N+1) : (triangle σ left h).card = (h+1).choose 2 := by
  let code (d : Fin (N+1) × Fin (N+1)) := (d.1.val,h-d.2.val)
  have img : (offsets N h).image code = H2Counting.pairs (range (h+1)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
      have z := (mem_filter.mp hd).2
      change (d.1.val,h-d.2.val) ∈ H2Counting.pairs (range (h+1))
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
      change d.1.val < h-d.2.val
      omega
    · intro hp
      obtain ⟨both,lt⟩ := mem_filter.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp both
      have u := mem_range.mp hu
      have v := mem_range.mp hv
      let a : Fin (N+1) := ⟨p.1,by omega⟩
      let b : Fin (N+1) := ⟨h-p.2,by omega⟩
      refine mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · change p.1+(h-p.2) < h
        omega
      · exact Prod.ext rfl (show h-(h-p.2) = p.2 by omega)
  have inj : Set.InjOn code ↑(offsets N h) := by
    intro p hp q hq eq
    have bp := (mem_filter.mp hp).2
    have bq := (mem_filter.mp hq).2
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (p.1.val,h-p.2.val)=(q.1.val,h-q.2.val) from eq)
    exact Prod.ext (Fin.ext e₁) (Fin.ext (by omega))
  have c := congrArg Finset.card img
  rw [card_image_of_injOn inj,
    show (H2Counting.pairs (range (h+1))).card = (range (h+1)).card.choose 2 from
      card_product_filter_lt, card_range] at c
  exact (card_image_of_injective _ (toRows_injective σ left)).trans c

/-- A row in the projected triangle is recovered from a single offset below h. -/
theorem triangle_rows (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    ((triangle σ left h).image Prod.fst).card ≤ h := by
  suffices ((triangle σ left h).image Prod.fst).card ≤ (range h).card by simpa using this
  apply card_le_card_of_injOn (fun i : Fin (N+1) => i.rev.val)
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have z := (mem_filter.mp hd).2
    apply mem_range.mpr
    simp only [toRows,Fin.rev_rev]
    omega
  · intro i _ j _ eq
    have e : i.rev = j.rev := Fin.ext eq
    simpa only [Fin.rev_rev] using congrArg Fin.rev e

theorem rows (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    ((cells σ left h).image Prod.fst).card ≤ h :=
  (card_le_card (image_subset_image (filter_subset _ _))).trans (triangle_rows σ left h)

/-- Excluded cells are covered by the unchanged and opposite mate choices
in each projected row. -/
theorem excluded_card (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) :
    (triangle σ left h \ cells σ left h).card ≤ 2*h := by
  let R := (triangle σ left h).image Prod.fst
  let D := R.image (fun i => (i,i))
  let E := R.image (fun i => (i,i.rev))
  have cover : triangle σ left h \ cells σ left h ⊆ D ∪ E := by
    intro p hp
    obtain ⟨pt,pc⟩ := mem_sdiff.mp hp
    have rmem : p.1 ∈ R := mem_image_of_mem _ pt
    apply mem_union.mpr
    by_cases eq : p.1 = p.2
    · exact Or.inl (mem_image.mpr ⟨p.1,rmem,Prod.ext rfl eq⟩)
    · have opposite : p.1.rev = p.2 := by
        by_contra hne
        exact pc (mem_filter.mpr ⟨pt,eq,hne⟩)
      exact Or.inr (mem_image.mpr ⟨p.1,rmem,Prod.ext rfl opposite⟩)
  have hc := (card_le_card cover).trans (card_union_le D E)
  have d : D.card ≤ R.card := card_image_le
  have e : E.card ≤ R.card := card_image_le
  have r : R.card ≤ h := triangle_rows σ left h
  omega

theorem cell_count (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (h : ℕ) (fits : h ≤ N+1) :
    (h+1).choose 2 ≤ (cells σ left h).card + 2*h := by
  have count := card_sdiff_add_card_eq_card
    (show cells σ left h ⊆ triangle σ left h from filter_subset _ _)
  rw [triangle_card σ left h fits] at count
  have bound := excluded_card σ left h
  omega

private theorem near_half {h : ℕ} (fits : 2*h ≤ N+1) (i : Fin (N+1))
    (small : i.val < h := by omega) : i < i.rev := by
  change i.val < i.rev.val
  rw [Fin.val_rev]
  omega

private theorem position (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ triangle σ left h) :
    p.1.rev < p.1 ∧ σ p.2 ≠ (σ p.2).rev ∧ ¬anchorSide left (σ p.2) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have z := (mem_filter.mp hd).2
  have a := near_half fits d.1
  have b := near_half fits d.2
  cases left <;> simp only [toRows,flip,anchorSide,Bool.false_eq_true,if_false,if_true,
    Equiv.apply_symm_apply,Fin.rev_rev] <;> omega

/-- The two rows and their half-turn mates are four distinct original rows. -/
theorem admissible (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) {h : ℕ} (fits : 2*h ≤ N+1)
    {p} (hp : p ∈ cells σ left h) : p.1 ≠ p.2 ∧
    ∀ i, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2) := by
  obtain ⟨pt,ne,mate⟩ := mem_filter.mp hp
  obtain ⟨row,col,_⟩ := position σ left fits pt
  have second : p.2.rev ≠ p.2 := by
    intro eq
    exact col ((congrArg σ eq).symm.trans (H2CornerAnchors.reverse_column σ hs p.2))
  have other : p.2.rev ≠ p.1 := by
    intro eq
    apply mate
    simpa only [Fin.rev_rev] using (congrArg Fin.rev eq).symm
  refine ⟨ne,?_⟩
  rintro i (rfl | rfl)
  · exact fun bad => bad.elim row.ne mate
  · exact fun bad => bad.elim other second

theorem anchor_stays (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ}
    (fits : 2*h ≤ N+1) {p} (hp : p ∈ cells σ left h) {i : Fin (N+1)}
    (upper : i < i.rev) (side : anchorSide left (σ i)) : i ≠ p.1 ∧ i ≠ p.2 := by
  obtain ⟨row,_,col⟩ := position σ left fits (mem_filter.mp hp).1
  constructor
  · intro eq
    exact row.not_gt (eq ▸ upper)
  · intro eq
    exact col (eq ▸ side)

private theorem rev_number (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have eq : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

def columnDepth (left : Bool) (j : Fin (N+1)) : ℕ := if left then j.val else j.rev.val

/-- Twice N times the anchor's normalized corner deficit F. -/
def cornerCost (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) : ℤ :=
  2*(N:ℤ)*(i+columnDepth left (σ i))-(i:ℤ)^2-(columnDepth left (σ i):ℤ)^2

theorem cornerCost_weight (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) :
    cornerCost σ left i = (N:ℤ)*(i+columnDepth left (σ i))+H2CornerAnchors.weight σ i := by
  cases left <;> simp only [cornerCost,columnDepth,H2CornerAnchors.weight,Bool.false_eq_true,
    if_false,if_true,rev_number] <;> ring

theorem view_offsets (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) (i : Fin (N+1)) :
    H2Bridge.view σ (toRows σ left d) i =
      ((N:ℤ)-i-d.1)^2+((N:ℤ)-columnDepth left (σ i)-d.2)^2 := by
  cases left <;> simp only [H2Bridge.view,toRows,flip,columnDepth,Bool.false_eq_true,if_false,
    if_true,Equiv.apply_symm_apply,rev_number] <;> ring

/-- An integer cutoff valid for real s too: every occupied depth sum is
at most ceil(s)-1. This gives the needed strict bound on the old color. -/
theorem view_high (σ : Equiv.Perm (Fin (N+1))) (left : Bool) {h : ℕ} {t : ℤ}
    {p} (hp : p ∈ triangle σ left h) (i : Fin (N+1))
    (height : cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t) :
    2*(N:ℤ)^2-4*t < H2Bridge.view σ p i := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
  have z := (mem_filter.mp hd).2
  have bound : (d.1:ℤ)+d.2 ≤ (h-1:ℕ) := by omega
  have sumBound := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg N)
  unfold cornerCost at height
  rw [view_offsets]
  nlinarith only [height, sumBound, sq_nonneg (d.1:ℤ), sq_nonneg (d.2:ℤ),
    mul_nonneg (Int.natCast_nonneg i.val) (Int.natCast_nonneg d.1.val),
    mul_nonneg (Int.natCast_nonneg (columnDepth left (σ i))) (Int.natCast_nonneg d.2.val)]

theorem old_high {σ : Equiv.Perm (Fin (N+1))} {t c : ℤ}
    (present : c ∈ H2Bridge.colors σ) (large : 2*(N:ℤ)^2-4*t < c) :
    c ∈ H2CornerAnchors.highColors σ t := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp present
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,large⟩,rfl⟩

/-- The three remaining certificate conditions refer to actual cell/anchor
labels, their multiplicity, and the scalar incidence budget. -/
theorem certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (old : Finset ℤ) (B : ℕ)
    (cover : ∀ p ∈ cells σ left h, ∀ i ∈ A,
      H2Bridge.view σ p i ∈ H2Bridge.colors σ → H2Bridge.view σ p i ∈ old)
    (circle : ∀ i ∈ A, ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ old)).card ≤ B)
    (three : 3 ≤ A.card)
    (budget : A.card*B + A.card.choose 2*h + (A.card-3)*(2*h) <
      (A.card-3)*(h+1).choose 2) : H2Bridge.certificate σ := by
  refine ⟨cells σ left h,A,old,B,h,fun _ hp => admissible σ hs left fits hp,
    fun _ hp i hi => anchor_stays σ left fits hp (anchors i hi).1 (anchors i hi).2,
    cover,circle,rows σ left h,?_⟩
  have many := Nat.mul_le_mul_left (A.card-3) (cell_count σ left h (by omega))
  rw [Nat.mul_add] at many
  have eq := congrArg (fun v => v*(cells σ left h).card) (Nat.sub_add_cancel three)
  simp only [Nat.add_mul] at eq
  omega

/-- Specialize the bridge to the actual long old colors of the ranked frame.
Only the anchor height, circle bound and scalar budget are geometric inputs. -/
theorem high_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool) (h : ℕ) (fits : 2*h ≤ N+1)
    (A : Finset (Fin (N+1))) (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (B : ℕ)
    (height : ∀ i ∈ A, cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (circle : ∀ i ∈ A, ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ H2CornerAnchors.highColors σ t)).card ≤ B)
    (three : 3 ≤ A.card)
    (budget : A.card*B +
      A.card.choose 2*h + (A.card-3)*(2*h) < (A.card-3)*(h+1).choose 2) :
    H2Bridge.certificate σ :=
  certificate σ hs left h fits A anchors _ B
    (fun _ hp i hi present =>
      old_high present (view_high σ left (mem_filter.mp hp).1 i (height i hi)))
    circle three budget

private theorem twice_triangle (h : ℕ) : 2*(h+1).choose 2 = h*(h+1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    change 2*(h+1+1).choose (1+1) = _
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith only [ih]

end H2CornerCells
end

noncomputable section
namespace H2CornerInequalities
theorem one_sum790 (N d e : ℝ) (hn : 63813 ≤ N) (hd : 0 ≤ d)
    (hd' : d ≤ 710) (he : e ≤ N)
    (h : 2*N*(e-d) ≤ e^2 - d^2/2) : e-d < 2 := by
  by_contra! hge
  have h₁ := mul_nonneg (show 0 ≤ e-d-2 by linarith) (show 0 ≤ 2*N-e-d-2 by linarith)
  have h₂ := mul_nonneg (show 0 ≤ 710-d by linarith) (show 0 ≤ 710+d by linarith)
  nlinarith

end H2CornerInequalities
end


noncomputable section
namespace H2CornerArc
section Board
open H2CornerCells
variable {N : ℕ}

private theorem flip_flip (left : Bool) (j : Fin (N+1)) : flip left (flip left j)=j := by
  cases left <;> simp [H2CornerCells.flip]

def rowLeg (i r : Fin (N+1)) : ℤ := (N:ℤ)-i-r.rev
def colLeg (left : Bool) (j c : Fin (N+1)) : ℤ := (N:ℤ)-columnDepth left j-flip left c

theorem both_legs (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (d : Fin (N+1) × Fin (N+1)) (i : Fin (N+1)) :
    rowLeg i (toRows σ left d).1 = (N:ℤ)-i-d.1 ∧
    colLeg left (σ i) (σ (toRows σ left d).2) = (N:ℤ)-columnDepth left (σ i)-d.2 := by
  simp only [rowLeg,colLeg,toRows,Equiv.apply_symm_apply,Fin.rev_rev,flip_flip,and_self]

theorem legs_inj (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {p q : Fin (N+1) × Fin (N+1)} (x : rowLeg i p.1 = rowLeg i q.1)
    (y : colLeg left (σ i) (σ p.2) = colLeg left (σ i) (σ q.2)) : p=q := by
  unfold rowLeg at x
  unfold colLeg at y
  have a : p.1.rev = q.1.rev := Fin.ext (by omega)
  have b : flip left (σ p.2) = flip left (σ q.2) := Fin.ext (by omega)
  have r := congrArg Fin.rev a
  have c := congrArg (flip left) b
  rw [flip_flip,flip_flip] at c
  exact Prod.ext (by simpa only [Fin.rev_rev] using r) (σ.injective c)

end Board
end H2CornerArc
end

noncomputable section
namespace H2RankedCorners

open Finset H2CornerCells H2CornerAnchors

variable {N : ℕ}

theorem floor_between {x : ℝ} (positive : 0 ≤ x) {K : ℕ} (bound : x < (K:ℝ) := by linarith) :
    ∃ k : ℕ, (k:ℝ) ≤ x ∧ x < (k:ℝ)+1 := by
  classical
  have existsN : ∃ n : ℕ, x < (n:ℝ) := ⟨K,bound⟩
  have above := Nat.find_spec existsN
  cases e : Nat.find existsN with
  | zero => rw [e] at above; simp at above; linarith
  | succ k =>
    refine ⟨k,?_,?_⟩
    · by_contra! h
      have m := Nat.find_min' existsN h
      omega
    · simpa [e] using above

theorem ceil_between {x : ℝ} (positive : 0 < x) {K : ℕ} (bound : x ≤ (K:ℝ)) :
    ∃ h : ℕ, x ≤ (h:ℝ) ∧ ((h-1:ℕ):ℝ) < x ∧ (h:ℝ) ≤ x+1 := by
  classical
  have existsN : ∃ n : ℕ, x ≤ (n:ℝ) := ⟨K,bound⟩
  have above := Nat.find_spec existsN
  cases e : Nat.find existsN with
  | zero => rw [e] at above; simp at above; linarith
  | succ k =>
    have lower : (k:ℝ) < x := by
      by_contra! h
      have m := Nat.find_min' existsN h
      omega
    exact ⟨k+1,by simpa [e] using above,by simpa using lower,by push_cast; linarith⟩

private theorem rev_coe (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have h : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

theorem coordinate_bounds (left : Bool) (i j : Fin (N+1))
    (upper : i < i.rev) (side : anchorSide left j) :
    2*(i:ℝ) ≤ N ∧ 2*(columnDepth left j:ℝ) ≤ N := by
  have h : i.val < i.rev.val := upper
  have r := rev_coe i
  have c := rev_coe j
  constructor
  · exact_mod_cast (show 2*(i:ℤ) ≤ N by omega)
  · cases left
    · change j.rev.val < j.val at side
      change 2*(j.rev.val:ℝ) ≤ N
      exact_mod_cast (show 2*(j.rev:ℤ) ≤ N by omega)
    · change j.val < j.rev.val at side
      change 2*(j.val:ℝ) ≤ N
      exact_mod_cast (show 2*(j:ℤ) ≤ N by omega)

private theorem weight_eq (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1)) :
    (weight σ i:ℝ) = (i:ℝ)*(N-i) + (columnDepth left (σ i):ℝ)*(N-columnDepth left (σ i)) := by
  have e : weight σ i = (i:ℤ)*(N-i) +
      (columnDepth left (σ i):ℤ)*(N-columnDepth left (σ i)) := by
    cases left <;> simp only [columnDepth,weight,Bool.false_eq_true,if_false,if_true,rev_coe]
    ring
  exact_mod_cast e

/-- The rank bound on an actual corner anchor bounds its sum of depths. -/
theorem depth_of_rank (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (upper : i < i.rev) (side : anchorSide left (σ i)) {u : ℝ}
    (hn : 0 < (N:ℝ)) (rank : (weight σ i:ℝ) ≤ u*(N-u)) :
    (i:ℝ)+columnDepth left (σ i) ≤ u := by
  obtain ⟨a,b⟩ := coordinate_bounds left i (σ i) upper side
  let x : ℝ := i
  let y : ℝ := columnDepth left (σ i)
  have xp : 0 ≤ x := Nat.cast_nonneg _
  have yp : 0 ≤ y := Nat.cast_nonneg _
  change 2*x ≤ N at a
  change 2*y ≤ N at b
  rw [weight_eq σ left i] at rank
  change x*(N-x)+y*(N-y) ≤ u*(N-u) at rank
  change x+y ≤ u
  have mid : 2*(x+y) ≤ N := by
    by_contra! h
    nlinarith only [mul_pos hn (sub_pos.mpr h),mul_nonneg xp (sub_nonneg.mpr a),
      mul_nonneg yp (sub_nonneg.mpr b),rank,sq_nonneg ((N:ℝ)-2*u)]
  by_contra! fail
  have sep : 0 < (N:ℝ)-(x+y)-u := by linarith
  nlinarith only [mul_pos (sub_pos.mpr fail) sep, mul_nonneg xp yp,rank]

/-- For h=ceil(s), every depth actually occurring in the triangular set is
strictly below s. This strictness survives the integer rank cutoff. -/
theorem height_of_rank (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {u s : ℝ} {t : ℤ} {h : ℕ} (hn : 0 < (N:ℝ))
    (rank : weight σ i ≤ t) (threshold : (t:ℝ) = u*(N-u))
    (depth : (i:ℝ)+columnDepth left (σ i) ≤ u)
    (scale : (N:ℝ)*s ≤ N*u-3*u^2/2) (rounding : ((h-1:ℕ):ℝ) < s) :
    cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t := by
  rw [cornerCost_weight]
  have rank' : (weight σ i:ℝ) ≤ t := by exact_mod_cast rank
  have z := mul_le_mul_of_nonneg_left depth hn.le
  have r := mul_lt_mul_of_pos_left rounding hn
  have e : (N:ℝ)*(i+columnDepth left (σ i))+(weight σ i:ℝ)+2*N*(h-1:ℕ) < 4*(t:ℝ) := by
    nlinarith only [z,r,scale,rank',threshold]
  exact_mod_cast e

private theorem opposite_row (σ : Equiv.Perm (Fin (N+1))) (r j : Fin (N+1))
    (upper : r < r.rev) {u : ℝ} {t : ℤ} (hi : 4*u ≤ N)
    (threshold : (t:ℝ) = u*(N-u)) (far : 2*(N:ℤ)^2-4*t < edge σ r j) :
    (j.rev:ℝ) < 2*u := by
  have revR : (r.rev:ℝ) = N-r := by exact_mod_cast rev_coe r
  have revJ : (j.rev:ℝ) = N-j := by exact_mod_cast rev_coe j
  have rle : (r:ℝ) ≤ r.rev := by exact_mod_cast (show r.val ≤ r.rev.val from upper.le)
  have rn : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have jn : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  have pc (a : Fin (N+1)) : (σ a:ℝ) ≤ N := by
    exact_mod_cast (show (σ a).val ≤ N from Nat.le_of_lt_succ (σ a).isLt)
  have p0 (a : Fin (N+1)) : 0 ≤ (σ a:ℝ) := Nat.cast_nonneg _
  have bound : 2*(N:ℝ)^2-4*(t:ℝ) < ((r:ℝ)-j)^2+((σ r:ℝ)-σ j)^2 := by
    unfold edge at far
    exact_mod_cast far
  by_contra! fail
  have h₁ : 0 ≤ (N:ℝ)-2*u-((r:ℝ)-j) := by linarith
  have h₂ : 0 ≤ (N:ℝ)-2*u+((r:ℝ)-j) := by linarith
  have h₃ : 0 ≤ (N:ℝ)-((σ r:ℝ)-σ j) := by linarith [pc r,p0 j]
  have h₄ : 0 ≤ (N:ℝ)+((σ r:ℝ)-σ j) := by linarith [pc j,p0 r]
  nlinarith only [mul_nonneg h₁ h₂,mul_nonneg h₃ h₄,bound,threshold]

/-- The opposite row of every sufficiently long edge lies in a single
boundary strip after choosing the rare upper representative. -/
theorem local_colors (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {t : ℤ} {u : ℝ}
    (pos : 0 ≤ u) (hi : 4*u ≤ N) (threshold : (t:ℝ) = u*(N-u))
    (few : (below σ t).card ≤ 8) : ((highColors σ t).card:ℝ) ≤ 8*(2*u+1) := by
  have cap : 2*t ≤ (N:ℤ)^2 := by
    have e : 2*(t:ℝ) ≤ (N:ℝ)^2 := by nlinarith only [threshold,sq_nonneg ((N:ℝ)-u),sq_nonneg u]
    exact_mod_cast e
  let C := fun r : Fin (N+1) => (farPartners σ r t).image (edge σ r)
  have sub : highColors σ t ⊆ (below σ t).biUnion C := by
    intro c hc
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hc
    have far := (mem_filter.mp hij).2.2
    obtain ⟨r,hr,w,eq⟩ := edge_from_rare σ hs cap i j far
    exact mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,by rwa [eq]⟩,eq⟩⟩
  obtain ⟨k,klow,khigh⟩ := floor_between (show 0≤2*u by linarith)
    (K := N+1) (by push_cast; linarith)
  let m := k+1
  have one (r : Fin (N+1)) (hr : r ∈ below σ t) : (C r).card ≤ m := by
    apply card_image_le.trans
    rw [← card_range m]
    apply card_le_card_of_injOn (fun j : Fin (N+1) => j.rev.val)
    · intro j hj
      have e := opposite_row σ r j (mem_filter.mp (mem_filter.mp hr).1).2 hi threshold (mem_filter.mp hj).2
      apply mem_range.mpr
      have v : (j.rev.val:ℝ) < (k+1:ℕ) := by push_cast; linarith
      exact_mod_cast v
    · intro i _ j _ h
      simpa using congrArg Fin.rev (Fin.ext h : i.rev=j.rev)
  have count : (highColors σ t).card ≤ 8*m := calc
    _ ≤ ((below σ t).biUnion C).card := card_le_card sub
    _ ≤ ∑ r ∈ below σ t, (C r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ below σ t, m := sum_le_sum one
    _ = (below σ t).card*m := by simp
    _ ≤ 8*m := Nat.mul_le_mul_right _ few
  have realCount : ((highColors σ t).card:ℝ) ≤ 8*(m:ℝ) := by exact_mod_cast count
  have fm : (m:ℝ) ≤ 2*u+1 := by
    dsimp [m]
    push_cast
    linarith
  linarith
end H2RankedCorners
end

noncomputable section
/- Small ninth-weight corners on a half-turn invariant rook board. -/
namespace H2SparseCorners
open Finset H2CornerCells H2CornerAnchors

variable {N : ℕ}

theorem other_sum_le790 {N a b x y : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (short : a+b ≤ 710)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xn : x ≤ N) (yn : y ≤ N)
    (eq : (N-a)^2+(N-b)^2 = (N-x)^2+(N-y)^2) (hn : 63813 ≤ N := by exact_mod_cast hn) : x+y ≤ a+b := by
  have eN : x+y ≤ N := by
    by_contra! bad
    have c := mul_nonneg (show 0 ≤ N-x by omega) (show 0 ≤ N-y by omega)
    have d := mul_nonneg (show 0 ≤ x+y-N by omega) (show 0 ≤ 3*N-x-y by omega)
    have p := mul_pos (show 0 < N by omega) (show 0 < N-2*(a+b) by omega)
    nlinarith only [c,d,p,eq,sq_nonneg a,sq_nonneg b]
  have band : 4*N*((x+y)-(a+b)) ≤ 2*(x+y)^2-(a+b)^2 := by
    nlinarith only [eq,mul_nonneg hx hy,sq_nonneg (a-b)]
  have bandR : 4*(N:ℝ)*(((x+y:ℤ):ℝ)-((a+b:ℤ):ℝ)) ≤
      2*((x+y:ℤ):ℝ)^2-((a+b:ℤ):ℝ)^2 := by exact_mod_cast band
  have sep := H2CornerInequalities.one_sum790 (N:ℝ) ((a+b:ℤ):ℝ) ((x+y:ℤ):ℝ)
    (by exact_mod_cast hn) (by exact_mod_cast (show 0 ≤ a+b by omega))
    (by exact_mod_cast short) (by exact_mod_cast eN) (by linarith only [bandR])
  have lt : x+y-(a+b) < 2 := by exact_mod_cast sep
  have parity := congrArg (fun z : ℤ => z%2) eq
  change ((N-a)^2+(N-b)^2)%2 = ((N-x)^2+(N-y)^2)%2 at parity
  rw [H2UniformCorners.deficit_sum_parity,H2UniformCorners.deficit_sum_parity] at parity
  omega

private def deficits (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (p : Fin (N+1) × Fin (N+1)) : ℕ × ℕ :=
  (i.val+p.1.rev.val, columnDepth left (σ i)+(flip left (σ p.2)).val)

private theorem cell_data (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h) :
    let z := deficits σ left i p
    ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2 = H2Bridge.view σ p i ∧
      z.1+z.2 ≤ i.val+columnDepth left (σ i)+(h-1) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
  have small := (mem_filter.mp hd).2
  have inv (j : Fin (N+1)) : flip left (flip left j) = j := by
    cases left <;> simp [H2CornerCells.flip]
  simp only [deficits,toRows,Fin.rev_rev,Equiv.apply_symm_apply,inv,Nat.cast_add]
  rw [show H2Bridge.view σ (d.1.rev,σ.symm (flip left d.2)) i =
    H2Bridge.view σ (toRows σ left d) i from rfl, view_offsets]
  exact ⟨by ring,by omega⟩

theorem circle_two790 (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    (h : ℕ) (c : ℤ) (hn : 63813 ≤ N)
    (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 710) :
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i=c)).card ≤ 2 := by
  let T := (cells σ left h).filter (fun p => H2Bridge.view σ p i=c)
  let S := T.image (deficits σ left i)
  have count : S.card=T.card := by
    apply card_image_of_injective
    intro p q eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    apply H2CornerArc.legs_inj σ left i
    · unfold H2CornerArc.rowLeg
      omega
    · unfold H2CornerArc.colLeg
      omega
  have data (z : ℕ × ℕ) (hz : z ∈ S) :
      ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2=c ∧ z.1+z.2 ≤ 710 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨pc,col⟩ := mem_filter.mp hp
    have e := cell_data σ left i pc
    exact ⟨e.1.trans col,e.2.trans depth⟩
  have compare {p q : ℕ × ℕ} (hp : p ∈ S) (hq : q ∈ S) : q.1+q.2 ≤ p.1+p.2 := by
    have a := data p hp
    have b := data q hq
    have upper : (q.1:ℤ) ≤ N ∧ (q.2:ℤ) ≤ N := by omega
    have e := other_sum_le790 (Int.natCast_nonneg p.1)
      (Int.natCast_nonneg p.2) (by exact_mod_cast a.2) (Int.natCast_nonneg q.1)
      (Int.natCast_nonneg q.2) upper.1 upper.2 (a.1.trans b.1.symm)
    exact_mod_cast e
  change T.card ≤ 2
  rw [← count]
  rcases S.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · simp [empty]
  · have e := H2UniformCorners.circle_points S N (p.1+p.2) (p.1+p.2) c
        (fun q hq => ⟨compare hq hp,compare hp hq⟩) (fun q hq => (data q hq).1)
    simpa using e

private theorem rev_number (i : Fin (N+1)) : (i.rev:ℤ) = N-i := by
  have e : i.rev.val+i.val=N := by rw [Fin.val_rev]; have := i.isLt; omega
  omega

private def rowDef (i j : Fin (N+1)) : ℤ := (N:ℤ)-|(i:ℤ)-j|

private theorem rowDef_range (i j : Fin (N+1)) :
    0 ≤ rowDef i j ∧ rowDef i j ≤ N := by
  have a := i.isLt
  have b := j.isLt
  unfold rowDef
  constructor
  · apply sub_nonneg.mpr
    rw [abs_le]
    omega
  · linarith only [abs_nonneg ((i:ℤ)-j)]

private theorem edge_norm (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) :
    ((N:ℤ)-rowDef i j)^2+((N:ℤ)-rowDef (σ i) (σ j))^2 = edge σ i j := by
  simp only [rowDef,sub_sub_cancel,sq_abs,edge]

private theorem old_sum (σ : Equiv.Perm (Fin (N+1))) (left : Bool) (i : Fin (N+1))
    {h : ℕ} {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left h)
    (hn : 63813 ≤ N) (depth : i.val+columnDepth left (σ i)+(h-1) ≤ 710)
    {r w : Fin (N+1)} (eq : H2Bridge.view σ p i = edge σ r w) :
    rowDef r w + rowDef (σ r) (σ w) ≤ i.val+columnDepth left (σ i)+(h-1:ℕ) := by
  have v := cell_data σ left i hp
  let z := deficits σ left i p
  have a := rowDef_range r w
  have b := rowDef_range (σ r) (σ w)
  have short : z.1+z.2 ≤ 710 := v.2.trans depth
  have e := other_sum_le790 (Int.natCast_nonneg z.1)
    (Int.natCast_nonneg z.2) (by exact_mod_cast short) a.1 b.1 a.2 b.2
    ((v.1.trans eq).trans (edge_norm σ r w).symm)
  have bound : (z.1:ℤ)+z.2 ≤ i.val+columnDepth left (σ i)+(h-1:ℕ) := by exact_mod_cast v.2
  exact e.trans bound

private theorem edge_comm (σ : Equiv.Perm (Fin (N+1))) (i j : Fin (N+1)) :
    edge σ i j = edge σ j i := by unfold edge; ring

private theorem symmetry_inverse (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * σ.symm * Fin.revPerm = σ.symm := by
  apply Equiv.ext
  intro i
  change (σ.symm i.rev).rev = σ.symm i
  apply σ.injective
  rw [reverse_column σ hs,Equiv.apply_symm_apply,Fin.rev_rev,Equiv.apply_symm_apply]

end H2SparseCorners
end

namespace H2SparseCorners
open Finset H2CornerCells H2CornerAnchors

variable {N : ℕ}

/-- On a specified deficit diagonal, exchanging the two end depths preserves
the color by the half-turn. Count just the half with the smaller end first. -/
private def linePairs (N k : ℕ) : Finset (Fin (N+1) × Fin (N+1)) :=
  univ.filter fun p => p.1.val ≤ p.2.val ∧ p.1.val+p.2.val = k

private def lineColors (σ : Equiv.Perm (Fin (N+1))) (k : ℕ) : Finset ℤ :=
  (linePairs N k).image fun p => edge σ p.1 p.2.rev

private theorem lineColors_card (σ : Equiv.Perm (Fin (N+1))) {k : ℕ} (hk : k ≤ 195) :
    (lineColors σ k).card ≤ 98 := by
  refine card_image_le.trans ?_
  suffices (linePairs N k).card ≤ (range 98).card by simpa using this
  apply card_le_card_of_injOn (fun p : Fin (N+1) × Fin (N+1) => p.1.val)
  · intro p hp
    obtain ⟨le,eq⟩ := (mem_filter.mp hp).2
    exact mem_range.mpr (show p.1.val < 98 by omega)
  · intro p hp q hq eq
    change p.1.val = q.1.val at eq
    have a := (mem_filter.mp hp).2.2
    have b := (mem_filter.mp hq).2.2
    exact Prod.ext (Fin.ext eq) (Fin.ext (by omega))

private theorem line_mem_le (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {k : ℕ}
    {r w : Fin (N+1)} (ord : r ≤ w) (gap : rowDef r w = k) :
    edge σ r w ∈ lineColors σ k := by
  have h : (r:ℤ) ≤ w := by exact_mod_cast (show r.val ≤ w.val from ord)
  rw [rowDef,abs_of_nonpos (sub_nonpos.mpr h)] at gap
  have rev := rev_number w
  have sum : r.val+w.rev.val = k := by omega
  rcases le_total r.val w.rev.val with le|le
  · exact mem_image.mpr ⟨(r,w.rev),mem_filter.mpr ⟨mem_univ _,le,sum⟩,by simp⟩
  · refine mem_image.mpr ⟨(w.rev,r),mem_filter.mpr
      ⟨mem_univ _,le,(Nat.add_comm _ _).trans sum⟩,?_⟩
    exact (edge_rev σ hs w r).trans (edge_comm σ w r)

private theorem line_mem (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) {k : ℕ}
    {r w : Fin (N+1)} (gap : rowDef r w = k) : edge σ r w ∈ lineColors σ k := by
  rcases le_total r w with h|h
  · exact line_mem_le σ hs h gap
  · rw [edge_comm σ r w]
    apply line_mem_le σ hs h
    simpa only [rowDef,abs_sub_comm (w:ℤ) (r:ℤ)] using gap

private theorem line_sum {M a b x y : ℤ} (hn : 63813 ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (short : a+b ≤ 710)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (xn : x ≤ M) (yn : y ≤ M)
    (eq : (M-a)^2+(M-b)^2 = (M-x)^2+(M-y)^2) : a+b = x+y := by
  have down := other_sum_le790 ha hb short hx hy xn yn eq hn
  have up := other_sum_le790 hx hy (down.trans short) ha hb
    (by omega) (by omega) eq.symm hn
  exact le_antisymm up down

private theorem line_cover (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 63813 ≤ N)
    (left : Bool) (i : Fin (N+1)) (near : i.val + columnDepth left (σ i) ≤ 195)
    {p : Fin (N+1) × Fin (N+1)} (hp : p ∈ cells σ left 512) (row : p.1.rev = 0)
    (old : H2Bridge.view σ p i ∈ H2Bridge.colors σ) :
    H2Bridge.view σ p i ∈ lineColors σ i.val ∪ lineColors σ.symm i.val := by
  obtain ⟨⟨r,w⟩,_,eq⟩ := mem_image.mp old
  change edge σ r w = H2Bridge.view σ p i at eq
  let z := deficits σ left i p
  have h := cell_data σ left i hp
  have small : z.1+z.2 ≤ 710 := h.2.trans (by omega)
  have same : z.1 = i.val := by simp [z,deficits,row]
  have a := rowDef_range r w
  have b := rowDef_range (σ r) (σ w)
  have cmp : ((N:ℤ)-z.1)^2+((N:ℤ)-z.2)^2 =
      ((N:ℤ)-rowDef r w)^2+((N:ℤ)-rowDef (σ r) (σ w))^2 :=
    (h.1.trans eq.symm).trans (edge_norm σ r w).symm
  have sums := line_sum (by exact_mod_cast hn) (Int.natCast_nonneg z.1)
    (Int.natCast_nonneg z.2) (by exact_mod_cast small) a.1 b.1 a.2 b.2 cmp
  rw [←eq]
  apply mem_union.mpr
  rcases H2UniformCorners.ordered_coordinates _ _ _ _ _ sums cmp with e|e
  · left
    exact line_mem σ hs (e.1.symm.trans (by rw [same]))
  · right
    have mem := line_mem σ.symm (symmetry_inverse σ hs) (r := σ r) (w := σ w)
      (k := i.val) (e.1.symm.trans (by rw [same]))
    have transpose : edge σ.symm (σ r) (σ w) = edge σ r w := by
      simp only [edge,Equiv.symm_apply_apply]
      ring
    rwa [transpose] at mem


private theorem line_hits (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 63813 ≤ N)
    (left : Bool) (i : Fin (N+1)) (near : i.val+columnDepth left (σ i) ≤ 195)
    (s : Finset (Fin (N+1) × Fin (N+1))) (sub : s ⊆ cells σ left 512)
    (row : ∀ p ∈ s, p.1.rev = 0) :
    (s.filter (fun p => H2Bridge.view σ p i ∈ H2Bridge.colors σ)).card ≤ 196 := by
  have ik : i.val ≤ 195 := by omega
  have count : (lineColors σ i.val ∪ lineColors σ.symm i.val).card ≤ 196 :=
    (card_union_le _ _).trans (Nat.add_le_add (lineColors_card σ ik) (lineColors_card σ.symm ik))
  refine le_trans ?_ count
  apply card_le_card_of_injOn (fun p => H2Bridge.view σ p i)
  · intro p hp
    obtain ⟨mem,old⟩ := mem_filter.mp hp
    exact line_cover σ hs hn left i near (sub mem) (row p mem) old
  · intro p hp q hq eq
    have ps := (mem_filter.mp hp).1
    have qs := (mem_filter.mp hq).1
    have u := cell_data σ left i (sub ps)
    have v := cell_data σ left i (sub qs)
    let a := deficits σ left i p
    let b := deficits σ left i q
    have sa : a.1+a.2 ≤ 710 := u.2.trans (by omega)
    have sb : b.1+b.2 ≤ 710 := v.2.trans (by omega)
    have same : a.1 = b.1 := by simp [a,b,deficits,row p ps,row q qs]
    have sums := line_sum (M := (N:ℤ)) (by exact_mod_cast hn)
      (Int.natCast_nonneg a.1) (Int.natCast_nonneg a.2) (by exact_mod_cast sa)
      (Int.natCast_nonneg b.1) (Int.natCast_nonneg b.2) (by omega) (by omega)
      ((u.1.trans eq).trans v.1.symm)
    have second : a.2 = b.2 := by omega
    apply H2CornerArc.legs_inj σ left i
    · unfold H2CornerArc.rowLeg
      rw [row p ps,row q qs]
    · unfold H2CornerArc.colLeg
      simp only [a,b,deficits] at second
      omega


/-- Five near-corner anchors can be tested on one row. At most two of its
512 positions are disallowed, and each anchor has at most 196 old hits. -/
theorem short_line (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (hn : 63813 ≤ N)
    (left : Bool) (A : Finset (Fin (N+1))) (five : A.card=5)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (near : ∀ i ∈ A, i.val+columnDepth left (σ i) ≤ 195) :
    H2Bridge.certificate σ := by
  let u := (0 : Fin (N+1)).rev
  let off (j : Fin 512) : Fin (N+1) × Fin (N+1) :=
    (0,⟨j.val,by have := j.isLt; omega⟩)
  let f (j : Fin 512) := toRows σ left (off j)
  let X := univ.image f
  let s := X.filter fun p => p.1 ≠ p.2 ∧ p.1.rev ≠ p.2
  have all : X.card = 512 := by
    have inj : Function.Injective f := by
      intro j k eq
      have h : off j = off k := toRows_injective σ left eq
      exact Fin.ext (congrArg (fun z => z.2.val) h)
    rw [show X = univ.image f from rfl,card_image_of_injective _ inj,
      card_univ,Fintype.card_fin]
  have fixed : ∀ p ∈ X, p.1 = u := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    rfl
  have sub : s ⊆ cells σ left 512 := by
    intro p hp
    obtain ⟨mem,ok⟩ := mem_filter.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    refine mem_filter.mpr ⟨mem_image.mpr ⟨off j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩,ok⟩
    simp [off]
  have sX : s ⊆ X := filter_subset _ _
  have row : ∀ p ∈ s, p.1.rev = 0 := by
    intro p hp
    rw [fixed _ (sX hp)]
    exact Fin.rev_rev _
  have plenty : 510 ≤ s.card := by
    have deleted : X \ s ⊆ {(u,u),(u,u.rev)} := by
      intro p hp
      obtain ⟨mem,out⟩ := mem_sdiff.mp hp
      have eq := fixed _ mem
      by_cases h : p.1 = p.2
      · exact mem_insert.mpr (Or.inl (Prod.ext eq (h.symm.trans eq)))
      have mate : p.1.rev = p.2 := Classical.byContradiction fun ne =>
        out (mem_filter.mpr ⟨mem,h,ne⟩)
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr
        (Prod.ext eq (mate.symm.trans (congrArg Fin.rev eq)))))
    have few : (X \ s).card ≤ 2 :=
      (card_le_card deleted).trans (by
        have h := card_insert_le (u,u) ({(u,u.rev)} : Finset _)
        simpa only [card_singleton] using h)
    have total := card_sdiff_add_card_eq_card sX
    omega
  have one : (s.image Prod.fst).card ≤ 1 := by
    suffices s.image Prod.fst ⊆ {u} from (card_le_card this).trans (by simp)
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_singleton.mpr (fixed _ (sX hp))
  have fits : 2*512 ≤ N+1 := by omega
  refine ⟨s,A,H2Bridge.colors σ,196,1,
    fun _ hp => admissible σ hs left fits (sub hp),
    fun _ hp i hi => anchor_stays σ left fits (sub hp) (anchors i hi).1 (anchors i hi).2,
    fun _ _ _ _ h => h,fun i hi => line_hits σ hs hn left i (near i hi) s sub row,one,?_⟩
  rw [five,show Nat.choose 5 2 = 10 by decide]
  omega

end H2SparseCorners


/-
# Counting nontrivial ordered pairs on circles in a triangular corner

Use the primitive direction of the displacement, a bin of width the larger
component, and two distinct indices recording the orientation and scale.
The components are unequal, so the slope count has no diagonal term.
-/

namespace NewCircle20
open Finset

abbrev Point := ℕ × ℕ

def pts (_N _a _b C : ℕ) : Finset Point :=
  ((range (C+1)) ×ˢ (range (C+1))).filter fun p => p.1 + p.2 ≤ C

def norm (N a b : ℕ) (p : Point) : ℤ :=
  ((N : ℤ) - a - p.1)^2 + ((N : ℤ) - b - p.2)^2

def pairs (N a b C : ℕ) : Finset (Point × Point) :=
  ((pts N a b C) ×ˢ (pts N a b C)).filter fun z =>
    z.1 ≠ z.2 ∧ norm N a b z.1 = norm N a b z.2 ∧
    ¬ ((N : ℤ) - a - z.1.1 = (N : ℤ) - b - z.2.2 ∧
       (N : ℤ) - b - z.1.2 = (N : ℤ) - a - z.2.1)

def J (N a b C : ℕ) : ℕ := (pairs N a b C).card

private def Line (N a b s t d u v : ℕ) : Prop :=
  2*s*(a+u) + d*s*s + 2*t*N = 2*t*(b+v) + d*t*t + 2*s*N

private structure Ray (N a b C s t d u v : ℕ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hd : 0 < d
  cop : Nat.Coprime s t
  ne : s ≠ t
  room : u+v+d*max s t ≤ C
  line : Line N a b s t d u v

private def pose (rev : Bool) (s t d u v : ℕ) : Point × Point :=
  let p := (u,v+d*t)
  let q := (u+d*s,v)
  if rev then (q,p) else (p,q)

private theorem line_of_eq {N a b s t d u v : ℕ} (hd : 0 < d)
    (eq : norm N a b (u,v+d*t) = norm N a b (u+d*s,v)) :
    Line N a b s t d u v := by
  change ((N : ℤ) - a - u)^2 + ((N : ℤ) - b - (v+d*t : ℕ))^2 =
    ((N : ℤ) - a - (u+d*s : ℕ))^2 + ((N : ℤ) - b - v)^2 at eq
  push_cast at eq
  have hz : (d : ℤ) ≠ 0 := by omega
  unfold Line
  zify
  apply mul_left_cancel₀ hz
  linear_combination -eq

private theorem no_equal_steps {N a b s t d u v : ℕ} (hs : 0 < s)
    (line : Line N a b s t d u v)
    (ne : ¬ ((N : ℤ) - a - u = (N : ℤ) - b - v ∧
       (N : ℤ) - b - (v+d*t : ℕ) = (N : ℤ) - a - (u+d*s : ℕ))) :
    s ≠ t := by
  intro e
  subst t
  unfold Line at line
  have hh : a+u = b+v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*s by omega)
    omega
  apply ne
  constructor <;> omega

private theorem decompose {N a b C : ℕ} {p q : Point}
    (hp : p.1 + p.2 ≤ C) (hq : q.1 + q.2 ≤ C)
    (hx : p.1 < q.1) (hy : q.2 < p.2)
    (eq : norm N a b p = norm N a b q)
    (ne : ¬ ((N : ℤ) - a - p.1 = (N : ℤ) - b - q.2 ∧
      (N : ℤ) - b - p.2 = (N : ℤ) - a - q.1)) :
    ∃ s t d u v, Ray N a b C s t d u v ∧ p = (u,v+d*t) ∧ q = (u+d*s,v) := by
  let dx := q.1 - p.1
  let dy := p.2 - q.2
  let d := Nat.gcd dx dy
  let s := dx / d
  let t := dy / d
  have x : 0 < dx := Nat.sub_pos_of_lt hx
  have y : 0 < dy := Nat.sub_pos_of_lt hy
  have hd : 0 < d := Nat.gcd_pos_of_pos_left dy x
  have hs : 0 < s := Nat.div_gcd_pos_of_pos_left dy x
  have ht : 0 < t := Nat.div_gcd_pos_of_pos_right dx y
  have es : d*s = dx := Nat.mul_div_cancel' (Nat.gcd_dvd_left dx dy)
  have et : d*t = dy := Nat.mul_div_cancel' (Nat.gcd_dvd_right dx dy)
  have ex : p.1+d*s = q.1 := by rw [es]; exact Nat.add_sub_of_le hx.le
  have ey : q.2+d*t = p.2 := by rw [et]; exact Nat.add_sub_of_le hy.le
  have ep : p = (p.1,q.2+d*t) := by rw [ey]
  have eq' : q = (p.1+d*s,q.2) := by rw [ex]
  have line : Line N a b s t d p.1 q.2 := line_of_eq hd (by rw [ey, ex]; exact eq)
  have sep : s ≠ t := no_equal_steps hs line (by rw [ey, ex]; exact ne)
  have room : p.1 + q.2 + d*max s t ≤ C := by
    rcases le_total s t with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  exact ⟨s,t,d,p.1,q.2,
    ⟨hs,ht,hd,Nat.coprime_div_gcd_div_gcd hd,sep,room,line⟩,ep,eq'⟩

private theorem opp {N a b C : ℕ} {p q : Point}
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hn : 8*C < N)
    (hp : p.1 + p.2 ≤ C) (hq : q.1 + q.2 ≤ C)
    (hne : p ≠ q) (eq : norm N a b p = norm N a b q) :
    (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  have both : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  have px : 0 < (N : ℤ) - a - p.1 := by omega
  have py : 0 < (N : ℤ) - b - p.2 := by omega
  have qx : 0 < (N : ℤ) - a - q.1 := by omega
  have qy : 0 < (N : ℤ) - b - q.2 := by omega
  have cmp (x y z t : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (ht : 0 < t) (he : x^2 + y^2 = z^2 + t^2) (lt : x < z) : t < y := by
    by_contra! bad
    linarith only [he, mul_pos (sub_pos.mpr lt) (add_pos hz hx),
      mul_nonneg (sub_nonneg.mpr bad) (add_pos ht hy).le]
  unfold norm at eq
  have x₁ := cmp _ _ _ _ px py qx qy eq
  have x₂ := cmp _ _ _ _ qx qy px py eq.symm
  rw [add_comm, add_comm (((N : ℤ)-a-q.1)^2)] at eq
  have y₁ := cmp _ _ _ _ py px qy qx eq
  have y₂ := cmp _ _ _ _ qy qx py px eq.symm
  omega

private theorem represent {N a b C : ℕ}
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hn : 8*C < N) :
    ∀ e ∈ pairs N a b C, ∃ (rev : Bool) (s t d u v : ℕ),
      Ray N a b C s t d u v ∧ e = pose rev s t d u v := by
  rintro ⟨p,q⟩ h
  obtain ⟨pq,hne,eq,ne⟩ := mem_filter.mp h
  obtain ⟨hp,hq⟩ := mem_product.mp pq
  have hp' : p.1 + p.2 ≤ C := (mem_filter.mp hp).2
  have hq' : q.1 + q.2 ≤ C := (mem_filter.mp hq).2
  rcases opp ha hb hn hp' hq' hne eq with hxy | hxy
  · obtain ⟨s,t,d,u,v,hr,ep,eq'⟩ :=
      decompose hp' hq' hxy.1 hxy.2 eq ne
    exact ⟨false,s,t,d,u,v,hr,Prod.ext ep eq'⟩
  · obtain ⟨s,t,d,u,v,hr,eq',ep⟩ :=
      decompose hq' hp' hxy.1 hxy.2 eq.symm (fun h => ne ⟨h.2.symm,h.1.symm⟩)
    exact ⟨true,s,t,d,u,v,hr,Prod.ext ep eq'⟩

private def slope (N a C s t : ℕ) : ℕ :=
  if t < s then s-t else (a+C) * max s t / N + (t-s)

private def order (rev : Bool) (m d : ℕ) : Point :=
  if rev then (m+d,m) else (m,m+d)

private def pack (N a C : ℕ) (rev : Bool) (s t d u v : ℕ) : ℕ × ℕ × Point :=
  (max s t, slope N a C s t, order rev ((u+v)/max s t) d)

private theorem slope_limits {N a b C s t d u v : ℕ}
    (hn : 0 < N) (r : Ray N a b C s t d u v) :
    s-t ≤ (a+C) * max s t / N ∧ t-s ≤ (b+C) * max s t / N := by
  have room := r.room
  have h1 := Nat.mul_le_mul_left d (le_max_left s t)
  have h2 := Nat.mul_le_mul_left d (le_max_right s t)
  have us : 2*u + d*s ≤ 2*C := by omega
  have vt : 2*v + d*t ≤ 2*C := by omega
  have line := r.line
  unfold Line at line
  constructor
  · rcases le_total s t with st | st
    · rw [Nat.sub_eq_zero_of_le st]
      exact Nat.zero_le _
    · rw [max_eq_left st, Nat.le_div_iff_mul_le hn, Nat.sub_mul]
      have bnd : s*N ≤ t*N + (a+C)*s := by
        linarith only [line, Nat.mul_le_mul_left s us, Nat.zero_le (2*t*(b+v)),
          Nat.zero_le (d*t*t)]
      omega
  · rcases le_total t s with st | st
    · rw [Nat.sub_eq_zero_of_le st]
      exact Nat.zero_le _
    · rw [max_eq_right st, Nat.le_div_iff_mul_le hn, Nat.sub_mul]
      have bnd : t*N ≤ s*N + (b+C)*t := by
        linarith only [line, Nat.mul_le_mul_left t vt, Nat.zero_le (2*s*(a+u)),
          Nat.zero_le (d*s*s)]
      omega

private theorem slope_unique {N a b C s t d u v s' t' d' u' v' : ℕ}
    (hn : 0 < N) (r : Ray N a b C s t d u v)
    (r' : Ray N a b C s' t' d' u' v')
    (eh : max s t = max s' t') (es : slope N a C s t = slope N a C s' t') :
    s = s' ∧ t = t' := by
  have h := (slope_limits hn r).1
  have h' := (slope_limits hn r').1
  have ne := r.ne
  have ne' := r'.ne
  unfold slope at es
  rw [← eh] at es h'
  split_ifs at es <;> omega

private theorem gap {s t u v w z : ℕ} (hs : 0 < s)
    (cp : Nat.Coprime s t) (eq : s*u + t*z = s*w + t*v)
    (lt : u < w) : u+v + max s t ≤ w+z := by
  have su : s*u < s*w := Nat.mul_lt_mul_of_pos_left lt hs
  have vz : v < z := by
    by_contra! bad
    have := Nat.mul_le_mul_left t bad
    omega
  have de : s*(w-u) = t*(z-v) := by
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  have tx : t ∣ w-u :=
    cp.symm.dvd_of_dvd_mul_left (by rw [de]; exact dvd_mul_right t _)
  have sy : s ∣ z-v :=
    cp.dvd_of_dvd_mul_left (by rw [← de]; exact dvd_mul_right s _)
  have tx' := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) tx
  have sy' := Nat.le_of_dvd (Nat.sub_pos_of_lt vz) sy
  omega

private theorem bin_lt {x y h : ℕ} (hh : 0 < h) (xy : x+h ≤ y) : x/h < y/h := by
  change x/h + 1 ≤ y/h
  rw [Nat.le_div_iff_mul_le hh, Nat.add_mul, Nat.one_mul]
  exact (Nat.add_le_add_right (Nat.div_mul_le_self x h) h).trans xy

private theorem bin_unique {N a b s t d u v w z : ℕ}
    (hs : 0 < s) (ht : 0 < t) (cp : Nat.Coprime s t)
    (l1 : Line N a b s t d u v) (l2 : Line N a b s t d w z)
    (same : (u+v)/max s t = (w+z)/max s t) : u = w ∧ v = z := by
  unfold Line at l1 l2
  have eq : s*u + t*z = s*w + t*v := by linarith only [l1,l2]
  have hh : 0 < max s t := lt_of_lt_of_le hs (le_max_left _ _)
  rcases lt_trichotomy u w with h | h | h
  · exact False.elim ((bin_lt hh (gap hs cp eq h)).ne same)
  · subst w
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ht (by omega)⟩
  · exact False.elim ((bin_lt hh (gap hs cp eq.symm h)).ne same.symm)

private theorem order_unique {rev rev' : Bool} {m m' d d' : ℕ}
    (hd : 0 < d) (hd' : 0 < d') (eq : order rev m d = order rev' m' d') :
    rev = rev' ∧ m = m' ∧ d = d' := by
  cases rev <;> cases rev' <;> simp [order] at eq ⊢ <;> omega

private theorem pack_unique {N a b C s t d u v s' t' d' u' v' : ℕ} {rev rev' : Bool}
    (hn : 0 < N) (r : Ray N a b C s t d u v)
    (r' : Ray N a b C s' t' d' u' v')
    (eq : pack N a C rev s t d u v = pack N a C rev' s' t' d' u' v') :
    pose rev s t d u v = pose rev' s' t' d' u' v' := by
  unfold pack at eq
  obtain ⟨eh,ee⟩ := Prod.mk.inj eq
  obtain ⟨es,eo⟩ := Prod.mk.inj ee
  obtain ⟨rfl,rfl⟩ := slope_unique hn r r' eh es
  obtain ⟨rfl,bins,rfl⟩ := order_unique r.hd r'.hd eo
  obtain ⟨rfl,rfl⟩ := bin_unique r.hs r.ht r.cop r.line r'.line bins
  rfl

private def width (N a b C h : ℕ) := (a+C)*h/N + (b+C)*h/N

private def bins (N a b C h : ℕ) : Finset (ℕ × ℕ × Point) :=
  ({h} : Finset ℕ) ×ˢ (Icc 1 (width N a b C h) ×ˢ (range (C/h+1)).offDiag)

private theorem order_mem {m d M : ℕ} (rev : Bool) (hd : 0 < d) (le : m+d ≤ M) :
    order rev m d ∈ (range (M+1)).offDiag := by
  cases rev <;> simp [order, mem_offDiag] <;> omega

private theorem pack_mem {N a b C s t d u v : ℕ} (rev : Bool)
    (hn : 0 < N) (r : Ray N a b C s t d u v) :
    pack N a C rev s t d u v ∈ (Icc 2 C).biUnion (bins N a b C) := by
  have hs := r.hs
  have ht := r.ht
  have hd := r.hd
  have ne := r.ne
  have room := r.room
  have hh : 2 ≤ max s t := by omega
  have h0 : 0 < max s t := by omega
  have hC : max s t ≤ C := by
    have := Nat.mul_le_mul_right (max s t) (show 1 ≤ d by omega)
    rw [Nat.one_mul] at this
    omega
  have bound : (u+v)/max s t + d ≤ C/max s t := by
    rw [Nat.le_div_iff_mul_le h0, Nat.add_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans room
  have inside : slope N a C s t ∈ Icc 1 (width N a b C (max s t)) := by
    obtain ⟨lo,hi⟩ := slope_limits hn r
    rw [mem_Icc]
    unfold slope width
    split <;> omega
  apply mem_biUnion.mpr
  refine ⟨max s t, mem_Icc.mpr ⟨hh,hC⟩, ?_⟩
  exact mem_product.mpr ⟨mem_singleton_self _, mem_product.mpr
    ⟨inside,order_mem rev hd bound⟩⟩

private theorem bins_card (N a b C h : ℕ) :
    (bins N a b C h).card = width N a b C h * (C/h * (C/h + 1)) := by
  simp only [bins, card_product, card_singleton, one_mul, Nat.card_Icc,
    Nat.add_sub_cancel, offDiag_card, card_range]
  rw [show (C/h+1)*(C/h+1) - (C/h+1) = C/h*(C/h+1) by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]]

private theorem circle_discrete {N a b C : ℕ}
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hn : 8*C < N) :
    J N a b C ≤ ∑ h ∈ Icc 2 C, width N a b C h * (C/h * (C/h+1)) := by
  classical
  have pos : 0 < N := by omega
  choose! rev s t d u v cert using represent ha hb hn
  let code := fun z => pack N a C (rev z) (s z) (t z) (d z) (u z) (v z)
  calc
    _ ≤ ((Icc 2 C).biUnion (bins N a b C)).card := by
      apply card_le_card_of_injOn code
      · intro z hz
        exact pack_mem (rev z) pos (cert z hz).1
      · intro z hz z' hz' eq
        exact (cert z hz).2.trans
          ((pack_unique pos (cert z hz).1 (cert z' hz').1 eq).trans (cert z' hz').2.symm)
    _ ≤ ∑ h ∈ Icc 2 C, (bins N a b C h).card := card_biUnion_le
    _ = _ := sum_congr rfl (fun h _ => bins_card N a b C h)

private theorem bound_height {N a b C h : ℕ} (hn : 0 < N) (hh : 0 < h) :
    ((width N a b C h * (C/h * (C/h+1)) : ℕ) : ℝ) ≤
      (((a : ℝ) + b + 2*C) / N) * (C : ℝ)^2 * (1/(h : ℝ)) +
      (((a : ℝ) + b + 2*C) / N) * C := by
  have Npos : 0 < (N : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (h : ℝ) := by exact_mod_cast hh
  let D := ((a : ℝ) + b + 2*C) / N
  let m := ((C/h : ℕ) : ℝ)
  have D0 : 0 ≤ D := by unfold D; positivity
  have m0 : 0 ≤ m := by unfold m; positivity
  have w : (width N a b C h : ℝ) ≤ D*h := by
    have hw : width N a b C h * N ≤ (a+b+2*C)*h := by
      unfold width
      rw [Nat.add_mul]
      linarith only [Nat.div_mul_le_self ((a+C)*h) N, Nat.div_mul_le_self ((b+C)*h) N]
    unfold D
    rw [div_mul_eq_mul_div, le_div_iff₀ Npos]
    exact_mod_cast hw
  have hm : m*h ≤ (C : ℝ) := by
    unfold m
    exact_mod_cast Nat.div_mul_le_self C h
  have low : m+1 ≤ (C : ℝ)/h+1 := by
    linarith only [(le_div_iff₀ hpos).mpr hm]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ (D*h)*(m*(m+1)) := mul_le_mul_of_nonneg_right w (by positivity)
    _ = D*(m*h)*(m+1) := by ring
    _ ≤ D*C*((C : ℝ)/h+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm D0) low (by positivity) (by positivity)
    _ = D*(C : ℝ)^2*(1/(h : ℝ)) + D*C := by ring

private theorem sum_heights (D : ℝ) (D0 : 0 ≤ D) {C : ℕ} (hc : 1 ≤ C) :
    (∑ h ∈ Icc 2 C, (D*(C : ℝ)^2*(1/(h : ℝ)) + D*C)) ≤
      D*(C : ℝ)^2 * ∑ h ∈ Icc 1 C, 1/(h : ℝ) := by
  have index : Icc 1 C = insert 1 (Icc 2 C) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  have one : 1 ∉ Icc 2 C := by simp
  have count : ((Icc 2 C).card : ℝ) ≤ C := by
    exact_mod_cast (show (Icc 2 C).card ≤ C by rw [Nat.card_Icc]; omega)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, index, sum_insert one,
    Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right count (show 0 ≤ D*C by positivity)]

/-- The ordered, non-swapped collisions on the triangular set of offsets. -/
theorem circle_bound {N a b C : ℕ}
    (ha : a ≤ N/2) (hb : b ≤ N/2) (hc : 1 ≤ C) (hn : 8*C < N) :
    (J N a b C : ℝ) ≤ ((a : ℝ) + b + 2*C) / N * (C : ℝ)^2 *
      ∑ h ∈ Icc 1 C, 1/(h : ℝ) := by
  have pos : 0 < N := by omega
  have disc : (J N a b C : ℝ) ≤
      ((∑ h ∈ Icc 2 C, width N a b C h * (C/h * (C/h+1)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (circle_discrete ha hb hn)
  rw [Nat.cast_sum] at disc
  refine disc.trans (le_trans ?_ (sum_heights _ (by positivity) hc))
  apply sum_le_sum
  intro h hh
  exact bound_height pos (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hh).1)

end NewCircle20


namespace NewCircle20
open Finset

noncomputable section

private def partialH (n : ℕ) : ℝ := ∑ h ∈ Icc 1 n, 1 / (h : ℝ)

private theorem partialH_step (n : ℕ) :
    partialH (n+1) = partialH n + 1 / ((n : ℝ)+1) := by
  unfold partialH
  rw [sum_Icc_succ_top (by omega),Nat.cast_add,Nat.cast_one]

private theorem chord_step (a b x : ℝ) (pos : 0 < x) (lo : a ≤ x) (hi : x ≤ b) :
    a*b*(1/x) ≤ a+b-x := by
  rw [← mul_div_assoc,mul_one,div_le_iff₀ pos]
  nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

-- Sum the chord of the reciprocal function, retaining the endpoint correction.
private theorem chord_sum (a b : ℕ) (ab : a ≤ b) :
    2*(a : ℝ)*b*(partialH b-partialH a) ≤
      ((b : ℝ)-a)*((a : ℝ)+b-1) := by
  have steps (n : ℕ) (an : a ≤ n) : n ≤ b →
      2*(a : ℝ)*b*(partialH n-partialH a) ≤
        ((n : ℝ)-a)*((a : ℝ)+2*b-n-1) := by
    induction n, an using Nat.le_induction with
    | base =>
      intro _
      simp
    | succ n an ih =>
      intro nb
      have prev := ih (by omega)
      have lo : (a : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast (show a ≤ n+1 by omega)
      have hi : (n : ℝ)+1 ≤ (b : ℝ) := by exact_mod_cast nb
      have pos : (0 : ℝ) < (n : ℝ)+1 := by exact_mod_cast (Nat.succ_pos n)
      have term := chord_step _ _ _ pos lo hi
      rw [partialH_step,Nat.cast_add,Nat.cast_one]
      calc
        _ = 2*(a : ℝ)*b*(partialH n-partialH a) +
              2*((a : ℝ)*b*(1/((n : ℝ)+1))) := by ring
        _ ≤ ((n : ℝ)-a)*((a : ℝ)+2*b-n-1) +
              2*((a : ℝ)+b-((n : ℝ)+1)) :=
          add_le_add prev (mul_le_mul_of_nonneg_left term (by norm_num))
        _ = _ := by ring
  have h := steps b ab le_rfl
  rw [show (a : ℝ)+2*b-b-1 = (a : ℝ)+b-1 by ring] at h
  exact h

private def corrected (n : ℕ) : ℝ := partialH n - 1 / (2*(n : ℝ))

private theorem trapezoid (a b : ℕ) (ha : 0 < a) (ab : a ≤ b) :
    corrected b - corrected a ≤
      ((b : ℝ)-a)*(1/(a : ℝ)+1/(b : ℝ))/2 := by
  have pa : (0 : ℝ) < a := by exact_mod_cast ha
  have pb : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le ha ab)
  have pos : (0 : ℝ) < 2*a*b := mul_pos (mul_pos (by norm_num) pa) pb
  have h : partialH b - partialH a ≤ ((b : ℝ)-a)*((a : ℝ)+b-1)/(2*a*b) := by
    rw [le_div_iff₀ pos,mul_comm]
    exact chord_sum a b ab
  unfold corrected
  calc
    _ = (partialH b-partialH a) + (1/(2*(a : ℝ))-1/(2*(b : ℝ))) := by ring
    _ ≤ ((b : ℝ)-a)*((a : ℝ)+b-1)/(2*a*b) + (1/(2*(a : ℝ))-1/(2*(b : ℝ))) :=
      add_le_add h le_rfl
    _ = _ := by
      field_simp
      ring

private theorem segment (j t : ℕ) (hj : 0 < j) (ht : 0 < t) :
    corrected ((j+1)*t) - corrected (j*t) ≤
      (1/(j : ℝ) + 1/((j : ℝ)+1))/2 := by
  have pj : (0 : ℝ) < j := by exact_mod_cast hj
  have pt : (0 : ℝ) < t := by exact_mod_cast ht
  have pj' : (0 : ℝ) < (j : ℝ)+1 := by exact_mod_cast (Nat.succ_pos j)
  apply (trapezoid (j*t) ((j+1)*t) (Nat.mul_pos hj ht)
    (Nat.mul_le_mul_right t (Nat.le_succ j))).trans_eq
  push_cast
  field_simp
  ring

-- Eight equal pieces on each doubling interval.
private theorem octave (t : ℕ) (ht : 0 < t) :
    corrected (16*t) - corrected (8*t) ≤ 200107 / 288288 := by
  have h0 := segment 8 t (by decide) ht
  have h1 := segment 9 t (by decide) ht
  have h2 := segment 10 t (by decide) ht
  have h3 := segment 11 t (by decide) ht
  have h4 := segment 12 t (by decide) ht
  have h5 := segment 13 t (by decide) ht
  have h6 := segment 14 t (by decide) ht
  have h7 := segment 15 t (by decide) ht
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem initial : corrected 8 = 1487 / 560 := by
  have start : partialH 0 = 0 := by simp [partialH]
  have h0 := partialH_step 0
  have h1 := partialH_step 1
  have h2 := partialH_step 2
  have h3 := partialH_step 3
  have h4 := partialH_step 4
  have h5 := partialH_step 5
  have h6 := partialH_step 6
  have h7 := partialH_step 7
  unfold corrected
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
  linarith only [start,h0,h1,h2,h3,h4,h5,h6,h7]

private theorem dyadic (k : ℕ) :
    corrected (8 * 2^k) ≤ 1487 / 560 + (k : ℝ) * (200107 / 288288) := by
  induction k with
  | zero => simp [initial]
  | succ k ih =>
    have step := octave (2^k) (Nat.two_pow_pos k)
    rw [pow_succ,show 8 * (2^k * 2) = 16 * 2^k by ring,Nat.cast_succ]
    linarith only [step,ih]

private theorem boundary : partialH 8192 ≤ 7082483701 / 738017280 := by
  have h := dyadic 10
  unfold corrected at h
  norm_num at h
  linarith only [h]

-- The successive increments of H are decreasing. Its line of slope
-- 1/8192 through the last endpoint therefore bounds it on both sides.
private theorem tangent (n : ℕ) :
    partialH n - (n : ℝ)/8192 ≤ partialH 8192 - 1 := by
  rcases le_total n 8192 with small | large
  · have climb (m : ℕ) (nm : n ≤ m) : m ≤ 8192 →
        partialH n - (n : ℝ)/8192 ≤ partialH m - (m : ℝ)/8192 := by
      induction m, nm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m nm ih =>
        intro top
        have prev := ih (by omega)
        have lo : (0 : ℝ) < (m : ℝ)+1 := by exact_mod_cast (Nat.succ_pos m)
        have hi : (m : ℝ)+1 ≤ (8192 : ℝ) := by exact_mod_cast top
        have step := one_div_le_one_div_of_le lo hi
        rw [partialH_step,Nat.cast_succ]
        linarith only [prev,step]
    have last := climb 8192 small le_rfl
    norm_num at last
    linarith only [last]
  · induction n, large using Nat.le_induction with
    | base => norm_num
    | succ n large ih =>
      have low : (8192 : ℝ) ≤ (n : ℝ)+1 := by
        exact_mod_cast (show 8192 ≤ n+1 by omega)
      have step := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8192) low
      rw [partialH_step,Nat.cast_succ]
      linarith only [ih,step]

theorem harmonic_cap_96 {N C : ℕ} (big : 63813 ≤ N) (clip : 8 * C < N) :
    (∑ h ∈ Icc 1 C, 1 / (h : ℝ)) ≤ (48/5 : ℝ) * (N : ℝ) / 63813 := by
  change partialH C ≤ _
  have large : (63813 : ℝ) ≤ N := by exact_mod_cast big
  have lt : 8 * (C : ℝ) < N := by exact_mod_cast clip
  linarith only [large,lt,tangent C,boundary]

theorem harmonic_cap {N C : ℕ} (big : 63813 ≤ N) (clip : 8 * C < N) :
    (∑ h ∈ Icc 1 C, 1 / (h : ℝ)) ≤ 10 * (N : ℝ) / 63813 := by
  have large : (63813 : ℝ) ≤ N := by exact_mod_cast big
  linarith only [large,harmonic_cap_96 big clip]

end
end NewCircle20

namespace NewCircle20
open Finset

/-- In a single fibre, the diagonal and coordinate exchange together
account for at most two ordered pairs per point. -/
private theorem one_fiber (N a b C : ℕ) (c : ℤ) :
    let F := (pts N a b C).filter (fun p => norm N a b p = c)
    F.card^2 ≤ 2*F.card + ((pairs N a b C).filter (fun z => norm N a b z.1 = c)).card := by
  let F := (pts N a b C).filter (fun p => norm N a b p = c)
  let D := F.image (fun p => (p,p))
  let S := (F ×ˢ F).filter (fun z =>
    (N : ℤ) - a - z.1.1 = (N : ℤ) - b - z.2.2 ∧
    (N : ℤ) - b - z.1.2 = (N : ℤ) - a - z.2.1)
  let T := (pairs N a b C).filter (fun z => norm N a b z.1 = c)
  have diag : D.card ≤ F.card := card_image_le
  have swap : S.card ≤ F.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · rintro ⟨p,q⟩ hp ⟨u,v⟩ hu eq
      change p = u at eq
      subst u
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hu).2
      simp only at h1 h2
      have : q = v := Prod.ext (by omega) (by omega)
      rw [this]
  have sub : F ×ˢ F ⊆ D ∪ S ∪ T := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp,hq⟩ := mem_product.mp h
    by_cases e : p = q
    · subst q
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hp))
    by_cases t : (N : ℤ)-a-p.1 = (N : ℤ)-b-q.2 ∧ (N : ℤ)-b-p.2 = (N : ℤ)-a-q.1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,t⟩))
    obtain ⟨ip,ep⟩ := mem_filter.mp hp
    obtain ⟨iq,eq⟩ := mem_filter.mp hq
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ip,iq⟩,e,ep.trans eq.symm,t⟩,ep⟩)
  have cards := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at cards
  change F.card^2 ≤ 2*F.card + T.card
  rw [pow_two]
  have ud := card_union_le D S
  omega

/-- Count hits to old colours. Completing the square bounds their number
by a weighted combination of the colour count and collisions. -/
theorem occurrences (N a b C : ℕ) (old : Finset ℤ) (L : ℝ) :
    2*L*(((pts N a b C).filter (fun p => norm N a b p ∈ old)).card : ℝ)
      ≤ (L+1)^2*(old.card:ℝ) + (J N a b C:ℝ) := by
  let m (c : ℤ) := ((pts N a b C).filter (fun p => norm N a b p = c)).card
  let j (c : ℤ) := ((pairs N a b C).filter (fun z => norm N a b z.1 = c)).card
  have each (c : ℤ) (_ : c ∈ old) :
      2*L*(m c:ℝ) ≤ (L+1)^2+(j c:ℝ) := by
    have e : m c ^ 2 ≤ 2*m c+j c := one_fiber N a b C c
    have z : (m c:ℝ)^2 ≤ 2*(m c:ℝ)+(j c:ℝ) := by exact_mod_cast e
    nlinarith only [z,sq_nonneg ((m c:ℝ)-L-1)]
  have one : ∑ c ∈ old, m c =
      ((pts N a b C).filter (fun p => norm N a b p ∈ old)).card :=
    sum_card_fiberwise_eq_card_filter _ _ (norm N a b)
  have two : ∑ c ∈ old, j c ≤ J N a b C := by
    dsimp only [j,J]
    rw [sum_card_fiberwise_eq_card_filter (pairs N a b C) old (fun z => norm N a b z.1)]
    exact card_filter_le _ _
  have msum : (∑ c ∈ old, (m c:ℝ)) =
      (((pts N a b C).filter (fun p => norm N a b p ∈ old)).card:ℝ) := by exact_mod_cast one
  have jsum : (∑ c ∈ old, (j c:ℝ)) ≤ (J N a b C : ℝ) := by exact_mod_cast two
  have out := sum_le_sum each
  rw [← mul_sum,msum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (old.card:ℝ)] at out
  exact out.trans (by linarith only [jsum])

end NewCircle20

namespace NewCircle20

-- Expand the gap in powers of the excess over the lower endpoint.
-- Every coefficient of the resulting quadratic or cubic is positive.
theorem near_num {u : ℝ} (hu : 196 ≤ u) :
    5 * (8 * (2 * u + 1) * 2) + 14 * (19 * u / 20 + 1) < (19 * u / 20)^2 := by
  nlinarith only [hu, sq_nonneg (u - 196)]

theorem mid_num {u : ℝ} (hu : 350 ≤ u) :
    5 * ((u / 180 + 1)^2 * (8 * (2 * u + 1)) + 30 * u * (37 * u / 40)^2 / 63813) +
      2 * (u / 180) * 14 * (37 * u / 40 + 1) < 2 * (u / 180) * (37 * u / 40)^2 := by
  nlinarith only [hu, sq_nonneg (u - 350),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u - 350))]

theorem far_num {u : ℝ} (hu : 3190 ≤ u) :
    5 * ((u / 180 + 1)^2 * (8 * (2 * u + 1)) + 30 * u * (3 * u / 4)^2 / 63813) +
      2 * (u / 180) * 14 * (3 * u / 4 + 1) < 2 * (u / 180) * (3 * u / 4)^2 := by
  nlinarith only [hu, sq_nonneg (u - 3190),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u - 3190))]

theorem top_num {N : ℝ} (hn : 63813 ≤ N) :
    5 * ((42 * N / 63813 + 1)^2 * (4 * N + 520) + 751 * N / 100 * (N / 8)^2 / 63813) +
      2 * (42 * N / 63813) * 14 * (N / 8 + 1) < 2 * (42 * N / 63813) * (N / 8)^2 := by
  nlinarith only [hn, sq_nonneg (N - 63813),
    mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg (N - 63813))]

end NewCircle20

noncomputable section
namespace NewCircle20
open Finset H2CornerCells H2CornerAnchors H2RankedCorners

variable {N : ℕ}

/-- Every allowed cell has its original triangular offset as a unique
preimage, independently of which symmetric side the anchors are on. -/
private theorem inject_cells (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (h : ℕ) (i : Fin (N+1)) (old : Finset ℤ) :
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ old)).card ≤
      ((pts N i.val (columnDepth left (σ i)) (h-1)).filter
        (fun p => norm N i.val (columnDepth left (σ i)) p ∈ old)).card := by
  let off : Fin (N+1) × Fin (N+1) → Point :=
    fun p => (p.1.rev.val, (H2CornerCells.flip left (σ p.2)).val)
  have inv (j : Fin (N+1)) : H2CornerCells.flip left (H2CornerCells.flip left j) = j := by
    cases left <;> simp [H2CornerCells.flip]
  apply card_le_card_of_injOn off
  · intro p hp
    obtain ⟨hc,mem⟩ := mem_filter.mp hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
    have dd : off (toRows σ left d) = (d.1.val,d.2.val) := by
      simp only [off,toRows,Fin.rev_rev,Equiv.apply_symm_apply,inv]
    rw [dd]
    apply mem_filter.mpr
    refine ⟨?_,?_⟩
    · have z : d.1.val + d.2.val < h := (mem_filter.mp hd).2
      simp only [pts,mem_filter,mem_product,mem_range]
      omega
    · rw [view_offsets] at mem
      exact mem
  · intro p _ q _ eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    have x : p.1.rev = q.1.rev := Fin.ext a
    have y : H2CornerCells.flip left (σ p.2) = H2CornerCells.flip left (σ q.2) := Fin.ext b
    have z := congrArg (H2CornerCells.flip left) y
    rw [inv,inv] at z
    exact Prod.ext (by simpa only [Fin.rev_rev] using congrArg Fin.rev x) (σ.injective z)

private theorem count_bound {a b C : ℕ} (big : 63813 ≤ N)
    (ha : a ≤ N/2) (hb : b ≤ N/2) (pos : 1 ≤ C) (clip : 8*C<N)
    {s K : ℝ} (sc : (C:ℝ) < s) (width : 10*((a:ℝ)+b+2*s) ≤ K) :
    (J N a b C:ℝ) ≤ K*s^2/63813 := by
  have np : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have cp := Nat.cast_nonneg (α := ℝ) C
  have ge : 0 ≤ K := by
    linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
  calc
    _ ≤ ((a:ℝ)+b+2*C)/N * (C:ℝ)^2 * (10*(N:ℝ)/63813) :=
      (circle_bound ha hb pos clip).trans
        (mul_le_mul_of_nonneg_left (harmonic_cap big clip) (by positivity))
    _ = (10*((a:ℝ)+b+2*C))*(C:ℝ)^2/63813 := by field_simp
    _ ≤ K*s^2/63813 := by
      have e : 10*((a:ℝ)+b+2*C) ≤ K := by linarith
      gcongr


private theorem five_from_hits (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (left : Bool)
    (A : Finset (Fin (N+1))) (five : A.card = 5)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) {h : ℕ} {s : ℝ} (fits : 2*h ≤ N+1)
    (pos : 0 ≤ s) (lo : s ≤ (h:ℝ)) (hi : (h:ℝ) ≤ s+1)
    (height : ∀ i ∈ A, cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (budget : ∀ i ∈ A,
      5*(((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card:ℝ)
        + 14*(s+1) < s^2) : H2Bridge.certificate σ := by
  let hits (i : Fin (N+1)) :=
    ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card
  obtain ⟨i,hiA,cap⟩ := exists_max_image A hits
    (card_pos.mp (show 0 < A.card by omega))
  apply high_certificate σ hs left h fits A anchors t (hits i) height cap (by omega)
  rw [five]
  change 5*hits i + 10*h + 2*(2*h) < 2*(h+1).choose 2
  rw [H2CornerCells.twice_triangle]
  have sale : 5*(hits i:ℝ) + 14*(s+1) < s^2 := budget i hiA
  have sq : s^2 ≤ (h:ℝ)^2 := by gcongr
  have r : 5*(hits i:ℝ) + 10*h + 2*(2*h) < (h:ℝ)*(h+1:ℝ) := by
    nlinarith only [sale,hi,sq,Nat.cast_nonneg (α := ℝ) h]
  exact_mod_cast r

private theorem mass_certificate (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 63813 ≤ N)
    (left : Bool) (A : Finset (Fin (N+1))) (five : A.card = 5)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i)) (t : ℤ)
    (s K M L : ℝ) (sp : 1 < s) (ss : 8*s ≤ N) (lp : 0 < L)
    (height : ∀ i ∈ A, ∀ h : ℕ, ((h-1:ℕ):ℝ) < s →
      cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t)
    (width : ∀ i ∈ A, 10*((i:ℝ)+columnDepth left (σ i)+2*s) ≤ K)
    (old : ((highColors σ t).card:ℝ) ≤ M)
    (budget : 5*((L+1)^2*M+K*s^2/63813)+2*L*14*(s+1)<2*L*s^2) :
    H2Bridge.certificate σ := by
  obtain ⟨h,lo,strict,hi⟩ := ceil_between (show 0<s by linarith) (K:=N) (by linarith)
  have clip : 8*(h-1) < N := by exact_mod_cast (show 8*((h-1:ℕ):ℝ)<N by linarith)
  have two : 1 < h := by exact_mod_cast (show 1 < (h:ℝ) by linarith)
  refine five_from_hits σ hs left A five anchors t (by omega) (by linarith) lo hi
    (fun i hi => height i hi h strict) ?_
  intro i hiA
  let b := (columnDepth left (σ i))
  let prev := highColors σ t
  obtain ⟨ai,bi⟩ := coordinate_bounds left i (σ i) (anchors i hiA).1 (anchors i hiA).2
  have ai' : 2*i.val ≤ N := by exact_mod_cast ai
  have bi' : 2*b ≤ N := by exact_mod_cast bi
  have cm := count_bound (a:=i.val) (b:=b) (C:=h-1) big (by omega) (by omega)
    (by omega) clip strict (width i hiA)
  have bill := occurrences N i.val b (h-1) prev L
  have inc : (((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ prev)).card:ℝ) ≤
      (((pts N i.val b (h-1)).filter (fun p => norm N i.val b p ∈ prev)).card:ℝ) :=
    Nat.cast_le.mpr (inject_cells σ left h i prev)
  have taxed := (mul_le_mul_of_nonneg_left inc (show 0 ≤ 2*L by linarith)).trans bill
  have adj : (L+1)^2*(prev.card:ℝ) ≤ (L+1)^2*M :=
    mul_le_mul_of_nonneg_left old (sq_nonneg _)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*L by linarith)
  nlinarith only [taxed,adj,cm,budget]


private theorem short_radius (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 63813 ≤ N)
    (left : Bool) (A : Finset (Fin (N+1))) (five : A.card = 5)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) {u : ℝ} (hu : 196 ≤ u) (uu : u ≤ 350)
    (eq : (t:ℝ) = u*(N-u)) (few : (below σ t).card ≤ 8)
    (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (depth : ∀ i ∈ A, (i:ℝ)+columnDepth left (σ i) ≤ u) :
    H2Bridge.certificate σ := by
  have bn : (63813:ℝ) ≤ N := by exact_mod_cast big
  let s := 19*u/20
  have sp : 0 < s := by dsimp [s]; linarith
  have sh : s ≤ 333 := by dsimp [s]; linarith
  obtain ⟨h,lo,strict,hi⟩ := ceil_between sp (K:=N) (by linarith)
  have fits : 2*h ≤ N+1 := by exact_mod_cast (show 2*(h:ℝ) ≤ (N:ℝ)+1 by linarith)
  have scale : (N:ℝ)*s ≤ N*u-3*u^2/2 := by
    dsimp only [s]
    nlinarith only [mul_nonneg (show 0≤u by linarith) (show 0≤(N:ℝ)-30*u by linarith)]
  apply five_from_hits σ hs left A five anchors t fits sp.le lo hi
    (fun i hi => height_of_rank σ left i (by linarith) (members i hi).2 eq (depth i hi) scale strict)
  intro i hiA
  have dl : i.val + columnDepth left (σ i)+(h-1) ≤ 710 := by
    exact_mod_cast (show (i:ℝ) + columnDepth left (σ i)+((h-1:ℕ):ℝ) ≤ 710
      by linarith [depth i hiA])
  have per := H2SparseCorners.circle_two790 σ left i h
  have cap :
      ((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card ≤
      (highColors σ t).card * 2 := by
    rw [← sum_card_fiberwise_eq_card_filter (cells σ left h) (highColors σ t)
      (fun p => H2Bridge.view σ p i)]
    exact (sum_le_sum (fun c _ => per c big dl)).trans (by simp)
  have cr : (((cells σ left h).filter (fun p => H2Bridge.view σ p i ∈ highColors σ t)).card:ℝ)
      ≤ ((highColors σ t).card:ℝ)*2 := by exact_mod_cast cap
  have old := local_colors σ hs (show 0≤u by linarith) (by linarith) eq few
  dsimp only [s]
  linarith only [cr,old,near_num hu]


private theorem high_depth (σ : Equiv.Perm (Fin (N+1))) (left : Bool)
    (i : Fin (N+1)) (up : i < i.rev) (side : anchorSide left (σ i)) :
    cornerCost σ left i ≤ 3*weight σ i := by
  obtain ⟨bx,by'⟩ := coordinate_bounds left i (σ i) up side
  have bx' : 2*(i:ℤ) ≤ N := by exact_mod_cast bx
  have by'' : 2*(columnDepth left (σ i):ℤ) ≤ N := by exact_mod_cast by'
  have nonx := mul_nonneg (Int.natCast_nonneg i.val) (sub_nonneg.mpr bx')
  have nony := mul_nonneg (Int.natCast_nonneg (columnDepth left (σ i))) (sub_nonneg.mpr by'')
  have eq := cornerCost_weight σ left i
  have height := eq
  unfold cornerCost at eq
  nlinarith only [eq,height,nonx,nony]

private theorem top (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 63813 ≤ N)
    (left : Bool) (A : Finset (Fin (N+1))) (five : A.card = 5)
    (anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i))
    (t : ℤ) (members : ∀ i ∈ A, i < i.rev ∧ weight σ i ≤ t)
    (rare : (highColors σ t).card ≤ 4*N+520) (cap : 4*t ≤ (N:ℤ)^2+32*N)
    (height : ∀ i ∈ A, ∀ h : ℕ, ((h-1:ℕ):ℝ) < (N:ℝ)/8 →
      cornerCost σ left i + 2*(N:ℤ)*(h-1:ℕ) < 4*t) :
    H2Bridge.certificate σ := by
  have bn : (63813:ℝ) ≤ N := by exact_mod_cast big
  refine mass_certificate σ hs big left A five anchors t
    ((N:ℝ)/8) (751*N/100) (4*N+520) (42*N/63813)
    (by linarith) (by linarith) (by linarith) height ?_ (by exact_mod_cast rare) (top_num bn)
  intro i hi
  have e := high_depth σ left i (anchors i hi).1 (anchors i hi).2
  rw [cornerCost_weight] at e
  have bound : 2*(N:ℤ)*(i+columnDepth left (σ i)) ≤ (N:ℤ)^2+32*N := by
    nlinarith only [e,cap,(members i hi).2]
  have r : 2*(N:ℝ)*(i+columnDepth left (σ i)) ≤ (N:ℝ)^2+32*N := by exact_mod_cast bound
  have bound' : (i:ℝ)+columnDepth left (σ i) ≤ (N:ℝ)/2+16 := by
    apply le_of_mul_le_mul_left _ (show 0<(N:ℝ) by linarith)
    nlinarith only [r]
  linarith


private theorem radius {N t : ℝ} (np : 0 ≤ N) (tn : 0 ≤ t) (low : 4*t ≤ N^2) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ N/2 ∧ t=u*(N-u) := by
  let r := Real.sqrt (N^2-4*t)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have eq : r^2=N^2-4*t := Real.sq_sqrt (by linarith)
  have upper : r≤ N := by
    by_contra! bad
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad.le) (show 0 ≤ r+N by linarith),
       mul_pos (sub_pos.mpr bad) (show 0 < r+N by linarith),eq,tn]
  exact ⟨(N-r)/2,by linarith,by linarith,by nlinarith only [eq]⟩

/-- Start at the ninth rank. At least five of these anchors point to the
same corner. Select the scale before counting old hits from each anchor. -/
theorem all_boards (σ : Equiv.Perm (Fin (N+1)))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) (big : 63813 ≤ N) :
    H2Bridge.certificate σ := by
  have bn : (63813:ℝ) ≤ N := by exact_mod_cast big
  have np : 0 < (N:ℝ) := by linarith
  obtain ⟨t,R,A,_,_,_,_,five,few,cap,members,side,rare⟩ := five_anchors σ hs
  obtain ⟨left,sides⟩ := common_side σ A side
  have anchors : ∀ i ∈ A, i < i.rev ∧ anchorSide left (σ i) :=
    fun i hi => ⟨(members i hi).1,sides i hi⟩
  by_cases high : (N:ℤ)^2 ≤ 4*t
  · apply top σ hs big left A five anchors t members rare cap
    intro i hi h strict
    have d := high_depth σ left i (anchors i hi).1 (sides i hi)
    have less : 8*((h-1:ℕ):ℤ) < N := by exact_mod_cast (show 8*((h-1:ℕ):ℝ) < N by linarith)
    have prod := mul_lt_mul_of_pos_left less (show 0<(N:ℤ) by omega)
    nlinarith only [d,(members i hi).2,high,prod]
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have w0 : 0 ≤ weight σ i := by
    unfold weight
    have x := i.isLt
    have y := (σ i).isLt
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (by omega))
      (mul_nonneg (Int.natCast_nonneg _) (by omega))
  have tr : 0 ≤ (t:ℝ) := by exact_mod_cast w0.trans (members i hi).2
  have low : 4*(t:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast (le_of_not_ge high)
  obtain ⟨u,u0,umax,eq⟩ := radius (Nat.cast_nonneg N) tr low
  have depth (j) (hj : j ∈ A) : (j:ℝ)+columnDepth left (σ j) ≤ u := by
    apply depth_of_rank σ left j (members j hj).1 (sides j hj) np
    rw [← eq]
    exact_mod_cast (members j hj).2
  by_cases tiny : u < 196
  · apply H2SparseCorners.short_line σ hs big left A five anchors
    intro j hj
    have p : j.val+columnDepth left (σ j) < 196 := by
      exact_mod_cast ((depth j hj).trans_lt tiny)
    omega
  by_cases near : u ≤ 350
  · exact short_radius σ hs big left A five anchors t (by linarith) near eq few members depth
  by_cases wide : (N:ℝ)/6 ≤ u
  · apply top σ hs big left A five anchors t members rare cap
    intro j hj h strict
    apply height_of_rank σ left j np (members j hj).2 eq (depth j hj) _ strict
    nlinarith only [mul_nonneg (sub_nonneg.mpr wide) (sub_nonneg.mpr umax)]

  have localCap := local_colors σ hs u0 (by linarith) eq few
  by_cases middle : u ≤ (N:ℝ)/20
  · refine mass_certificate σ hs big left A five anchors t
      (37*u/40) (30*u) (8*(2*u+1)) (u/180) (by linarith) (by linarith)
      (by linarith) ?_ ?_ localCap (mid_num (by linarith))
    · intro j hj h strict
      refine height_of_rank σ left j np (members j hj).2 eq (depth j hj) ?_ strict
      nlinarith only [mul_nonneg u0 (show 0≤(N:ℝ)-20*u by linarith)]
    · intro j hj
      linarith only [depth j hj,u0]
  · refine mass_certificate σ hs big left A five anchors t
      (3*u/4) (30*u) (8*(2*u+1)) (u/180) (by linarith) (by linarith)
      (by linarith) ?_ ?_ localCap (far_num (by linarith))
    · intro j hj h strict
      refine height_of_rank σ left j np (members j hj).2 eq (depth j hj) ?_ strict
      nlinarith only [mul_nonneg u0 (show 0≤(N:ℝ)-6*u by linarith)]
    · intro j hj
      linarith only [depth j hj,u0]

end NewCircle20
end

theorem four_gain {n : ℕ} (hn : 63814 ≤ n) (σ : Equiv.Perm (Fin n))
    (hs : Fin.revPerm * σ * Fin.revPerm = σ) :
    ∃ x y : Fin n, x ≠ y ∧ (∀ i : Fin n, (i=x ∨ i=y) → ¬(i.rev=x ∨ i.rev=y)) ∧
      4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
  cases n with
  | zero => omega
  | succ N => exact H2Bridge.certified_swap σ (NewCircle20.all_boards σ hs (by omega))

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro n _ hn _ σ hs
  exact four_gain hn σ hs
