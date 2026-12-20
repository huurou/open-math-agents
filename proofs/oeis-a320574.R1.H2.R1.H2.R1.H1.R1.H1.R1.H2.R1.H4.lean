import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @mathceo (reused proof and certificate framework from H3)
-- Credit: @huurou (new certificates for H4)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/176c358308c499ab731059240ada2cea82520e0d/proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.lean
noncomputable section
namespace OMAHalfTurnPrice

open Finset OMA.S_oeis_a320574

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

def gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

def label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

/-- The extra copy of an antipodal edge pays for its singleton half-turn orbit. -/
def rowFee {n : ℕ} (w : ℕ → ℕ) (e : Edge n) : ℕ :=
  if e.1.val + e.2.val + 1 = n then 2 * w (gap e.1 e.2) else w (gap e.1 e.2)

private def cost {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) (e : Edge n) :=
  rowFee w e + rowFee w (p e.1, p e.2)

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have a := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at a
  simpa only [Fin.rev_rev] using a.symm

theorem label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
      rw [e]
  simp only [label, Nat.cast_add, Nat.cast_pow, sq]

end OMAHalfTurnPrice
end

noncomputable section
namespace H1Exceptional

def gap {n : Nat} (u v : Fin n) : Nat :=
  (u.val - v.val) + (v.val - u.val)

end H1Exceptional
end

noncomputable section
namespace H1LongRows
open H1Exceptional Finset

def colLeg {n : ℕ} (p : Fin n → Fin n) (g : ℕ) (i : Fin (n-g)) : ℕ :=
  gap (p ⟨i.val, by have := i.isLt; omega⟩)
      (p ⟨i.val+g, by have := i.isLt; omega⟩)

theorem in_row_image {n g : ℕ} (p : Fin n → Fin n) (r s : Fin n)
    (hg : gap r s = g) :
    gap (p r) (p s) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
  have sorted (u v : Fin n) (hu : u.val ≤ v.val) (h : gap u v = g) :
      gap (p u) (p v) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    have eq : u.val + g = v.val := by unfold gap at h; omega
    let i : Fin (n-g) := ⟨u.val, by have := v.isLt; omega⟩
    refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
    unfold colLeg
    congr 2
    exact Fin.ext eq
  by_cases order : r.val ≤ s.val
  · exact sorted r s order hg
  · simpa only [gap, Nat.add_comm] using
      sorted s r (by omega) (by simpa only [gap, Nat.add_comm] using hg)

/-- A half-turn identifies the row pair starting at i with the one
starting at n-g-1-i. This also applies to columns of the inverse board. -/
theorem halfturn_row_capacity {n g : ℕ} (p : Fin n → Fin n)
    (turn : ∀ u v : Fin n, u.val + v.val + 1 = n →
      (p u).val + (p v).val + 1 = n) :
    ((univ : Finset (Fin (n-g))).image (colLeg p g)).card ≤ (n-g+1)/2 := by
  classical
  let m := (n-g+1)/2
  let first (i : Fin m) : Fin (n-g) := ⟨i.val, by have := i.isLt; dsimp [m] at *; omega⟩
  have sub : (univ : Finset (Fin (n-g))).image (colLeg p g) ⊆
      (univ : Finset (Fin m)).image (fun i => colLeg p g (first i)) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    by_cases h : i.val < m
    · exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
    · have hi := i.isLt
      let j : Fin m := ⟨n-g-1-i.val, by dsimp [m] at *; omega⟩
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      have hj : (first j).val + i.val + g + 1 = n := by dsimp [first,j]; omega
      let u : Fin n := ⟨i.val, by omega⟩
      let v : Fin n := ⟨i.val+g, by omega⟩
      let x : Fin n := ⟨(first j).val, by omega⟩
      let y : Fin n := ⟨(first j).val+g, by omega⟩
      have ux := turn u y (by dsimp [u,y]; omega)
      have vx := turn v x (by dsimp [v,x]; omega)
      change gap (p x) (p y) = gap (p u) (p v)
      unfold gap
      omega
  simpa [m] using (card_le_card sub).trans card_image_le

end H1LongRows
end

noncomputable section
namespace H2LongRows

open Finset OMAHalfTurnPrice

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have eq := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at eq
  simpa only [Fin.rev_rev] using eq.symm

private theorem turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
    (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
  have hi := i.isLt
  have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [same,h,Fin.val_rev]
  have := (p i).isLt
  omega

/-- Each orientation uses at most ceil((n-g)/2) old protected lengths. -/
theorem old_lengths {n g : ℕ} (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm * p * Fin.revPerm = p) (B : Finset ℕ)
    (unique : ∀ b ∈ B, ∀ i j : Fin n, i < j →
      gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 →
      (gap i j = g ∧ gap (p i) (p j) = b) ∨
      (gap i j = b ∧ gap (p i) (p j) = g)) :
    (B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p)).card ≤ 2*((n-g+1)/2) := by
  let rows (f : Fin n → Fin n) := (univ : Finset (Fin (n-g))).image (H1LongRows.colLeg f g)
  have reverse (i : Fin n) : p.symm i.rev = (p.symm i).rev := by
    apply p.injective
    rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]
  have rowbound := H1LongRows.halfturn_row_capacity (g := g) p (turns p (commutes turn))
  have colbound := H1LongRows.halfturn_row_capacity (g := g) p.symm (turns p.symm reverse)
  have sub : B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p) ⊆ rows p ∪ rows p.symm := by
    intro b hb
    obtain ⟨inB,old⟩ := mem_filter.mp hb
    obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp old
    rw [label_eq] at eq
    have e : gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 := by exact_mod_cast eq
    rcases unique b inB i j (mem_filter.mp he).2 e with ⟨x,y⟩ | ⟨x,y⟩
    · apply mem_union_left
      rw [← y]
      exact H1LongRows.in_row_image p i j x
    · apply mem_union_right
      rw [← x]
      have found := H1LongRows.in_row_image p.symm (p i) (p j) y
      change H1Exceptional.gap i j ∈ (univ : Finset (Fin (n-g))).image
        (H1LongRows.colLeg p.symm g)
      simpa only [Equiv.symm_apply_apply] using found
  have le := (card_le_card sub).trans (card_union_le _ _)
  change (rows p).card ≤ _ at rowbound
  change (rows p.symm).card ≤ _ at colbound
  omega

/-- Distinct large legs in one trial give distinct certified fresh colors.
The bound across anchors therefore sums into the exact OMA sum over swaps. -/
theorem sum_gains {G J C : Type*} [DecidableEq G] [DecidableEq J] [DecidableEq C]
    (gaps : Finset G) (trials : Finset J) (good : G → Finset J)
    (fresh : J → Finset C) (color : J → G → C)
    (allowed : ∀ g ∈ gaps, good g ⊆ trials)
    (seen : ∀ g ∈ gaps, ∀ j ∈ good g, color j g ∈ fresh j)
    (distinct : ∀ j ∈ trials, ∀ g ∈ gaps, ∀ k ∈ gaps,
      j ∈ good g → j ∈ good k → color j g = color j k → g = k) :
    (∑ g ∈ gaps, (good g).card) ≤ ∑ j ∈ trials, (fresh j).card := by
  classical
  have each (g : G) (hg : g ∈ gaps) :
      (good g).card = ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    have eq : trials.filter (fun j => j ∈ good g) = good g := by
      ext j
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hj => allowed g hg hj
    simp [eq]
  calc
    _ = ∑ g ∈ gaps, ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := sum_congr rfl each
    _ = ∑ j ∈ trials, ∑ g ∈ gaps, (if j ∈ good g then 1 else 0 : ℕ) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      apply card_le_card_of_injOn (color j)
      · intro g hg
        exact seen g (mem_filter.mp hg).1 j (mem_filter.mp hg).2
      · intro g hg k hk eq
        exact distinct j hj g (mem_filter.mp hg).1 k (mem_filter.mp hk).1
          (mem_filter.mp hg).2 (mem_filter.mp hk).2 eq


def legal {n : ℕ} (x y : Fin n) : Prop :=
  x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)

theorem legal_of_exclusions {n : ℕ} {x y : Fin n}
    (hx : x.rev ≠ x) (hy : y.rev ≠ y) (xy : x ≠ y) (apart : y ≠ x.rev) :
    legal x y := by
  refine ⟨xy,?_⟩
  rintro i (rfl | rfl)
  · exact fun h => h.elim hx (Ne.symm apart)
  · rintro (eq | eq)
    · apply apart
      simpa only [Fin.rev_rev] using congrArg Fin.rev eq
    · exact hy eq

def view {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n) : ℤ :=
  ((x : ℤ)-i)^2 + ((p y : ℤ)-p i)^2

/-- The visible value from the rook moved into row x to an unchanged anchor i
really belongs to the OMA color set of the exchanged board. -/
theorem visible {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n)
    (ix : i ≠ x) (iy : i ≠ y) : view p x y i ∈ colors (p * Equiv.swap x y) := by
  let q := p * Equiv.swap x y
  have hit : label q (x,i) = view p x y i := by
    simp [label,view,q,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ix iy]
  rcases lt_or_gt_of_ne ix with lt | gt
  · refine mem_image.mpr ⟨(i,x), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
    have swap : label q (i,x) = label q (x,i) := by simp only [label]; ring
    exact swap.trans hit
  · exact mem_image.mpr ⟨(x,i), mem_filter.mpr ⟨mem_univ _,gt⟩, hit⟩

/-- Interface for long-row interval certificates. Each incidence consists of
one surviving anchor and an absent squared length. Distinctness is needed
only among the anchors counted for the same trial. The conclusion is the
average-gain hypothesis in the submitted second half-turn reduction. -/
theorem interval_trials {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    (anchors trials : Finset (Fin n)) (good : Fin n → Finset (Fin n))
    (allowed : ∀ i ∈ anchors, good i ⊆ trials)
    (ok : ∀ y ∈ trials, legal x y)
    (survive : ∀ i ∈ anchors, ∀ y ∈ good i, i ≠ x ∧ i ≠ y ∧ view p x y i ∉ colors p)
    (separate : ∀ y ∈ trials, ∀ i ∈ anchors, ∀ j ∈ anchors,
      y ∈ good i → y ∈ good j → view p x y i = view p x y j → i = j)
    (surplus : 3*trials.card < ∑ i ∈ anchors, (good i).card) :
    ∃ z : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal z y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap z y) \ colors p).card := by
  refine ⟨x,trials,ok,surplus.trans_le ?_⟩
  apply sum_gains anchors trials good _ (fun y i => view p x y i) allowed _ separate
  intro i hi y hy
  obtain ⟨ix,iy,absent⟩ := survive i hi y hy
  exact mem_sdiff.mpr ⟨visible p x y i ix iy, absent⟩

end H2LongRows
end

noncomputable section
namespace H2IntervalCertificate

open Finset OMAHalfTurnPrice H2LongRows

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

abbrev Protected {n : ℕ} (g : Fin n) (B : Finset ℕ) :=
  ∀ b ∈ B, ∀ a c : ℕ, 0 < a → a < n → 0 < c → c < n →
    a^2+c^2 = g.val^2+b^2 → (a=g.val ∧ c=b) ∨ (a=b ∧ c=g.val)

end H2IntervalCertificate
end

noncomputable section
namespace H2MidRow
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate

def allowed {n : ℕ} (a : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => j ≠ a ∧ j ≠ a.rev ∧ j ≠ j.rev)

def side {n : ℕ} (left : Bool) (a c : Fin n) (B : Finset ℕ) :=
  (allowed a).filter (fun j => (if left then j< c else c< j) ∧ gap j c∈B)

def floor {n : ℕ} (a c : Fin n) (g : ℕ) (B : Finset ℕ) : ℕ :=
  let C:=2*((n-g+1)/2)
  ((side true a c B).card-C)+((side false a c B).card-C)

private theorem side_old {n : ℕ} (l : Bool) (a c : Fin n) (O : Finset ℕ) :
    (side l a c O).card ≤ O.card := by
  apply card_le_card_of_injOn (fun j => gap j c)
  · exact fun j hj => (mem_filter.mp hj).2.2
  · intro i hi j hj eq
    have h := (mem_filter.mp hi).2.1
    have h' := (mem_filter.mp hj).2.1
    apply Fin.ext
    change gap i c=gap j c at eq
    unfold gap at eq
    cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h h' <;>
      change _ < _ at h h' <;> omega

private theorem subtract_old {n : ℕ} (l : Bool) (a c : Fin n) (B O : Finset ℕ) :
    (side l a c B).card-O.card ≤ (side l a c (B\O)).card := by
  have sub : side l a c B ⊆ side l a c (B\O) ∪ side l a c O := by
    intro j hj
    obtain ⟨ok,dir,b⟩ := mem_filter.mp hj
    by_cases old : gap j c∈O
    · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,old⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_sdiff.mpr ⟨b,old⟩⟩)
  have h:=(card_le_card sub).trans (card_union_le _ _)
  have k:=side_old l a c O
  omega

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

theorem trials {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (uniq : ∀ g, Protected g (B g))
    (enough : 3*(allowed (p 0)).card < ∑ g, floor (p 0) (p g) g.val (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let a:=p 0
  let O (g : Fin n):=(B g).filter (fun b => ((g.val^2+b^2:ℕ):ℤ)∈colors p)
  let F (g : Fin n):=B g \ O g
  let J (g : Fin n):=side true a (p g) (F g) ∪ side false a (p g) (F g)
  let G (g : Fin n):=(J g).image p.symm
  let T:=(allowed a).image p.symm
  have gap_bounds (u v : Fin n) (ne : u≠v) : 0< gap u v ∧ gap u v< n := by
    have hv:=v.isLt
    have hu:=u.isLt
    have neq : u.val≠v.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have cap (g : Fin n) : (O g).card ≤ 2*((n-g.val+1)/2) := by
    apply old_lengths p turn
    intro b hb i j ij e
    have u := gap_bounds i j ij.ne
    have v := gap_bounds (p i) (p j) (p.injective.ne ij.ne)
    exact uniq g b hb _ _ u.1 u.2 v.1 v.2 e
  have reverse (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have member (g : Fin n) {j : Fin n} (hj : j∈J g) :
      j∈allowed a ∧ gap j (p g)∈F g := by
    rcases mem_union.mp hj with h|h <;>
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have facts (g y : Fin n) (hy : y∈G g) : gap (p y) (p g)∈F g := by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
    simpa only [Equiv.apply_symm_apply] using (member g hj).2
  have count (g : Fin n) : floor a (p g) g.val (B g) ≤ (G g).card := by
    have l:=subtract_old true a (p g) (B g) (O g)
    have r:=subtract_old false a (p g) (B g) (O g)
    have dis : Disjoint (side true a (p g) (F g)) (side false a (p g) (F g)) := by
      apply disjoint_left.mpr
      intro j x y
      exact (show j< p g from (mem_filter.mp x).2.1).not_gt
        (show p g< j from (mem_filter.mp y).2.1)
    have eq : (G g).card=(side true a (p g) (F g)).card+(side false a (p g) (F g)).card := by
      unfold G J
      rw [card_image_of_injective _ p.symm.injective,card_union_of_disjoint dis]
    rw [eq]; dsimp [F,floor]
    have h:=cap g
    omega
  apply interval_trials p 0 univ T G
  · intro g _ y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨j,(member g hj).1,rfl⟩
  · intro y hy
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    have py : p y=j := by rw [←eq,Equiv.apply_symm_apply]
    obtain ⟨diff,opp,mid⟩ := (mem_filter.mp hj).2
    apply legal_of_exclusions
    · intro z
      have v:=congrArg Fin.val z
      simp only [Fin.val_rev,Fin.val_zero] at v; omega
    · intro z
      apply mid
      rw [←py,←reverse,z]
    · intro z
      exact diff (by rw [←py,←z])
    · intro z
      apply opp
      rw [←py,z,reverse]
  · intro g _ y hy
    obtain ⟨inB,absent⟩:=mem_sdiff.mp (facts g y hy)
    have b:=legs g _ inB
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at b; omega
    · intro eq; subst y; simp [gap] at b
    · rw [view_zero]
      exact fun old => absent (mem_filter.mpr ⟨inB,old⟩)
  · intro y _ g _ k _ gy ky eq
    have bg:=(mem_sdiff.mp (facts g y gy)).1
    have bk:=(mem_sdiff.mp (facts k y ky)).1
    have gs:=legs g _ bg
    have ks:=legs k _ bk
    rw [view_zero,view_zero] at eq
    have e : k.val^2+gap (p y) (p k)^2=g.val^2+gap (p y) (p g)^2 := by exact_mod_cast eq.symm
    rcases uniq g _ bg k.val _ (by omega) k.isLt ks.1 (by have := k.isLt; omega) e with h|h
    · exact Fin.ext h.1.symm
    · apply Fin.ext; omega
  · have sz : T.card=(allowed a).card := card_image_of_injective _ p.symm.injective
    rw [sz]
    exact enough.trans_le (sum_le_sum (fun g _ => count g))

theorem dual {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (F : Fin n → Fin n → ℕ)
    (U V : Fin n → ℤ) (budget : ℕ)
    (bound : ∀ g, U g+V (p g) ≤ (F g (p g):ℤ)+F g.rev (p g).rev)
    (reserve : 2*(budget:ℤ) < (∑ g,U g)+(∑ c,V c)) :
    budget < ∑ g,F g (p g) := by
  have rev (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have perm : (∑ g,V (p g))=∑ c,V c := Equiv.sum_comp p V
  have reverse : (∑ g,(F g.rev (p g).rev:ℤ))=∑ g,(F g (p g):ℤ) := by
    simp_rw [←rev]
    exact Equiv.sum_comp Fin.revPerm (fun g => (F g (p g):ℤ))
  have h:=sum_le_sum (s:=univ) (fun g _ => bound g)
  rw [sum_add_distrib,sum_add_distrib,perm,reverse] at h
  have result : (budget:ℤ)<∑ g,(F g (p g):ℤ) := by omega
  have cast (s : Finset (Fin n)) : ((∑ g∈s,F g (p g):ℕ):ℤ)=∑ g∈s,(F g (p g):ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [sum_insert,hi,ih]
  exact Int.ofNat_lt.mp (by rw [cast univ]; exact result)

end H2MidRow
end

noncomputable section
namespace H2IntervalReplay
open Finset OMAHalfTurnPrice H2LongRows

def bit (m k : ℕ) : Bool := decide ((m >>> k)%2=1)

def prefixCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => prefixCount m k + (bit m k).toNat

def lengths (X m : ℕ) := (range X).filter (fun b => bit m b)

private theorem prefix_card (m k : ℕ) : (lengths k m).card = prefixCount m k := by
  induction k with
  | zero => simp [lengths,prefixCount]
  | succ k ih =>
    rw [lengths,range_add_one,filter_insert]
    by_cases h : bit m k = true
    · rw [if_pos h,card_insert_of_notMem (fun e => Nat.lt_irrefl k
        (mem_range.mp (mem_filter.mp e).1))]
      simp [prefixCount,h,← ih,lengths]
    · simp [h,prefixCount,← ih,lengths]

private theorem cut_prefix {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := by
  rw [← prefix_card]
  congr 1
  ext b
  simp only [lengths,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨_,bit⟩,le⟩; exact ⟨by omega,bit⟩
  · rintro ⟨lt,bit⟩; exact ⟨⟨by omega,bit⟩,by omega⟩

theorem lengths_le_card {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := cut_prefix m hk

end H2IntervalReplay
end

noncomputable section
namespace H2MidPinned
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate

theorem comm {n : ℕ} {p : Equiv.Perm (Fin n)} (turn : Fin.revPerm*p*Fin.revPerm=p) (i : Fin n) :
    p i.rev=(p i).rev := by
  have h:=DFunLike.congr_fun turn i.rev
  change (p i.rev.rev).rev=p i.rev at h
  simpa only [Fin.rev_rev] using h.symm

end H2MidPinned
end

noncomputable section
namespace H2MidUnion
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2MidRow

def entries {n : ℕ} (l : Bool) (a c : Fin n) (B : Finset ℕ) :=
  (side l a c B).image (fun j => gap j c)

end H2MidUnion
end

noncomputable section
namespace H2MidPackReplay
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2IntervalReplay

def bits (a : Array Nat) (g : ℕ) := a.getD g 0
def pref (n : ℕ) (a : Array Nat) (g k : ℕ) := ((a.getD 0 0) >>> (7*(g*n+k))) % 128
def val (a : Array Int) (k : ℕ) := a.getD k 0
end H2MidPackReplay
end

noncomputable section
namespace H2MidPackFast
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2MidPackReplay

def every (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f
private theorem at_index {n : ℕ} {f : ℕ → Bool} (h : every n f=true) (i : Fin n) :
    f i.val=true := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

end H2MidPackFast
end

noncomputable section
namespace H2MidPop
open Finset H2IntervalReplay

theorem bit_compat (m k : ℕ) : bit m k=m.testBit k := by
  rw [bit,←Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]

def coef (m k : ℕ) := ((m >>> (4*k)) %16)
def pop (table : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,m => coef table (m%256)+pop table k (m>>>8)

private theorem add_prefix (m a k : ℕ) : prefixCount m (a+k)=prefixCount m a+prefixCount (m>>> a) k := by
  induction k with
  | zero=> simp [prefixCount]
  | succ k h=>
    change prefixCount m (a+k)+(bit m (a+k)).toNat=prefixCount m a+(prefixCount (m>>> a) k+(bit (m>>> a) k).toNat)
    rw [h,bit_compat,bit_compat,Nat.testBit_shiftRight,Nat.add_assoc]

private theorem mod_prefix (m : ℕ) (k : ℕ) (h : k≤8) : prefixCount (m%256) k=prefixCount m k := by
  induction k with
  | zero=> rfl
  | succ k ih=>
    have e : (m%256).testBit k=m.testBit k := by
      change (m%2^8).testBit k=_; rw [Nat.testBit_mod_two_pow]; simp [show k<8 by omega]
    simp only [prefixCount,bit_compat,ih (by omega),e]

theorem prefix_pop (table : ℕ) (look : ∀ i : Fin 256,coef table i.val=prefixCount i.val 8)
    (m k : ℕ) : prefixCount m (8*k)=pop table k m := by
  induction k generalizing m with
  | zero=> rfl
  | succ k ih=>
    rw [show 8*(k+1)=8+8*k by omega,add_prefix,ih,pop,look ⟨m%256,Nat.mod_lt _ (by decide)⟩,mod_prefix _ _ (by decide)]

theorem card_pop (table m : ℕ) (look : ∀ i : Fin 256,coef table i.val=prefixCount i.val 8) :
    (lengths 64 m).card=pop table 8 m := by
  have h:=lengths_le_card m (show 63<64 by decide)
  have eq : (lengths 64 m).filter (fun z=> z≤63)=lengths 64 m := by
    ext z; simp only [mem_filter,and_iff_left_iff_imp]
    exact fun hz=> by have := mem_range.mp (mem_filter.mp hz).1; omega
  rw [eq] at h; exact h.trans (prefix_pop table look m 8)

def masked (m k : ℕ) := m ^^^ (m &&& (1 <<< k))
theorem bit_masked (m b k : ℕ) : (masked m k).testBit b=true ↔ m.testBit b=true ∧ b≠k := by
  simp only [masked,Nat.testBit_xor,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases e : b=k
  · subst b; cases H : m.testBit k <;> simp [H]
  · have d : k≠b := Ne.symm e
    cases H : m.testBit b <;> simp [H,d,e]

def columns (n a : ℕ) :=
  let base:=masked (masked ((1<<<n)-1) a) (n-1-a)
  if n%2=0 then base else masked base ((n-1)/2)

theorem bit_columns {n : ℕ} (hn : 0< n) (a j : ℕ) : (columns n a).testBit j=true ↔
    j< n ∧ j≠a ∧ j≠n-1-a ∧ 2*j≠n-1 := by
  unfold columns
  by_cases e : n%2=0
  · rw [if_pos e,bit_masked,bit_masked,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; omega
  · rw [if_neg e,bit_masked,bit_masked,bit_masked,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; omega

end H2MidPop
end

noncomputable section
namespace H2MidCond
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate
def raw (n g l r z m : ℕ) : ℕ := ((l-(2*((n-g+1)/2)-1))+(r-(2*((n-g+1)/2)-1)))-(z+m)

end H2MidCond
end

noncomputable section
namespace H2MidCondReplay
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2IntervalReplay
open H2MidPackReplay H2MidPackFast

def diff (x y : ℕ) := x-y+(y-x)

def bHit (m : Array ℕ) (g k : ℕ) := (bit (bits m g) k).toNat

def eHit (m : Array ℕ) (g k pin : ℕ) := if k=pin then 0 else bHit m g k

def count (n : ℕ) (m pre : Array ℕ) (g k pin : ℕ) :=
  pref n pre g k - (if pin≤ k then bHit m g pin else 0)

def cost (n a : ℕ) (m pre : Array ℕ) (g c : ℕ) :=
  let pin:=diff a c
  H2MidCond.raw n g (count n m pre g c pin) (count n m pre g (n-1-c) pin)
    (eHit m g (diff (n-1-a) c) pin) ((n%2)*eHit m g (diff ((n-1)/2) c) pin)

def compat (n a g c : ℕ) := ((g==0)==(c==a)) &&
  ((g==n-1)==(c==n-1-a)) && ((2*g==n-1)==(2*c==n-1))

end H2MidCondReplay
end

noncomputable section
namespace H2MidUnionMasks
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidUnion H2MidPop H2MidPackReplay H2MidCondReplay H2IntervalReplay

private theorem allowed_nat {n : ℕ} (a j : Fin n) : j∈allowed a ↔
    j.val≠a.val ∧ j.val≠n-1-a.val ∧ 2*j.val≠n-1 := by
  simp only [allowed,mem_filter,mem_univ,true_and,ne_eq,Fin.ext_iff,Fin.val_rev]
  have :=a.isLt;have :=j.isLt;omega

private theorem allowed_rev {n : ℕ} (a j : Fin n) : j.rev∈allowed a ↔j∈allowed a := by
  rw [allowed_nat,allowed_nat,Fin.val_rev]; have :=j.isLt;have :=a.isLt;omega

private theorem natural_entry {n : ℕ} (a j : Fin n) : (columns n a.val).testBit j.val=true ↔ j∈allowed a := by
  rw [bit_columns (by have :=a.isLt;omega),allowed_nat]; simp [j.isLt]

theorem left {n : ℕ} (a c : Fin n) (A : Finset ℕ) (pos : ∀ b∈A,0< b) (b : ℕ) :
    b∈entries true a c A ↔ b∈A ∧ (columns n a.val).testBit (n-1-c.val+b)=true := by
  constructor
  · intro h; obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    obtain ⟨ok,less,leg⟩:=mem_filter.mp hj;change j< c at less
    have ar : j.rev.val=n-1-c.val+gap j c := by rw [Fin.val_rev];unfold gap; have :=j.isLt;have :=c.isLt;change _< _ at less;omega
    exact ⟨leg,ar ▸ (natural_entry a j.rev).mpr ((allowed_rev a j).mpr ok)⟩
  · rintro ⟨hb,on⟩;have bp:=pos b hb
    have f:=c.isLt
    have lim:=(bit_columns (by omega) a.val _).mp on
    let j:Fin n:=⟨c.val-b,by omega⟩
    have less : j< c := by change c.val-b< c.val;omega
    have ar : j.rev.val=n-1-c.val+b := by simp only [j,Fin.val_rev];omega
    have leg : gap j c=b := by simp only [gap,j];omega
    have ok : j∈allowed a := (allowed_rev a j).mp ((natural_entry a j.rev).mp (ar.symm ▸ on))
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,less,leg ▸ hb⟩,leg⟩

theorem right {n : ℕ} (a c : Fin n) (A : Finset ℕ) (pos : ∀ b∈A,0< b) (b : ℕ) :
    b∈entries false a c A ↔ b∈A ∧ (columns n a.val).testBit (c.val+b)=true := by
  constructor
  · intro h; obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    obtain ⟨ok,less,leg⟩:=mem_filter.mp hj;change c< j at less
    have ar : j.val=c.val+gap j c := by unfold gap;change _< _ at less;omega
    exact ⟨leg,ar ▸ (natural_entry a j).mpr ok⟩
  · rintro ⟨hb,on⟩;have bp:=pos b hb
    have lim:=(bit_columns (by have :=c.isLt;omega) a.val _).mp on
    let j:Fin n:=⟨c.val+b,lim.1⟩
    have less : c< j := by change c.val< c.val+b;omega
    have leg : gap j c=b := by simp only [gap,j];omega
    have ok : j∈allowed a := (natural_entry a j).mp on
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,less,leg ▸ hb⟩,leg⟩

end H2MidUnionMasks
end

noncomputable section
namespace H2MidCondFast
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2MidPackReplay H2MidPackFast H2MidCondReplay

def coeff (n m a i : ℕ) : ℤ := ((m >>> (8*(a*n+i))) % 256 : ℕ)-(128:ℤ)

def rowBound (n a : ℕ) (m pre : Array ℕ) (u v : ℕ) : Bool :=
  every n fun g=> every n fun c=> !compat n a g c ||
    decide (coeff n u a g+coeff n v a c ≤ (cost n a m pre g c:ℤ)+cost n a m pre (n-1-g) (n-1-c))

def rowTotal (n a u : ℕ) : ℤ := ((List.range n).map (coeff n u a)).sum

def surplus (n a u v : ℕ) : Bool := decide (2*((3*(n-2-n%2):ℕ):ℤ)< rowTotal n a u+rowTotal n a v)

private theorem at_index {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

theorem at_allowed {n : ℕ} {f : ℕ→Bool} (h : every n (fun a => (2*a==n-1) || f a)=true)
    (a : Fin n) (ok : 2*a.val≠n-1) : f a.val=true := by
  have v:=at_index h a
  simpa [ok] using v

end H2MidCondFast
end

noncomputable section
namespace H2MidPool
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2MidRow

def gross {n : ℕ} (a c : Fin n) (B : Finset ℕ) : ℕ :=
  (side true a c B).card+(side false a c B).card

def oldLegs {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (g : Fin n) :=
  (B g).filter (fun b => ((g.val^2+b^2:ℕ):ℤ)∈colors p)

def spectrum {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) : Finset ℕ :=
  univ.biUnion (fun g => (oldLegs p B g).image (fun b=> g.val^2+b^2))

def loss {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) : ℕ :=
  ∑ g,gross (p 0) (p g) (oldLegs p B g)

def Separated {n : ℕ} (B : Fin n → Finset ℕ) : Prop :=
  ∀ (g k : Fin n) (b c : ℕ), b∈B g → c∈B k → g.val^2+b^2=k.val^2+c^2 → g=k

theorem spectrum_mem {n : ℕ} {p : Equiv.Perm (Fin n)} {B : Fin n → Finset ℕ} {d : ℕ}
    (hd : d∈spectrum p B) : ∃ g, ∃ b∈B g, ((d:ℕ):ℤ)∈colors p ∧ g.val^2+b^2=d := by
  obtain ⟨g,_,hb⟩:=mem_biUnion.mp hd
  obtain ⟨b,old,rfl⟩:=mem_image.mp hb
  exact ⟨g,b,(mem_filter.mp old).1,(mem_filter.mp old).2,rfl⟩

theorem spectrum_card {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (sep : Separated B) :
    (spectrum p B).card=∑ g,(oldLegs p B g).card := by
  classical
  have dis : (↑(univ : Finset (Fin n)):Set (Fin n)).PairwiseDisjoint
      (fun g=>(oldLegs p B g).image (fun b=> g.val^2+b^2)) := by
    intro g hg k hk ne;apply disjoint_left.mpr
    intro x ix jx;obtain ⟨b,hb,rfl⟩:=mem_image.mp ix;obtain ⟨c,hc,eq⟩:=mem_image.mp jx
    exact ne (sep g k b c (mem_filter.mp hb).1 (mem_filter.mp hc).1 eq.symm)
  rw [spectrum,card_biUnion dis];apply sum_congr rfl
  intro g _;apply card_image_of_injective;intro b c eq
  have sq:b^2=c^2:=Nat.add_left_cancel eq;nlinarith only [sq,Nat.zero_le b,Nat.zero_le c]

private theorem side_old {n : ℕ} (l : Bool) (a c : Fin n) (O : Finset ℕ) :
    (side l a c O).card ≤ O.card := by
  apply card_le_card_of_injOn (fun j => gap j c)
  · exact fun j hj => (mem_filter.mp hj).2.2
  · intro i hi j hj eq
    have h := (mem_filter.mp hi).2.1
    have h' := (mem_filter.mp hj).2.1
    apply Fin.ext
    change gap i c=gap j c at eq
    unfold gap at eq
    cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h h' <;>
      change _ < _ at h h' <;> omega

private theorem split_side {n : ℕ} (l : Bool) (a c : Fin n) (B O : Finset ℕ) :
    (side l a c B).card ≤ (side l a c (B\O)).card + (side l a c O).card := by
  have sub : side l a c B ⊆ side l a c (B\O) ∪ side l a c O := by
    intro j hj;obtain ⟨ok,dir,b⟩:=mem_filter.mp hj
    by_cases present : gap j c∈O
    · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,present⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_sdiff.mpr ⟨b,present⟩⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem loss_le {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (sep : Separated B) :
    loss p B≤2*(spectrum p B).card := by
  rw [spectrum_card p B sep,two_mul,←sum_add_distrib]
  apply sum_le_sum;intro g _
  exact Nat.add_le_add (side_old true _ _ _) (side_old false _ _ _)

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

theorem trials_of_loss {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B)
    (enough : 3*(allowed (p 0)).card+loss p B < ∑ g, gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let a:=p 0
  let O (g : Fin n):=oldLegs p B g
  let F (g : Fin n):=B g \ O g
  let J (g : Fin n):=side true a (p g) (F g) ∪ side false a (p g) (F g)
  let G (g : Fin n):=(J g).image p.symm
  let T:=(allowed a).image p.symm
  have reverse (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have member (g : Fin n) {j : Fin n} (hj : j∈J g) :
      j∈allowed a ∧ gap j (p g)∈F g := by
    rcases mem_union.mp hj with h|h <;>
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have facts (g y : Fin n) (hy : y∈G g) : gap (p y) (p g)∈F g := by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
    simpa only [Equiv.apply_symm_apply] using (member g hj).2
  have count (g : Fin n) : gross a (p g) (B g)≤(G g).card+gross a (p g) (O g) := by
    have l:=split_side true a (p g) (B g) (O g)
    have r:=split_side false a (p g) (B g) (O g)
    have dis : Disjoint (side true a (p g) (F g)) (side false a (p g) (F g)) := by
      apply disjoint_left.mpr
      intro j x y
      exact (show j< p g from (mem_filter.mp x).2.1).not_gt
        (show p g< j from (mem_filter.mp y).2.1)
    have eq : (G g).card=(side true a (p g) (F g)).card+(side false a (p g) (F g)).card := by
      unfold G J
      rw [card_image_of_injective _ p.symm.injective,card_union_of_disjoint dis]
    rw [eq];dsimp [F,gross];omega
  apply interval_trials p 0 univ T G
  · intro g _ y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨j,(member g hj).1,rfl⟩
  · intro y hy
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    have py : p y=j := by rw [←eq,Equiv.apply_symm_apply]
    obtain ⟨diff,opp,mid⟩ := (mem_filter.mp hj).2
    apply legal_of_exclusions
    · intro z
      have v:=congrArg Fin.val z
      simp only [Fin.val_rev,Fin.val_zero] at v; omega
    · intro z
      apply mid
      rw [←py,←reverse,z]
    · intro z
      exact diff (by rw [←py,←z])
    · intro z
      apply opp
      rw [←py,z,reverse]
  · intro g _ y hy
    obtain ⟨inB,absent⟩:=mem_sdiff.mp (facts g y hy)
    have b:=legs g _ inB
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at b; omega
    · intro eq; subst y; simp [gap] at b
    · rw [view_zero]
      exact fun old => absent (mem_filter.mpr ⟨inB,old⟩)
  · intro y _ g _ k _ gy ky eq
    have bg:=(mem_sdiff.mp (facts g y gy)).1
    have bk:=(mem_sdiff.mp (facts k y ky)).1
    have gs:=legs g _ bg
    have ks:=legs k _ bk
    rw [view_zero,view_zero] at eq
    have e : k.val^2+gap (p y) (p k)^2=g.val^2+gap (p y) (p g)^2 := by exact_mod_cast eq.symm
    exact sep g k _ _ bg bk e.symm
  · have sz : T.card=(allowed a).card := card_image_of_injective _ p.symm.injective
    rw [sz]
    have h:=sum_le_sum (s:=univ) (fun g _ => count g)
    rw [sum_add_distrib] at h
    change (∑ g,gross a (p g) (B g)) ≤ (∑ g,(G g).card)+loss p B at h
    change 3*(allowed a).card+loss p B < ∑ g,gross a (p g) (B g) at enough
    omega


end H2MidPool
end

noncomputable section
namespace H2MidPoolCorner
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPool

private theorem side_bound {n : ℕ} (l : Bool) (a c : Fin n) (B : Finset ℕ) : (side l a c B).card≤ B.card := by
  apply card_le_card_of_injOn (fun j=> gap j c)
  · intro j hj;exact (mem_filter.mp hj).2.2
  · intro i hi j hj eq
    have h:=(mem_filter.mp hi).2.1;have k:=(mem_filter.mp hj).2.1
    apply Fin.ext;change gap i c=gap j c at eq;unfold gap at eq
    cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h k <;> change _ < _ at h k <;> omega

private theorem gross_bound {n : ℕ} (a c : Fin n) (B : Finset ℕ) : gross a c B≤2*B.card := by
  rw [two_mul];exact Nat.add_le_add (side_bound true _ _ _) (side_bound false _ _ _)

private theorem singleton_bound {n : ℕ} (a c : Fin n) : gross a c {gap a c}≤1 := by
  have excluded (j : Fin n) {l : Bool} (h : j∈side l a c {gap a c}) : j≠a :=
    (mem_filter.mp (mem_filter.mp h).1).2.1
  have same (j : Fin n) {l : Bool} (h : j∈side l a c {gap a c}) : gap j c=gap a c :=
    mem_singleton.mp (mem_filter.mp h).2.2
  by_cases lower : a.val≤ c.val
  · have none : side true a c {gap a c}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j h
      have dir : j< c := (mem_filter.mp h).2.1
      have eq:=same j h;apply excluded j h;apply Fin.ext
      unfold gap at eq;change _ < _ at dir;omega
    unfold gross;rw [none,card_empty,Nat.zero_add]
    simpa only [card_singleton] using side_bound false a c {gap a c}
  · have none : side false a c {gap a c}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j h
      have dir : c< j := (mem_filter.mp h).2.1
      have eq:=same j h;apply excluded j h;apply Fin.ext
      unfold gap at eq;change _ < _ at dir;omega
    unfold gross;rw [none,card_empty,Nat.add_zero]
    simpa only [card_singleton] using side_bound true a c {gap a c}

private theorem pin_bound {n : ℕ} (a c : Fin n) (O : Finset ℕ) (pin : gap a c∈O) : gross a c O+1≤2*O.card := by
  let b:=gap a c
  have split (l:Bool) : (side l a c O).card ≤ (side l a c (O.erase b)).card+(side l a c {b}).card := by
    have sub : side l a c O⊆side l a c (O.erase b)∪side l a c {b} := by
      intro j hj;obtain ⟨ok,dir,z⟩:=mem_filter.mp hj
      by_cases e : gap j c=b
      · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,mem_singleton.mpr e⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_erase.mpr ⟨e,z⟩⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have u:=split true;have v:=split false;have first:=gross_bound a c (O.erase b);have second:=singleton_bound a c
  change gross a c {b}≤1 at second
  have sz:=card_erase_of_mem pin;change (O.erase b).card=O.card-1 at sz
  have pos:=card_pos.mpr (show O.Nonempty from ⟨_,pin⟩)
  dsimp [gross] at first second ⊢;omega

def corner {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) : ℕ :=
  (0:Fin n).rev.val^2+gap (p 0) (p (0:Fin n).rev)^2

theorem loss_plus_one {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n→Finset ℕ)
    (sep : Separated B) (K : ℕ)
    (canonical : ∀ (g : Fin n) (b : ℕ), b∈B g → g.val^2+b^2=corner p → g=(0:Fin n).rev)
    (cap : (insert (corner p) (spectrum p B)).card≤ K) : loss p B+1≤2*K := by
  classical
  by_cases h : corner p∈spectrum p B
  · rw [insert_eq_of_mem h] at cap
    let k:Fin n:=(0:Fin n).rev
    let b0:=gap (p 0) (p k)
    obtain ⟨g,b,hb,used,eq⟩:=spectrum_mem h
    have eg : g=k:=canonical _ _ hb eq;subst g
    change k.val^2+b^2=k.val^2+b0^2 at eq
    have sq : b^2=b0^2:=Nat.add_left_cancel eq
    have eb : b=b0:=by nlinarith only [sq,Nat.zero_le b,Nat.zero_le b0]
    subst b
    have pinned : b0∈oldLegs p B k := mem_filter.mpr ⟨hb,used⟩
    have cut:=pin_bound (p 0) (p k) (oldLegs p B k) pinned
    let f(g:Fin n):=gross (p 0) (p g) (oldLegs p B g)
    let t(g:Fin n):=(oldLegs p B g).card
    have rest:=sum_le_sum (s:=(univ:Finset (Fin n)).erase k) (fun g _=> gross_bound (p 0) (p g) (oldLegs p B g))
    change (∑ g∈univ.erase k,f g)≤∑ g∈univ.erase k,2*t g at rest
    simp only [two_mul,sum_add_distrib] at rest
    have cf:=sum_erase_add univ f (mem_univ k)
    have ct:=sum_erase_add univ t (mem_univ k)
    rw [spectrum_card p B sep] at cap
    change (∑ g,t g)≤ K at cap;change f k+1≤2*t k at cut
    change (∑ g,f g)+1≤2*K;omega
  · rw [card_insert_of_notMem h] at cap
    have u:=loss_le p B sep;omega

end H2MidPoolCorner
end

noncomputable section
namespace H2PoolOld
open Finset OMAHalfTurnPrice

def dist {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  gap i j ^ 2 + gap (p i) (p j) ^ 2

def rowColors {n : ℕ} (p : Equiv.Perm (Fin n)) (g : ℕ) : Finset ℕ :=
  ((edges n).filter fun e => gap e.1 e.2 = g).image fun e => dist p e.1 e.2

/-- The labels on actual edges with at least one long leg. Column gaps are
    row gaps of the transposed permutation. -/
def pool {n : ℕ} (p : Equiv.Perm (Fin n)) (T : ℕ) : Finset ℕ :=
  ((range n).filter fun g => T ≤ g).biUnion fun g =>
    rowColors p g ∪ rowColors p.symm g

def capacity (n T : ℕ) : ℕ :=
  ∑ g ∈ (range n).filter (fun g => T ≤ g), 2 * ((n-g+1)/2)

private theorem gap_swap {n : ℕ} (i j : Fin n) : gap j i = gap i j := by
  unfold gap
  omega

private theorem gap_mirror {n : ℕ} (i j : Fin n) : gap j.rev i.rev = gap i j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold gap
  rw [Fin.val_rev, Fin.val_rev]
  omega

private theorem gap_range {n : ℕ} (i j : Fin n) (ne : i ≠ j) :
    0 < gap i j ∧ gap i j < n := by
  have hi := i.isLt
  have hj := j.isLt
  have h : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
  unfold gap
  omega

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (turn : Fin.revPerm*p*Fin.revPerm=p) (i : Fin n) : p i.rev=(p i).rev := by
  have h := DFunLike.congr_fun turn i.rev
  change (p i.rev.rev).rev = p i.rev at h
  simpa only [Fin.rev_rev] using h.symm

private theorem row_cap {n : ℕ} (p : Equiv.Perm (Fin n))
    (mirror : ∀ i, p i.rev=(p i).rev) (g : ℕ) :
    (rowColors p g).card ≤ (n-g+1)/2 := by
  let reps := ((edges n).filter fun e => gap e.1 e.2=g ∧ e.1.val<(n-g+1)/2)
  have cover : rowColors p g ⊆ reps.image (fun e => dist p e.1 e.2) := by
    intro q hq
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hq
    obtain ⟨he,hh⟩ := mem_filter.mp h
    have ij : i< j := (mem_filter.mp he).2
    change gap i j = g at hh
    by_cases early : i.val < (n-g+1)/2
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨he,hh,early⟩,rfl⟩
    · have late : j.rev.val < (n-g+1)/2 := by
        have hi := i.isLt
        have hj := j.isLt
        change i.val< j.val at ij
        unfold gap at hh
        rw [Fin.val_rev]
        omega
      refine mem_image.mpr ⟨(j.rev,i.rev),mem_filter.mpr ⟨?_,(gap_mirror i j).trans hh,late⟩,?_⟩
      · exact mem_filter.mpr ⟨mem_univ _,Fin.rev_lt_rev.mpr ij⟩
      · simp only [dist,mirror,gap_mirror]
  have count : reps.card ≤ (range ((n-g+1)/2)).card := by
    apply card_le_card_of_injOn (fun e : Edge n => e.1.val)
    · intro e he
      exact mem_range.mpr (mem_filter.mp he).2.2
    · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
      have ij : i< j := (mem_filter.mp (mem_filter.mp hi).1).2
      have kl : k< l := (mem_filter.mp (mem_filter.mp hk).1).2
      have g1 : gap i j=g := (mem_filter.mp hi).2.1
      have g2 : gap k l=g := (mem_filter.mp hk).2.1
      change i.val=k.val at h
      change i.val< j.val at ij
      change k.val< l.val at kl
      unfold gap at g1 g2
      have second : j.val = l.val := by omega
      exact Prod.ext (Fin.ext h) (Fin.ext second)
  exact (card_le_card cover).trans (card_image_le.trans (count.trans_eq (card_range _)))

/-- At row gap g, at most one representative of each half-turn pair is needed. -/
theorem row_bound {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (g : ℕ) :
    (rowColors p g).card ≤ (n-g+1)/2 :=
  row_cap p (commutes turn) g

theorem col_bound {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (g : ℕ) :
    (rowColors p.symm g).card ≤ (n-g+1)/2 := by
  apply row_cap
  intro i
  apply p.injective
  rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]

theorem pool_card {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) :
    (pool p T).card ≤ capacity n T := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro g _
  exact (card_union_le _ _).trans (by
    have h := row_bound p turn g
    have h' := col_bound p turn g
    omega)

private theorem row_mem {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ne : i ≠ j) :
    dist p i j ∈ rowColors p (gap i j) := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,rfl⟩
  · refine mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,gap_swap i j⟩,?_⟩
    simp only [dist,gap_swap i j,gap_swap (p i) (p j)]

/-- One actual long representation suffices, including when the same color
    has another representation with two short legs. -/
theorem edge_mem {n T : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ij : i ≠ j)
    (wide : T ≤ gap i j ∨ T ≤ gap (p i) (p j)) : dist p i j ∈ pool p T := by
  rcases wide with r | c
  · exact mem_biUnion.mpr ⟨gap i j,mem_filter.mpr ⟨mem_range.mpr (gap_range i j ij).2,r⟩,
      mem_union_left _ (row_mem p i j ij)⟩
  · have ne := p.injective.ne ij
    refine mem_biUnion.mpr ⟨gap (p i) (p j),mem_filter.mpr ⟨mem_range.mpr (gap_range _ _ ne).2,c⟩,
      mem_union_right _ ?_⟩
    have e : dist p.symm (p i) (p j)=dist p i j := by simp [dist, Nat.add_comm]
    exact e ▸ row_mem p.symm (p i) (p j) ne

theorem selected_subset_pool {n T : ℕ} (p : Equiv.Perm (Fin n)) (D : Finset ℕ)
    (old : ∀ d ∈ D, (d : ℤ) ∈ OMAHalfTurnPrice.colors p)
    (wide : ∀ d ∈ D, ∀ r s : ℕ, 0 < r → r < n → 0 < s → s < n →
      r ^ 2 + s ^ 2 = d → T ≤ r ∨ T ≤ s) :
    D ⊆ pool p T := by
  intro d hd
  obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp (old d hd)
  have ij : i< j := (mem_filter.mp he).2
  have hr := gap_range i j ij.ne
  have hc := gap_range (p i) (p j) (p.injective.ne ij.ne)
  rw [label_eq] at eq
  have same : dist p i j=d := by exact_mod_cast eq
  exact same ▸ edge_mem p i j ij.ne (wide d hd _ _ hr.1 hr.2 hc.1 hc.2 same)

end H2PoolOld
end

noncomputable section
namespace H2MidPool
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPoolCorner

def Wide {n : ℕ} (T : ℕ) (B : Fin n → Finset ℕ) : Prop :=
  ∀ (g : Fin n) (b : ℕ), b ∈ B g → ∀ (r s : ℕ), 0 < r → r < n → 0 < s → s < n →
    r^2+s^2=g.val^2+b^2 → T ≤ r ∨ T ≤ s

theorem in_pool {n : ℕ} (p : Equiv.Perm (Fin n)) (T : ℕ) (B : Fin n→Finset ℕ) (large : Wide T B) :
    spectrum p B⊆H2PoolOld.pool p T := by
  apply H2PoolOld.selected_subset_pool p (spectrum p B)
  · intro d hd;obtain ⟨g,b,hb,old,eq⟩:=spectrum_mem hd;exact old
  · intro d hd r s rp rn sp sn eq
    obtain ⟨g,b,hb,old,e⟩:=spectrum_mem hd
    exact large g b hb r s rp rn sp sn (eq.trans e.symm)

theorem corner_pool {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n)) (T : ℕ) (inside : T≤ n-1) :
    corner p∈H2PoolOld.pool p T := by
  let k:Fin n:=(0:Fin n).rev
  have kval : k.val=n-1 := by simp [k,Fin.val_rev]
  have length : gap (0:Fin n) k=k.val := by simp [gap]
  have ne : (0:Fin n)≠k := by intro h;have v:=congrArg Fin.val h;change 0=k.val at v;omega
  have long : T≤ gap (0:Fin n) k ∨ T≤ gap (p 0) (p k) := Or.inl (by rw [length,kval];exact inside)
  have h:=H2PoolOld.edge_mem p (0:Fin n) k ne long
  change gap (0:Fin n) k^2+gap (p 0) (p k)^2∈H2PoolOld.pool p T at h
  rw [length] at h;exact h

theorem trials {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B) (large : Wide T B)
    (enough : 3*(allowed (p 0)).card+2*H2PoolOld.capacity n T < ∑ g,gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  have subset:=in_pool p T B large
  have cap:=(card_le_card subset).trans (H2PoolOld.pool_card p turn T)
  have bound:=loss_le p B sep
  exact trials_of_loss hn p turn B legs sep (by omega)

theorem trials_corner {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) (inside : T≤ n-1) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B) (large : Wide T B)
    (canonical : ∀ (g : Fin n) (b : ℕ), b∈B g → g.val^2+b^2=corner p → g=(0:Fin n).rev)
    (enough : 3*(allowed (p 0)).card+2*H2PoolOld.capacity n T ≤ ∑ g,gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  have subset:=insert_subset (corner_pool hn p T inside) (in_pool p T B large)
  have cap:=(card_le_card subset).trans (H2PoolOld.pool_card p turn T)
  have bound:=loss_plus_one p B sep _ canonical cap
  exact trials_of_loss hn p turn B legs sep (by omega)

end H2MidPool
end

noncomputable section
namespace H2PoolOwner
open Finset H2IntervalReplay H2MidPackReplay H2MidPackFast

def owner (table : Array ℕ) (d : ℕ) : ℕ := (table.getD (d/64) 0 >>> (6*(d%64))) % 64

def legsOK (n : ℕ) (table : Array ℕ) (m : Array ℕ) : Bool :=
  every n fun g => every 64 fun b => !(bits m g).testBit b ||
    decide (0< b ∧ b≤ g ∧ owner table (g^2+b^2)=g+1)

def shortOK (T : ℕ) (table : Array ℕ) : Bool :=
  every T fun r => every T fun s => r==0 || s==0 || owner table (r^2+s^2)==0

def edgeOK (n : ℕ) (table : Array ℕ) : Bool :=
  every n fun i => i==0 || owner table ((n-1)^2+i^2)==0 || owner table ((n-1)^2+i^2)==n

private theorem within {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

theorem label {n : ℕ} {table : Array ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val)) :
    0< b ∧ b≤ g.val ∧ owner table (g.val^2+b^2)=g.val+1 := by
  obtain ⟨inside,on⟩ := mem_filter.mp inB
  rw [H2MidPop.bit_compat] at on
  have h := within (within ok g) (⟨b,mem_range.mp inside⟩ : Fin 64)
  simpa only [on,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

theorem wide {T n : ℕ} {table : Array ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (safe : shortOK T table=true) (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val))
    (r s : ℕ) (rp : 0 < r) (sp : 0 < s) (eq : r ^ 2 + s ^ 2 = g.val ^ 2 + b ^ 2) :
    T ≤ r ∨ T ≤ s := by
  by_contra contrary
  have hr : r < T := by omega
  have hs : s < T := by omega
  have check := within (within safe (⟨r,hr⟩:Fin T)) (⟨s,hs⟩:Fin T)
  have no : owner table (r^2+s^2)=0 := by
    simpa [Nat.ne_of_gt rp,Nat.ne_of_gt sp] using check
  rw [eq,(label ok g b inB).2.2] at no
  omega

theorem edge {n : ℕ} {table : Array ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (chk : edgeOK n table=true) (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val))
    (i : ℕ) (pos : 0 < i) (hi : i < n) (eq : g.val ^ 2 + b ^ 2 = (n-1)^2 + i^2) :
    g.val = n-1 := by
  have h := within chk (⟨i,hi⟩:Fin n)
  have e : owner table ((n-1)^2+i^2)=0 ∨ owner table ((n-1)^2+i^2)=n := by
    simpa [Nat.ne_of_gt pos] using h
  rw [←eq,(label ok g b inB).2.2] at e
  omega

end H2PoolOwner
end

noncomputable section
namespace H2PoolDual
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidUnion H2MidPop H2MidPackReplay H2MidCondReplay H2MidCondFast H2IntervalReplay H2MidPackFast H2MidPool

def rowGross (n a table base c : ℕ) : ℕ :=
  let legal:=columns n a
  pop table 8 (base &&& (legal >>> (n-1-c))) + pop table 8 (base &&& (legal >>> c))

def folded (n i : ℕ) := min i (n-1-i)

def poolCoeff (n : ℕ) (m : Array ℕ) (a i : ℕ) : ℤ :=
  ((m.getD (folded n a) 0 >>> (8*folded n i)) % 256 : ℕ) - (128 : ℤ)

def poolTotal (n a : ℕ) (u : Array ℕ) : ℤ := ((List.range n).map (poolCoeff n u a)).sum

def rowBound (n a table : ℕ) (m u v : Array ℕ) := every n fun g=> every n fun c=>
  !compat n a g c || decide (poolCoeff n u a g+poolCoeff n v a c≤
    (rowGross n a table (bits m g) c:ℤ)+rowGross n a table (bits m (n-1-g)) (n-1-c))

def surplus (n a K : ℕ) (u v : Array ℕ) : Bool := decide (2*(K:ℤ)< poolTotal n a u+poolTotal n a v)

private theorem at_index {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

private theorem folded_cases (n i : ℕ) : folded n i=i ∨ folded n i=n-1-i := by
  unfold folded
  rcases le_total i (n-1-i) with h|h
  · exact Or.inl (min_eq_left h)
  · exact Or.inr (min_eq_right h)

private theorem folded_lt {n i : ℕ} (hi : i<n) : folded n i<(n+1)/2 := by
  unfold folded
  rcases le_total i (n-1-i) with h|h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

private theorem folded_id {n i : ℕ} (hi : i<(n+1)/2) : folded n i=i := by
  unfold folded
  exact min_eq_left (by omega)

private theorem folded_zero {n i : ℕ} (hi : i<n) : folded n i=0 ↔ i=0 ∨ i=n-1 := by
  unfold folded
  rcases le_total i (n-1-i) with h|h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

private theorem folded_same {n a c : ℕ} (ha : a<n) (hc : c<n) :
    folded n c=folded n a ↔ c=a ∨ c=n-1-a := by
  unfold folded
  rcases le_total c (n-1-c) with h|h <;> rcases le_total a (n-1-a) with k|k
  · rw [min_eq_left h,min_eq_left k]; omega
  · rw [min_eq_left h,min_eq_right k]; omega
  · rw [min_eq_right h,min_eq_left k]; omega
  · rw [min_eq_right h,min_eq_right k]; omega

private theorem folded_center {n i : ℕ} (hi : i<n) : 2*folded n i=n-1 ↔ 2*i=n-1 := by
  rcases folded_cases n i with h|h <;> rw [h] <;> omega

private theorem columns_folded {n a : ℕ} (ha : a<n) : columns n (folded n a)=columns n a := by
  apply Nat.eq_of_testBit_eq
  intro j
  have eq : (columns n (folded n a)).testBit j=true ↔ (columns n a).testBit j=true := by
    rw [bit_columns (by omega),bit_columns (by omega)]
    rcases folded_cases n a with h|h <;> rw [h] <;> omega
  cases h : (columns n (folded n a)).testBit j <;>
    cases k : (columns n a).testBit j <;> simp_all

private theorem rowGross_reverse {n c : ℕ} (hc : c<n) (a table base : ℕ) :
    rowGross n a table base (n-1-c)=rowGross n a table base c := by
  unfold rowGross
  rw [show n-1-(n-1-c)=c by omega,Nat.add_comm]

private theorem rowGross_folded {n a c : ℕ} (ha : a<n) (hc : c<n) (table base : ℕ) :
    rowGross n (folded n a) table base (folded n c)=rowGross n a table base c := by
  unfold rowGross
  rw [columns_folded ha]
  rcases folded_cases n c with h|h
  · rw [h]
  · rw [h,show n-1-(n-1-c)=c by omega,Nat.add_comm]

private theorem pairGross_folded {n a g c : ℕ} (ha : a<n) (hg : g<n) (hc : c<n)
    (table : ℕ) (m : Array ℕ) :
    (rowGross n (folded n a) table (bits m (folded n g)) (folded n c):ℤ) +
      rowGross n (folded n a) table (bits m (n-1-folded n g)) (folded n c) =
    (rowGross n a table (bits m g) c:ℤ) +
      rowGross n a table (bits m (n-1-g)) (n-1-c) := by
  simp only [rowGross_folded ha hc,rowGross_reverse hc]
  rcases folded_cases n g with h|h
  · rw [h]
  · rw [h,show n-1-(n-1-g)=g by omega,add_comm]

private theorem beqIff {x y z w : ℕ} (h : ((x==y)==(z==w))=true) : x=y ↔ z=w := by
  have e : (x==y)=(z==w) := beq_iff_eq.mp h
  constructor
  · intro eq
    apply beq_iff_eq.mp
    rw [←e]
    exact beq_iff_eq.mpr eq
  · intro eq
    apply beq_iff_eq.mp
    rw [e]
    exact beq_iff_eq.mpr eq

private theorem beqCompat {x y z w : ℕ} (h : x=y ↔ z=w) : ((x==y)==(z==w))=true := by
  apply beq_iff_eq.mpr
  by_cases eq : x=y
  · simp [eq,h.mp eq]
  · have neq : z≠w := fun k => eq (h.mpr k)
    simp [eq,neq]

def halfCompat (n a g c : ℕ) := ((g==0)==(c==a)) && ((2*g==n-1)==(2*c==n-1))

private theorem compat_folded {n a g c : ℕ} (ha : a<n) (hg : g<n) (hc : c<n)
    (h : compat n a g c=true) : halfCompat n (folded n a) (folded n g) (folded n c)=true := by
  unfold compat at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0,hN⟩,hM⟩ := h
  unfold halfCompat
  simp only [Bool.and_eq_true]
  constructor
  · apply beqCompat
    rw [folded_zero hg,folded_same ha hc]
    have e0 := beqIff h0
    have eN := beqIff hN
    tauto
  · apply beqCompat
    rw [folded_center hg,folded_center hc]
    exact beqIff hM

def rowBoundHalf (n a table : ℕ) (m u v : Array ℕ) := every ((n+1)/2) fun g=> every ((n+1)/2) fun c=>
  !halfCompat n a g c || decide (poolCoeff n u a g+poolCoeff n v a c≤
    (rowGross n a table (bits m g) c:ℤ)+rowGross n a table (bits m (n-1-g)) c)

theorem rowBound_of_half {n table : ℕ} {m u v : Array ℕ}
    (h : ∀ a : Fin ((n+1)/2), 2*a.val≠n-1 → rowBoundHalf n a.val table m u v=true)
    (a : Fin n) (acenter : 2*a.val≠n-1) : rowBound n a.val table m u v=true := by
  unfold rowBound
  apply List.all_eq_true.mpr
  intro g gmem
  apply List.all_eq_true.mpr
  intro c cmem
  have hg := List.mem_range.mp gmem
  have hc := List.mem_range.mp cmem
  by_cases same : compat n a.val g c=true
  · have hcompat := compat_folded a.isLt hg hc same
    have center : 2*folded n a.val≠n-1 := fun e => acenter ((folded_center a.isLt).mp e)
    have all := h ⟨folded n a.val,folded_lt a.isLt⟩ center
    have step := at_index (at_index all ⟨folded n g,folded_lt hg⟩) ⟨folded n c,folded_lt hc⟩
    change (!halfCompat n (folded n a.val) (folded n g) (folded n c) ||
      decide (poolCoeff n u (folded n a.val) (folded n g)+poolCoeff n v (folded n a.val) (folded n c)≤
        (rowGross n (folded n a.val) table (bits m (folded n g)) (folded n c):ℤ)+
          rowGross n (folded n a.val) table (bits m (n-1-folded n g)) (folded n c)))=true at step
    simp only [hcompat,Bool.not_true,Bool.false_or,decide_eq_true_eq] at step
    have uu : poolCoeff n u (folded n a.val) (folded n g)=poolCoeff n u a.val g := by
      unfold poolCoeff
      rw [folded_id (folded_lt a.isLt),folded_id (folded_lt hg)]
    have vv : poolCoeff n v (folded n a.val) (folded n c)=poolCoeff n v a.val c := by
      unfold poolCoeff
      rw [folded_id (folded_lt a.isLt),folded_id (folded_lt hc)]
    rw [uu,vv,pairGross_folded a.isLt hg hc table m] at step
    simpa only [same,Bool.not_true,Bool.false_or,decide_eq_true_eq] using step
  · simp [same]


private theorem entries_card {n : ℕ} (l : Bool) (a c:Fin n) (B:Finset ℕ) :
    (entries l a c B).card=(side l a c B).card := by
  apply card_image_of_injOn;intro i hi j hj eq
  have h:=(mem_filter.mp hi).2.1;have k:=(mem_filter.mp hj).2.1
  apply Fin.ext;change gap i c=gap j c at eq;unfold gap at eq
  cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h k <;> change _ < _ at h k <;> omega

theorem gross_eq {n : ℕ} (a c:Fin n) (base table:ℕ)
    (look : ∀ i:Fin 256,H2MidPop.coef table i.val=prefixCount i.val 8)
    (pos : ∀ b∈lengths 64 base,0< b) :
    gross a c (lengths 64 base)=rowGross n a.val table base c.val := by
  let B:=lengths 64 base
  have L : entries true a c B=lengths 64 (base &&& (columns n a.val >>> (n-1-c.val))) := by
    ext b;rw [H2MidUnionMasks.left a c B pos];simp only [B,lengths,mem_filter,mem_range,bit_compat,
      Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true];tauto
  have R : entries false a c B=lengths 64 (base &&& (columns n a.val >>> c.val)) := by
    ext b;rw [H2MidUnionMasks.right a c B pos];simp only [B,lengths,mem_filter,mem_range,bit_compat,
      Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true];tauto
  change (side true a c B).card+(side false a c B).card=_
  rw [←entries_card,←entries_card,L,R,card_pop _ _ look,card_pop _ _ look];rfl

private theorem total_coeff (n a : ℕ) (u : Array ℕ) : poolTotal n a u=∑ k : Fin n,poolCoeff n u a k.val := by
  have h (j : ℕ) : ((List.range j).map (poolCoeff n u a)).sum=∑ k∈range j,poolCoeff n u a k := by
    induction j with
    | zero=> simp
    | succ j ih=> simp [List.range_succ,sum_range_succ,ih]
  unfold poolTotal;rw [h];symm;apply sum_bij (fun i _=> i.val)
  · intro i _;exact mem_range.mpr i.isLt
  · intro i hi j hj eq;exact Fin.ext eq
  · intro k hk;exact ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩
  · intro i _;rfl

theorem first_off_center {n : ℕ} [NeZero n] (hn:3< n) (p:Equiv.Perm (Fin n))
    (turn:Fin.revPerm*p*Fin.revPerm=p) : 2*(p 0).val≠n-1 := by
  intro bad
  have fixed : p 0=(p 0).rev := by apply Fin.ext;rw [Fin.val_rev];have :=(p 0).isLt;omega
  rw [←H2MidPinned.comm turn] at fixed
  have fail:=congrArg Fin.val (p.injective fixed);simp [Fin.val_rev] at fail;omega

theorem allowed_card_le {n : ℕ} (hn : 3< n) (a : Fin n) (ac : 2*a.val≠n-1) : (allowed a).card≤ n-2-n%2 := by
  let m:Fin n:=⟨(n-1)/2,by omega⟩
  let base:Finset (Fin n):={a,a.rev}
  let bad:=if n%2=0 then base else insert m base
  have ar : a≠a.rev := by intro eq;have e:=congrArg Fin.val eq;rw [Fin.val_rev] at e;have :=a.isLt;omega
  have bs : base.card=2 := by simp [base,ar,Finset.card_insert_of_notMem]
  have bc : bad.card=2+n%2 := by
    by_cases even:n%2=0
    · simp [bad,even,bs]
    · have par:n%2=1 := by omega
      have ma:m≠a := by intro eq;have v:=congrArg Fin.val eq;change (n-1)/2=a.val at v;omega
      have mr:m≠a.rev := by intro eq;have v:=congrArg Fin.val eq;change (n-1)/2=a.rev.val at v;rw [Fin.val_rev] at v;have :=a.isLt;omega
      have notin:m∉base := by simp [base,ma,mr]
      simp [bad,par,notin,bs,Finset.card_insert_of_notMem]
  have sub : allowed a⊆univ\bad := by
    intro j hj;obtain ⟨d,o,k⟩:=(mem_filter.mp hj).2
    apply mem_sdiff.mpr ⟨mem_univ _,?_⟩
    by_cases even:n%2=0
    · simpa [bad,even,base] using And.intro d o
    · have jm:j≠m := by
        intro eq;subst j;apply k;apply Fin.ext;rw [Fin.val_rev];change (n-1)/2=n-((n-1)/2+1);omega
      simp [bad,even,base,jm,d,o]
  have h:=card_sdiff_add_card_inter (univ:Finset (Fin n)) bad
  rw [univ_inter,card_univ,Fintype.card_fin,bc] at h
  exact (card_le_card sub).trans (by omega)

theorem gross_bound {n : ℕ} [NeZero n] (hn:3< n) (m:Array ℕ) (table : ℕ) (u v : Array ℕ) (K : ℕ)
    (pos:∀ (g:Fin n) (b:ℕ),b∈lengths 64 (bits m g.val) → 0< b)
    (look:every 256 (fun z=> H2MidPop.coef table z==prefixCount z 8)=true)
    (db:∀ a:Fin n,2*a.val≠n-1 → rowBound n a.val table m u v=true)
    (sr:∀ a:Fin n,2*a.val≠n-1 → surplus n a.val K u v=true)
    (p:Equiv.Perm (Fin n)) (turn:Fin.revPerm*p*Fin.revPerm=p) :
    K<∑ g,gross (p 0) (p g) (lengths 64 (bits m g.val)) := by
  let a:=p 0
  have comm:=H2MidPinned.comm turn
  have center:=first_off_center hn p turn
  have lp (k:Fin 256) := beq_iff_eq.mp (at_index look k)
  have row (g:Fin n) : gross a (p g) (lengths 64 (bits m g.val))=rowGross n a.val table (bits m g.val) (p g).val := gross_eq a (p g) (bits m g.val) table lp (pos g)
  change K<∑ g,gross a (p g) (lengths 64 (bits m g.val));simp_rw [row]
  apply H2MidRow.dual p turn (fun g c=> rowGross n a.val table (bits m g.val) c.val)
    (fun g=> poolCoeff n u a.val g.val) (fun c=> poolCoeff n v a.val c.val)
  · intro g
    have equ (r:Fin n) : g=r ↔ p g=p r := p.apply_eq_iff_eq.symm
    have e0:=equ 0;have eN:=equ (0:Fin n).rev;have eM:=equ g.rev
    rw [comm] at eN eM
    simp only [Fin.ext_iff,Fin.val_rev,Fin.val_zero,Nat.zero_add] at e0 eN eM
    have a0:g.val=0 ↔(p g).val=a.val:=e0
    have aN:g.val=n-1 ↔(p g).val=n-1-a.val:=by dsimp [a];omega
    have aM:2*g.val=n-1 ↔2*(p g).val=n-1:=by have :=g.isLt;have :=(p g).isLt;omega
    have bool (i j k l:ℕ) (eq:i=j ↔ k=l) : (i==j)=(k==l) := by
      by_cases h:i=j
      · simp [h,eq.mp h]
      · have z:k≠l:=fun x=> h (eq.mpr x);simp [h,z]
    have same : compat n a.val g.val (p g).val=true := by
      simp only [compat,Bool.and_eq_true,beq_iff_eq];exact ⟨⟨bool _ _ _ _ a0,bool _ _ _ _ aN⟩,bool _ _ _ _ aM⟩
    have k:=at_index (at_index (db a center) g) (p g)
    simp only [same,Bool.not_true,Bool.false_or,decide_eq_true_eq] at k
    simpa only [Fin.val_rev,show n-(g.val+1)=n-1-g.val by omega,show n-((p g).val+1)=n-1-(p g).val by omega] using k
  · have k:=sr a center;simpa only [surplus,decide_eq_true_eq,total_coeff] using k

end H2PoolDual
end

noncomputable section
namespace H2PoolReplay
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPool H2MidPoolCorner
open H2IntervalReplay H2MidPackReplay H2MidPackFast

theorem trials {n : ℕ} [NeZero n] (hn : 3 < n) (T : ℕ) (inside : T ≤ n-1)
    (K : ℕ) (m owners : Array ℕ) (table : ℕ) (u v : Array ℕ)
    (budget : 3*(n-2-n%2)+2*H2PoolOld.capacity n T ≤ K+1)
    (valid : H2PoolOwner.legsOK n owners m=true) (safe : H2PoolOwner.shortOK T owners=true)
    (edge : H2PoolOwner.edgeOK n owners=true)
    (look : every 256 (fun z => H2MidPop.coef table z == prefixCount z 8)=true)
    (db : ∀ a : Fin n, 2*a.val ≠ n-1 → H2PoolDual.rowBound n a.val table m u v=true)
    (sr : ∀ a : Fin n, 2*a.val ≠ n-1 → H2PoolDual.surplus n a.val K u v=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  let B (g : Fin n) := lengths 64 (bits m g.val)
  have checked := H2PoolOwner.label valid
  apply H2MidPool.trials_corner hn p turn T inside B
  · exact fun g b hb => ⟨(checked g b hb).1,(checked g b hb).2.1⟩
  · intro g k b c hb hc eq
    have eg := (checked g b hb).2.2
    rw [eq,(checked k c hc).2.2] at eg
    apply Fin.ext; omega
  · intro g b hb r s rp _ sp _ eq
    exact H2PoolOwner.wide valid safe g b hb r s rp sp eq
  · intro g b hb eq
    let z := p (0 : Fin n)
    let w := p (0 : Fin n).rev
    have different : z ≠ w := by
      intro matchAt
      have same := congrArg Fin.val (p.injective matchAt)
      simp [Fin.val_rev] at same
      omega
    have dv : z.val ≠ w.val := fun h => different (Fin.ext h)
    have zl := z.isLt
    have wl := w.isLt
    have pos : 0 < gap z w := by unfold gap; omega
    have hi : gap z w < n := by unfold gap; omega
    apply Fin.ext
    simpa only [Fin.val_rev,Fin.val_zero,Nat.zero_add] using
      H2PoolOwner.edge valid edge g b hb (gap z w) pos hi
        (by simpa only [corner,Fin.val_rev,Fin.val_zero,Nat.zero_add,z,w] using eq)
  · have bound := H2PoolDual.gross_bound hn m table u v K
      (fun g b hb => (checked g b hb).1) look db sr p turn
    have cnt := H2PoolDual.allowed_card_le hn (p 0) (H2PoolDual.first_off_center hn p turn)
    change 3*(allowed (p 0)).card + 2*H2PoolOld.capacity n T ≤
      ∑ g,gross (p 0) (p g) (lengths 64 (bits m g.val))
    omega

end H2PoolReplay
end

noncomputable section
namespace H2Pooled48
open H2MidPackFast H2MidCondFast H2PoolDual
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x31ad499ac, 0x65318e70, 0xcbde75b8e, 0x1f693dd6f2, 0xb5a06a3ac, 0x7952dafcec, 0xfff13b9f6a, 0x1ff7dc37b5e, 0x3dfef3cd6f4, 0x7fffbf7f7be, 0xffdfe567fee, 0x1fffff79bf7e, 0x3ffffdfffbfe, 0x7ffffffdfffe, 0xfffffffffffe]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def owners : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x22000000000000000000000000000000000022000000000000000000000022000000880000000, 0x220000000000000000000000000230000000000000008c0000000000023000000000000000000000000000880, 0x8c00240000000000000000000000000230000000000000000000000000008c0024880000900024000000000000000, 0x25000000000000000940000000022025000000024000000000000940000000000900000000000000, 0x250260000000000000000008c0026940000980000900000000000000000000000000000000024940, 0x9c00000000000000000000009c00260270000000000250000000009800000000000000009000260000008a3000000, 0x280000000000289400000000240000000000000000000000000000009e5000880000000000927000000000000, 0x8c0026000000027000a000000000000000008800000000009c0000000000a23000025000900028027000000026000, 0x26940000000000000000000028027000029000000000000000000000a250220290009c0000a40000029028a40, 0xa40000a8002200000090002a000000000000aa5000980000000000a80000a400000000000000009c0024a29, 0xac0000000000aab000a00000ac0000a6b000ac002a0000000000240000000000280290000000009400009e302a000, 0xb0002c000000ae700000000000000002300002b000a80000000022000000ac00280000009c0000900000029000000, 0xb0000002b02a00000090002c000000000000a40000b00028000000a8002c8a500000000002b00000002c029, 0x9ed02c000000000028b6b00000002402d000b00000b4000002d000b40000ac002c027000000000a00, 0xb0002ab8000002d02e000000b8002e94000002b02cb40000000000900000a8000002d0008c0026b00000ac0000000, 0x2eb40000000026a00000000000bab000029000aad00000002e0000009c0024000000b80000b63000ac002e000, 0xb00000b80000beb000b400000000009af00000002e000000bc002c94000002f000a40000bc002a02f000bc0000880, 0xbc0030000000027000c00000b8003002f000c00030000000ac0000000000be502e02d00000002400000002f022029, 0xb40000ac0030000000bc0000b80000029000c0000098000000000002f030a8000000002eb2b000c00000000, 0x28000000a80000c00000b80000027000beb00002d000b00030a4000000000002500000002e02f000c0002aa00, 0xb80000a2d00000000000002a000000c00000000000000000980000ac002e969000900030b4000002f000000, 0xac0000000000000028000000bc002c00000002702ec00000000026000000025024000000000000a6f000000030000, 0xbc002e00000002b000a00000000000000000c00000000000b0002a94000002f00002d000b80000000000029030000, 0x2d028c00000ac0000baf000000026025000000000000000a8002c000000000030000000000000b40, 0xa000000000009c0000b6b000000000000000000030000000bc002a000000000000b00000000000029, 0xb00028000000be7030000000000000000000ac000002d000000000000000000000a80000b80000000000c2f02ca40, 0x9c002cb8000000000000000000000002f00002b000c00000000000b4000000002a00000000000000000002902e000, 0xb0000000002e000000000000000000ac0000000000bc0000000000aad030000000000000a40000000000a00, 0x30000000000000000000b8000002b00000000000000000002a00000002f000b69000000028027000c00000000, 0xb00000000000000000c00000ac002e000000000000a80000000000a40000a0000002d000bc0000000000000000000, 0x2b000000000000030b80000029028000000000000000000000000b4000000000002f000000000000, 0xac0000000000a80000a4000000002e000000c0000000000000000000000002d000000000000000000000bc002c000, 0xb80000000000000030000000000000b40000000000000000000000b0000002f000000, 0x2e000000000000000000000000c2d00000000000000000002c00000000000002b000bc002a029, 0xb80000000000000000000000b40000000030000000b00000000000ac0000a8000000000002f000000000000, 0x2d00000000000002c000000c2b02a000000000000000000000000000000bc0000000000000000000, 0xb00000ac000000000000003000000000000000000000000000000002f00000000000000000000000002e000, 0xc00000000000000000000000000000bc0000000000000000000000b80000000000000000b40, 0x3000000000000000000000000002f00000000000000000002e00000000000002d00000002c02b000000000000, 0xbc0000000000000000b80000000000b40000b00000000000000000000000000000000000000000000, 0x2e00000002d02c000000000000000000000000000000000000000000000000000000000000000000c00000000, 0x3000000000000000000002f000000, 0xc00000000000000000bc0000000000b80000b40000000000000, 0x3000000000000002f00000002e02d000000000000000000000000000000000000000000000000, 0xbc0000b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xc00000000, 0x3000000002f02e000000000000000000000000000, 0xc00000bc0000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x3002f000000000000, 0xc00000000000000000000000000000000000000000000000000000000, 0x0, 0x30000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Nat := #[0x80808080808080808094909a9b949b9d9e9da7a2a5aaacae, 0x808080808080808080938f9899939a9c9d9ca6a1a4aaabae, 0x8080808080808080809390999a939a9d9d9da6a2a4aaabae, 0x808080808080808080938f9999939a9c9d9ca6a2a4aaabae, 0x808080808080808080938f9999939a9c9d9ca6a2a4aaabae, 0x808080808080808080938f999a939a9d9d9ba6a1a4aaabae, 0x808080808080808080938e999993999d9d9da6a1a4aaabae, 0x808080808080808080928e989992989c9d9ca6a1a4aaabae, 0x808080808080808080928e989892989c9c9ca6a1a3aaabae, 0x808080808080808080928e999892989c9c9ca7a2a4aaabae, 0x808080808080808080928e989791989c9c9ca6a0a4aaabae, 0x808080808080808080928f989992989c9c9ca6a1a4aaabae, 0x808080808080808080928e989892999c9c9ca6a1a4aaabae, 0x808080808080808080918e989992989c9c9ca6a1a4aaabae, 0x808080808080808080928d989892999c9c9ca6a1a4aaabae, 0x808080808080808080928f989992999c9c9ca6a1a4aaabae, 0x808080808080808080918e979891989c9d9da6a1a4aaabae, 0x808080808080808080928e989792999d9d9da7a2a5aaacae, 0x808080808080808080928c989891989d9d9ca7a2a5aaabae, 0x808080808080808080928e989992999d9d9da7a2a5aaabae, 0x808080808080808080928e989992989d9c9ca7a1a3aaabae, 0x808080808080808080928e979993999d9d9da7a2a5aaacae, 0x808080808080808080928f999993999d9d9ca7a2a5aaabae, 0x808080808080808080928e989992999d9d9da7a2a5aaacae]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Nat := #[0x7f7f7f7f7f7f8080808080808080808080807f7e7e7d7d80, 0x808080808080808080808080808080808080807f7f7f807e, 0x7f8080808080808080808080808080808080807f7e807e7d, 0x7f80808080808080808080808080808080808080807f7d7d, 0x7f807f80808080808080808080808080808080807f7e7d7e, 0x808080808080808080808080808080808080807f7f7e7e7d, 0x7f8080808080808080808080808080808080807f7f7f7d7e, 0x80808080808080808080808080808080808080807f7f7f7e, 0x80808080808080808080808080808080808080807f7f7e7e, 0x7f807f80808080808080808080808080808080807f7f7e7d, 0x8080808080808080808080808080808080808080807f7f7e, 0x7f8080808080808080808080808080808080807f7f7e7e7e, 0x7f808080808080808080808080808080808080807f7f7e7d, 0x7f8080808080808080808080808080808080807f7f7f7e7e, 0x7f808080808080808080808080808080808080807f7f7d7e, 0x7f8080808080808080808080808080808080807f7e7e7e7d, 0x7f7f808080808080808080808080808080808080807f7e7e, 0x7e7f7f7f7f7f8080808080808080808080808080807e7e7d, 0x7e807f7f7f808080808080808080808080808080807f7e7d, 0x7e7f7f7f807f808080808080808080808080807f7f7f7d7d, 0x808080807f8080808080808080808080808080807f7e7f7d, 0x7e7f807f7f7f7f8080808080808080808080807f7f7e7d7e, 0x7e807f7f7f80808080808080808080808080807f7f7e7d7d, 0x807f7f7f7f7f7f8080808080808080808080807f7e7f7d7d]
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==48-1) || H2PoolDual.rowBoundHalf 48 a table m u v
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked0 : every 2 (fun k => good (0+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked2 : every 2 (fun k => good (2+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked4 : every 2 (fun k => good (4+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked6 : every 2 (fun k => good (6+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked8 : every 2 (fun k => good (8+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked10 : every 2 (fun k => good (10+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked12 : every 2 (fun k => good (12+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked14 : every 2 (fun k => good (14+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked16 : every 2 (fun k => good (16+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked18 : every 2 (fun k => good (18+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked20 : every 2 (fun k => good (20+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked22 : every 2 (fun k => good (22+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 24) : good a.val=true := by
  by_cases h0 : a.val < 2
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h2 : a.val < 4
  · have step := List.all_eq_true.mp checked2 (a.val-2) (List.mem_range.mpr (by omega))
    simpa only [show 2+(a.val-2)=a.val by omega] using step
  by_cases h4 : a.val < 6
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h6 : a.val < 8
  · have step := List.all_eq_true.mp checked6 (a.val-6) (List.mem_range.mpr (by omega))
    simpa only [show 6+(a.val-6)=a.val by omega] using step
  by_cases h8 : a.val < 10
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h10 : a.val < 12
  · have step := List.all_eq_true.mp checked10 (a.val-10) (List.mem_range.mpr (by omega))
    simpa only [show 10+(a.val-10)=a.val by omega] using step
  by_cases h12 : a.val < 14
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h14 : a.val < 16
  · have step := List.all_eq_true.mp checked14 (a.val-14) (List.mem_range.mpr (by omega))
    simpa only [show 14+(a.val-14)=a.val by omega] using step
  by_cases h16 : a.val < 18
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h18 : a.val < 20
  · have step := List.all_eq_true.mp checked18 (a.val-18) (List.mem_range.mpr (by omega))
    simpa only [show 18+(a.val-18)=a.val by omega] using step
  by_cases h20 : a.val < 22
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h22 : a.val < 24
  · have step := List.all_eq_true.mp checked22 (a.val-22) (List.mem_range.mpr (by omega))
    simpa only [show 22+(a.val-22)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 48)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 48, ∃ s : Finset (Fin 48), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=48) (by decide) 33 (by decide) 393 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (H2PoolDual.rowBound_of_half (n:=48) (m:=m) (table:=table) (u:=u) (v:=v)
      (fun a ha => by have step := all_rows a; simpa [good,ha] using step))
    (at_allowed (n:=48) (f:=fun a => H2PoolDual.surplus 48 a 393 u v) (by decide +kernel)) p turn
end H2Pooled48
end

noncomputable section
namespace H2Pooled50
open H2MidPackFast H2MidCondFast H2PoolDual
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x4bde75b8e, 0x1c693dd672, 0xb5a06a1a4, 0x7952dabcac, 0xfe613b8f62, 0x1ff35c37b5e, 0x1cfc73cd2f0, 0x7fe7af777bc, 0xfedde567dae, 0x1ffff779bf7a, 0x3ffffdeffbde, 0x7fff7ffdbefc, 0xfffffbf6afbe, 0x1fffffffffffe, 0x3fffffffffffe]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def owners : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x24000000000000000000000000000000000000000000000000000000000024000000900024000000000000000, 0x25000000000000000940000000000025000000024000000000000940000000000900000000000000, 0x25026000000000000000000000000940000980000900000000000000000000000000000000024000, 0x9c00000000000000000000009c0000027000000000025000000000980000000000000000900026000000000000000, 0x289400000000240000000000000000000000000000009e5000000000000000900000000000000, 0x26000000027000a000000000000000000000000000009c0000000000a00000025000900028027000000026000, 0x26940000000000000000000028000000029000000000000000000000a250000290009c0000a40000029028a40, 0xa40000a8000000000090002a000000000000aa5000980000000000000000a400000000000000009c0024029, 0xac000000000002b000a00000ac0000a6b00000002a0000000000240000000000280290000000009400009c002a000, 0xb0002c000000ae700000000000000000000002b000a80000000000000000ac00280000009c0000900000029000000, 0xb0000002b02a00000090002c000000000000a40000000028000000a8002c02500000000002b00000002c029, 0x9ed02c000000000028b6b00000002402d000b00000b40000000000b40000ac0000027000000000a00, 0xb0002ab8000002d02e000000b8002e94000002b02cb40000000000900000a8000002d000000026b00000000000000, 0x2eb40000000026a00000000000bab000029000aad00000002e0000009c0024000000b80000b40000ac0000000, 0xb00000b80000beb000b400000000009af00000002e000000bc002c94000002f000a40000bc002a02f000000000000, 0xbc0030000000027000c00000b8003002f000c00030000000ac0000000000be502e02d000000024000000000000029, 0xb40000ac0030000000bc0000b80000029000c0000098000000000002f030a8000000002eb2b000000000000, 0x28000000a80000c40000b80000027000bf100002d000b00030c4000000000003100000002ec40000c3102ac40, 0x32c40000a2d000c80000000032000000cb1032000000000000980000ac002ec69000900030b4000002f000031, 0xac0000000000000032000000bc002cc4000002702ec80000000026000000025032031000000000a6f000c80030000, 0xbc002e00000002b000c80000000000000000c00000c40000b0003294000002f00002d000b80000000000cb1030000, 0x2d028c00000ac0000baf000c80026c65000000000000000a8002c000000000032000000000000b71, 0xa000000000009c0000c6b000000000c80000000030000000bc002a000000000000b00000031032029, 0xb00028c40000be7030000000000000000000c8000002d000000000000000000000ab1000b80000000000c2f032a40, 0x9c002cb80000000000c8000000000002f000031000c00000000000b4000000002a00000000003200000002902e000, 0xb0000000002e000000000000000000ac0000000000bc0032000000aad030c40000000000a40000000000a00, 0x30000000000032c40000b8000002b00000000000000000002a00000002f000b69000000028027000c80000031, 0xb00000000000000000c00000ac002e000000031000c80000000000a40000a0000002d000bc0000000000000000000, 0x2b000000000000030b80000029028000000000000c40000000032b4000000000002f000000000000, 0xac0032000000a80000a4000000002e000000c0000000000000000000000002d000031000000000000000c8002c000, 0xc80000b80000000000000030000000000000b40000000000000000000000c4000002f000000, 0x2e000000000032000000000000c2d00000000000000000002c00000000000002b000bf102a029, 0xb80000000000000000000000b40000c80030000000b00000000000ac0000a8000000000002f000000000c40, 0x2d00000000000002c000000c2b032000000000000000000000000000000bc0000000000000000031, 0xb00000ac0000000000000030000000000000c8000000000000000002f00000000000000000000000002ec40, 0xc00000000000000000000032000000bc0000000000000000000000b80000000000031000b40, 0x3000000000000000000000000002f000c8000000000000002e00000000000002d00000002cc6b000000000000, 0xbc0000000000000032b80000000000b40000b00000000000000000031000000000000000000000000, 0x2e00000002d02cc80000000000000000000000000000000000c40000000000000000000000000000c00000000, 0x3200000000000000000000000000000003100000000000000000000000003000000000000000000002f000000, 0xc40000000000000000000000c00000000000000000bc0000000000b80000b40000000000000, 0x3000000000000002f00000002e02d000000000000000000000000000000000000000c80000000, 0xbc0000b80000000000000000000000000000000000000000000000000000000032000000000000000000000000031, 0xc80000000000000000000000c40000000000000000c00000000, 0x3200000000000000000003100000000000003000000002f02e000000000000000000000000000, 0xc40000000000c00000bc0000000000000000000000000000000000000000000000000000000000000000000, 0xc80000000, 0x3200000000000003100000003002f000000000000, 0xc80000000000c40000c00000000000000000000000000000000000000000000000000000000, 0x0, 0x32000000031030000, 0xc80000c40000000000000000000000000000000000000000000000000, 0x0, 0x32031, 0xc80000000000000000000000000000000000000000000000000, 0x0, 0x32000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Nat := #[0x8080808080808080808098969097989e98a29ea3a8a7a4afb0, 0x8080808080808080808098969097989e99a29ea3a8a7a4afb0, 0x8080808080808080808098979098999e99a39ea3a8a7a4afb0, 0x8080808080808080808098969097979e99a29ea3a8a6a4afb0, 0x8080808080808080808098969097989d98a29ea3a8a6a4afb0, 0x8080808080808080808098968f97979d98a19ea3a8a6a4afb0, 0x8080808080808080808099979098989e98a29ea3a8a6a4afb0, 0x8080808080808080808098979097989e98a29ea3a8a6a4afb0, 0x8080808080808080808098978f97989e98a19ea3a8a6a4afb0, 0x8080808080808080808097969097979c98a19ea3a8a6a4afb0, 0x8080808080808080808098969097979d98a19ea3a8a6a4afb0, 0x8080808080808080808098968f97979d98a29da3a8a6a4afb0, 0x8080808080808080808098968f96979d98a29da3a8a6a4afb0, 0x8080808080808080808097968f97979d97a29da3a8a6a4afb0, 0x8080808080808080808097969097979d97a19da3a8a6a4afb0, 0x8080808080808080808097959097979d96a19ea3a8a6a4afb0, 0x8080808080808080808097968f96989d97a29ea3a8a6a4afb0, 0x8080808080808080808097958f97989d98a29da3a8a7a4afb0, 0x8080808080808080808096958f97989d98a29ea3a8a7a4afb0, 0x8080808080808080808098959097989d98a29ea3a8a6a4afb0, 0x8080808080808080808097958f95979d97a19ea3a8a6a4afb0, 0x8080808080808080808096968f97969d97a19ea3a8a6a4afb0, 0x8080808080808080808097968f97989d98a29da3a8a6a4afb0, 0x8080808080808080808097969097989d98a29da3a8a6a4afb0, 0x8080808080808080808097969097979d98a29ea3a8a6a4afb0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Nat := #[0x808080808080808080808080808080808080808080807f7e80, 0x8080808080808080808080808080808080808080807f7f807d, 0x8080808080807f7f8080808080808080808080807f7e807e7d, 0x808080808080808080808080808080808080808080807f7e7d, 0x8080808080808080808080808080808080808080807f7f7e7e, 0x808080808080808080808080808080808080808080807f7f7e, 0x808080808080808080808080808080808080807f7f7f7e7d7d, 0x7f808080808080808080808080808080808080807f7e7e7e7d, 0x80808080808080808080808080808080808080807f7e7e7e7d, 0x80808080808080808080808080808080808080807f7f7e7e7e, 0x80808080808080808080808080808080808080807f7f7f7e7e, 0x80808080808080808080808080808080808080807f7f7e7d7d, 0x80808080808080808080808080808080808080807f7e7e7e7d, 0x8080808080808080808080808080808080808080807f7f7d7d, 0x8080808080808080808080808080808080808080807f7f7e7d, 0x80808080808080808080808080808080808080807f807e7e7e, 0x80808080808080808080808080808080808080807f7f7f7e7d, 0x80808080808080808080808080808080808080807f7f7e7e7d, 0x8080808080808080808080808080808080808080807f7e7d7e, 0x80808080808080808080808080808080808080807f7f7e7d7d, 0x808080808080808080808080808080808080808080807f7f7e, 0x8080808080808080808080808080808080808080807f7f7e7e, 0x8080808080808080808080808080808080808080807e7e7e7d, 0x80808080808080808080808080808080808080807f7f7e7d7d, 0x80808080808080808080808080808080808080807f7f7e7e7e]
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==50-1) || H2PoolDual.rowBoundHalf 50 a table m u v
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked0 : every 2 (fun k => good (0+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked2 : every 2 (fun k => good (2+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked4 : every 2 (fun k => good (4+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked6 : every 2 (fun k => good (6+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked8 : every 2 (fun k => good (8+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked10 : every 2 (fun k => good (10+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked12 : every 2 (fun k => good (12+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked14 : every 2 (fun k => good (14+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked16 : every 2 (fun k => good (16+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked18 : every 2 (fun k => good (18+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked20 : every 2 (fun k => good (20+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked22 : every 2 (fun k => good (22+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked24 : every 1 (fun k => good (24+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 25) : good a.val=true := by
  by_cases h0 : a.val < 2
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h2 : a.val < 4
  · have step := List.all_eq_true.mp checked2 (a.val-2) (List.mem_range.mpr (by omega))
    simpa only [show 2+(a.val-2)=a.val by omega] using step
  by_cases h4 : a.val < 6
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h6 : a.val < 8
  · have step := List.all_eq_true.mp checked6 (a.val-6) (List.mem_range.mpr (by omega))
    simpa only [show 6+(a.val-6)=a.val by omega] using step
  by_cases h8 : a.val < 10
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h10 : a.val < 12
  · have step := List.all_eq_true.mp checked10 (a.val-10) (List.mem_range.mpr (by omega))
    simpa only [show 10+(a.val-10)=a.val by omega] using step
  by_cases h12 : a.val < 14
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h14 : a.val < 16
  · have step := List.all_eq_true.mp checked14 (a.val-14) (List.mem_range.mpr (by omega))
    simpa only [show 14+(a.val-14)=a.val by omega] using step
  by_cases h16 : a.val < 18
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h18 : a.val < 20
  · have step := List.all_eq_true.mp checked18 (a.val-18) (List.mem_range.mpr (by omega))
    simpa only [show 18+(a.val-18)=a.val by omega] using step
  by_cases h20 : a.val < 22
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h22 : a.val < 24
  · have step := List.all_eq_true.mp checked22 (a.val-22) (List.mem_range.mpr (by omega))
    simpa only [show 22+(a.val-22)=a.val by omega] using step
  by_cases h24 : a.val < 25
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 50)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 50, ∃ s : Finset (Fin 50), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=50) (by decide) 35 (by decide) 399 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (H2PoolDual.rowBound_of_half (n:=50) (m:=m) (table:=table) (u:=u) (v:=v)
      (fun a ha => by have step := all_rows a; simpa [good,ha] using step))
    (at_allowed (n:=50) (f:=fun a => H2PoolDual.surplus 50 a 399 u v) (by decide +kernel)) p turn
end H2Pooled50
end

noncomputable section
namespace H2Pooled52
open H2MidPackFast H2MidCondFast H2PoolDual
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1c693dd672, 0xb5a06a184, 0x7152dabcac, 0x5c613b8f62, 0x1fb35c37b5e, 0x18d873cd2f0, 0x7fe5af777bc, 0xfedda467dac, 0x1ffff779bf7a, 0x3effb9adfbde, 0x7ff76fadbef4, 0xfffffbd6afbe, 0x1ffffffd7fffe, 0x3fffff7fb7b7e, 0x7fffffffffffe, 0xffffffffffffe]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def owners : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x25000000000000000940000000000025000000000000000000000940000000000000000000000000, 0x25000000000000000000000000000940000980000000000000000000000000000000000000000000, 0x9c00000000000000000000009c0000027000000000025000000000980000000000000000000026000000000000000, 0x289400000000000000000000000000000000000000009e5000000000000000000000000000000, 0x26000000027000a000000000000000000000000000009c0000000000a00000025000000028027000000026000, 0x26940000000000000000000028000000029000000000000000000000a250000290009c0000a40000029028a40, 0xa40000a8000000000000002a000000000000aa5000980000000000000000a400000000000000009c0000029, 0xac000000000002b000a00000ac0000a6b00000002a0000000000000000000000280290000000009400009c002a000, 0xb00000000000ae700000000000000000000002b000a80000000000000000ac00280000009c0000000000029000000, 0xb0000002b02a00000000002c000000000000a40000000028000000a8002c02500000000002b00000002c029, 0x9ed02c000000000028b6b00000000002d000b00000b40000000000b40000ac0000027000000000a00, 0xb0002ab8000002d02e000000b8002e94000002b02cb40000000000000000a8000002d000000026b00000000000000, 0x2eb40000000026a00000000000bab000029000aad00000002e0000009c0000000000b80000b40000ac0000000, 0xb00000b80000beb000b400000000009af00000002e000000bc002c94000002f000a4000000002a02f000000000000, 0xbc0030000000027000c00000b8003002f000c00030000000ac0000000000be502e02d000000000000000000000029, 0xb40000ac0030000000bc0000b80000029000c0000098000000000002f030a8000000002e02b000000000000, 0x28000000a80000c40000b80000027000bf100002d000b00030c40000000000031000000000c40000c3102ac40, 0x32c40000a2d000c80000000032000000cb1032000000000000980000ac002ec69000000030b4000002f000031, 0xac0000000000000032000000bc002cc4000002702ec80000000026000000025000031000000000a6f000c80030000, 0xbc002e000000ceb000c80000000000033000c00000c40000cc003294000003300002d000cc0000033000cf1030000, 0xcc0000d0000002d034c00000d00034bb3000c80026c65000000000000000cc002c000000000032000000033000b71, 0x34000000a00000000000cc0000d2b000000000c80000000034000000bf302a000000d00000b00000031034029, 0xb00028d00000be7030000000000000000000cc003402d000000000000000000000ab1000d00000033000c2f032a40, 0x9c002cb80000000000c80000d0000002f000cf1000c00000000000b4000000003400000000003200000003302e000, 0xb0000000002e000000cc0000d00000ac0000000000bc0032000000aad030c40000000034a73000000000a00, 0xcc0030000000000032c40000d0000002b00000000000000000002a000000033000b69000000034027000c80000031, 0xb00000d00000000000c00000ac002e033000031000c80000000000a40000a0003402d000bc0000000000000000000, 0x2b000000000000030b80000029034000000000000c40000cc0032b4000000000002f000000000000, 0xac0034000000cc0000a4000000002e000000c0000000000000000000000002d000031000d00000000000cb302c000, 0xc80000b80000d33000000030000000000000b40000000000000000000000c4000002f000000, 0x2e000000000032000000000000c2d000cc003400000000002c00000000000002b000bf102a029, 0xb80000000000000000000000b40000c80030000000b00000000000af3000a80000d0000002f000000000c40, 0xd0000002d00000000000002c000000c2b032000000000000000000000000000000cc0000000000000034031, 0xb00000ac0034000000000030000000000000c8000000000000000002f00000000000000003300000002ec40, 0xc00000d00000000000000032000000bc0000000000000000000000b80000000000cf1000b40, 0x3000000000000000000000003402f000c8000000000000002e00000000000002d00000002cc6b000033000000, 0xbc0000000000000032d00000000000b40000b00000000000000000031000000000000000cc0000000, 0x2e00000002d02cc80000000034000000000000000000000000c40000000000000000000000033000c00000000, 0x32000000000000000000d00000000000031000000000000000000000000030000000cc000000000002f000000, 0x34c40000000000000000000000c00000000000000000bf3000000000b80000b40000000000000, 0xd0000000003000000000000002f00000002e02d000cc0000000000000000000000000000000000c80000000, 0xbc0000b80000000000000000000000033000000000000000000000000000000032000000000000000000000000031, 0xcc0000000000000000000000000000c80000000000000000000000c40000000000000000c00034000, 0x3200000000000000000003100000000000003000000002f02e000000d00000000000000000000, 0xc40000000000c00000bc0000000000000000000000000034000000000000000000000000000000033000000, 0xd00000000000000000000000000000cc0000000000000000000000c80000000, 0x3400000000000000000000000003300000000000000000003200000000000003100000003002f000000000000, 0xcc0000000000000000c80000000000c40000c00000000000000000000000000000000000000000000000000000000, 0xd00000000000000000000, 0x34000000000000000000033000000000000032000000031030000, 0xd00000000000000000cc0000000000c80000c40000000000000000000000000000000000000000000000000, 0x0, 0x34000000000000033000000032031, 0xd00000000000cc0000c80000000000000000000000000000000000000000000000000, 0x0, 0x34000000033032000, 0xd00000cc0000000000000000000000000000000000000000000000000000000, 0x0, 0x34033000000000000, 0xd00000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x34000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Nat := #[0x80808080808080808080988f98969e97a39ba5a5a3a4ada8b1b2, 0x80808080808080808080978f97969d96a29ba5a5a2a4ada8b1b2, 0x80808080808080808080978f97969d97a29ba4a5a2a5aea8b1b2, 0x80808080808080808080978e97959d97a29ca5a6a2a5aea8b1b2, 0x80808080808080808080978e97959d97a29ba4a5a2a4ada8b1b2, 0x80808080808080808080978f97959e96a29ca5a5a2a4ada8b1b2, 0x80808080808080808080978e96959d96a19ba5a5a2a4ada8b1b2, 0x80808080808080808080968e96959c95a09ba4a4a2a4ada8b1b2, 0x80808080808080808080968e96959d94a09aa4a5a2a4ada8b1b2, 0x80808080808080808080968e96949d94a09ba5a5a3a4ada8b1b2, 0x80808080808080808080968e96949c95a09aa5a4a2a4ada8b1b2, 0x80808080808080808080978f96959b96a09ca5a5a3a5aea8b1b2, 0x80808080808080808080958e95949c95a09ba4a5a2a4ada8b1b2, 0x80808080808080808080968d96959c96a19aa4a4a2a4ada8b1b2, 0x80808080808080808080968e96949c95a19ba5a5a3a4ada8b1b2, 0x80808080808080808080968e96959c95a09aa4a5a2a4ada8b1b2, 0x80808080808080808080978f97959d95a19ba5a5a2a4ada8b1b2, 0x80808080808080808080968e95959d94a19ba5a5a3a5aea8b1b2, 0x80808080808080808080968e97959e96a29ba4a5a2a4ada8b1b2, 0x80808080808080808080968e96959d95a19ba5a4a3a4ada8b1b2, 0x80808080808080808080968e96959e95a29ca5a6a3a5aea8b1b2, 0x80808080808080808080968e96959d96a19ca5a6a3a5aea8b1b2, 0x80808080808080808080968e97949c94a19ba5a5a2a5aea8b1b2, 0x80808080808080808080968e96949c94a09ba4a5a3a4ada8b1b2, 0x80808080808080808080968e96959c95a19ca5a5a2a5ada8b1b2, 0x80808080808080808080968f96949d95a19ca6a6a3a5aea9b1b2]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Nat := #[0x80808080808080808080808080808080808080807f7e7e7d7d80, 0x8080808080808080808080808080808080808080807f7f7e807d, 0x7f7f807f80808080808080808080808080808080807f7e807e7d, 0x7f7f7f807f808080808080808080808080808080807f807e7d7d, 0x808080808080808080808080808080808080808080807e7e7d7d, 0x807f808080808080808080808080808080808080807f7f7e7d7d, 0x808080808080808080808080808080808080808080807f7e7e7d, 0x808080808080808080808080808080808080808080807f7f7f7e, 0x808080808080808080808080808080808080808080807f7f7e7d, 0x8080808080808080808080808080808080808080807f7f7f7e7d, 0x808080808080808080808080808080808080808080807f7f7e7e, 0x7f7f7f7f808080808080808080808080808080807f7f7f7e7e7e, 0x7f80808080808080808080808080808080808080807f7f7f7e7d, 0x8080808080808080808080808080808080808080807e7e7e7d7d, 0x7f7f80808080808080808080808080808080808080807f7e7d7d, 0x8080808080808080808080808080808080808080807f7f7f7e7d, 0x807f8080808080808080808080808080808080807f7f7e7e7d7c, 0x7f7f7f7f7f808080808080808080808080808080807f7f7f7d7d, 0x7f808080808080808080808080808080808080807f7f7e7e7c7c, 0x807f7f8080808080808080808080808080808080807f7e7e7e7d, 0x7f7f7f7f7f808080808080808080808080808080807f7e7e7d7d, 0x7f7f7f7f80808080808080808080808080808080807f7e7e7e7d, 0x7f7f7f807f808080808080808080808080808080807f7f7e7d7d, 0x7f80808080808080808080808080808080808080807f7f7f7e7d, 0x7f807f7f80808080808080808080808080808080807f7e7e7e7d, 0x807f7f7f7f7f808080808080808080808080808080807f7e7e7d]
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==52-1) || H2PoolDual.rowBoundHalf 52 a table m u v
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked0 : every 2 (fun k => good (0+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked2 : every 2 (fun k => good (2+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked4 : every 2 (fun k => good (4+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked6 : every 2 (fun k => good (6+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked8 : every 2 (fun k => good (8+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked10 : every 2 (fun k => good (10+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked12 : every 2 (fun k => good (12+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked14 : every 2 (fun k => good (14+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked16 : every 2 (fun k => good (16+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked18 : every 2 (fun k => good (18+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked20 : every 2 (fun k => good (20+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked22 : every 2 (fun k => good (22+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked24 : every 2 (fun k => good (24+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 26) : good a.val=true := by
  by_cases h0 : a.val < 2
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h2 : a.val < 4
  · have step := List.all_eq_true.mp checked2 (a.val-2) (List.mem_range.mpr (by omega))
    simpa only [show 2+(a.val-2)=a.val by omega] using step
  by_cases h4 : a.val < 6
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h6 : a.val < 8
  · have step := List.all_eq_true.mp checked6 (a.val-6) (List.mem_range.mpr (by omega))
    simpa only [show 6+(a.val-6)=a.val by omega] using step
  by_cases h8 : a.val < 10
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h10 : a.val < 12
  · have step := List.all_eq_true.mp checked10 (a.val-10) (List.mem_range.mpr (by omega))
    simpa only [show 10+(a.val-10)=a.val by omega] using step
  by_cases h12 : a.val < 14
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h14 : a.val < 16
  · have step := List.all_eq_true.mp checked14 (a.val-14) (List.mem_range.mpr (by omega))
    simpa only [show 14+(a.val-14)=a.val by omega] using step
  by_cases h16 : a.val < 18
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h18 : a.val < 20
  · have step := List.all_eq_true.mp checked18 (a.val-18) (List.mem_range.mpr (by omega))
    simpa only [show 18+(a.val-18)=a.val by omega] using step
  by_cases h20 : a.val < 22
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h22 : a.val < 24
  · have step := List.all_eq_true.mp checked22 (a.val-22) (List.mem_range.mpr (by omega))
    simpa only [show 22+(a.val-22)=a.val by omega] using step
  by_cases h24 : a.val < 26
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 52)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 52, ∃ s : Finset (Fin 52), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=52) (by decide) 36 (by decide) 437 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (H2PoolDual.rowBound_of_half (n:=52) (m:=m) (table:=table) (u:=u) (v:=v)
      (fun a ha => by have step := all_rows a; simpa [good,ha] using step))
    (at_allowed (n:=52) (f:=fun a => H2PoolDual.surplus 52 a 437 u v) (by decide +kernel)) p turn
end H2Pooled52
end

noncomputable section
namespace H2Pooled54
open H2MidPackFast H2MidCondFast H2PoolDual
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x4152dab48c, 0x5c61298e62, 0x1f335c35b5e, 0x18c863cc270, 0x7de5af777ac, 0xfa85a463d28, 0x1fbee779af32, 0x3ef7b9adfbde, 0x77d767adbef4, 0xfff66856a7bc, 0x1ffffddd7fdee, 0x3ffdff77b7b7e, 0x7ffffffefffde, 0xfffffeffdfefe, 0x1ffffffff7d7fe, 0x3ffffffffffffe]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def owners : Array Nat := #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x9c0000027000000000000000000000000000000000000000000000000000000000000, 0x280000000000000000000000000000000000000000009c0000000000000000000000000000000, 0x27000000000000000000000000000000000000000000000a00000000000000028027000000000000, 0x28000000029000000000000000000000a000000290009c0000a40000029028a40, 0xa40000a8000000000000002a000000000000a80000000000000000000000a400000000000000009c0000029, 0xac0000000000000000a00000ac000002b00000002a0000000000000000000000280290000000000000009c0000000, 0xae700000000000000000000002b000000000000000000000ac00000000009c0000000000029000000, 0xb0000002b02a000000000000000000000000a40000000028000000a8002c00000000000002b00000002c029, 0x9c002c000000000028b6b00000000002d000b00000000000000000b40000ac0000027000000000000, 0x2ab8000002d02e000000b8002e00000002b02cb40000000000000000a8000002d000000000b00000000000000, 0x2eb40000000000a00000000000bab000029000a8000000002e0000009c0000000000b80000b40000ac0000000, 0xb00000b80000beb000b4000000000002f00000002e000000bc002c00000002f000a4000000002a02f000000000000, 0xbc0030000000027000c00000b8003002f000c00000000000ac0000000000bc002e02d000000000000000000000029, 0xb40000ac0030000000bc0000b80000029000c0000000000000000002f03000000000002e02b000000000000, 0x28000000a80000c40000b80000027000bf100002d000b00000c40000000000000000000000c40000c3102ac40, 0x32c40000a2d000c80000000032000000cb1032000000000000000000ac002e029000000030b4000002f000031, 0xac0000000000000032000000bc002cc4000002702ec80000000000000000000000031000000000a6f000c80030000, 0xbc002e000000ceb000c80000000000033000c00000c4000000003200000003300002d000cc0000033000cf1030000, 0xcc0000d0000002d034c00000d00034bb3000c80000c40000000000000000cc002c000000000032000000033000b71, 0x34000000a00000000000cc000002b000000000c80000000034000000bf302a000000d00000b00000031034029, 0xb00028d00000bf5000000000000000d40000cc0034035000000000d40000035000d71000d00000033000c2f032a40, 0xd80036b80000035000c80000d0000002f000cf1000d40000000000b4000000003403500000003200000003302ed40, 0xd8000000002e000000cc0036d00000ac0000035000d80032000000aad036c40000000034db3000000036a00, 0xcc0030000000000036d40000d0000002b000000000000000d8002a000000035000b69000000036027000c80000031, 0xd80000d00000000000d40000ac002e033000031036c80000000000a40000a00034035000bc0000d80000000000000, 0xd8000002b000000000000030b80000029034000000000036c40000cf5032b4000000000002f000000000000, 0xd80034000000cc0000a4000000002e000000c0000003500000003600000002d000031000d00000000000cb302c000, 0x35000c80000b80000d33000000036000000000000b40000000000000000000000d4000002f000000, 0x36000000000032000000000000d6d000cc003400000000002c000000000000dab000bf102a029, 0xb80000000000000000000000b40000c80030000000d80000000000af3000ab5000d0000002f000000000c40, 0xd8000003500000000000002c000000c2b032000000000000000000000000000000cc0036000000000034d71, 0xb00000ac0034000000000036d40000000000c8000000000000000002f00000000000000003300000002ec40, 0xc00000d00000000000000032035000d80000000000000000000000b80000000000cf1000b40, 0x3000000000000000000000003402f000c8000000000000002ed4000000003602d00000002cc6b000033000000, 0xbc0000000000000032d00000000000b40000b00000000000035000031000000000d80000cc0000000, 0xd8002e00000002d02cc80000000034000000000000000000000000c40000000000d40000000000033000c00036000, 0x36000000000000000000d00000000000031000000000000000000000000030035000cc000000000002f000000, 0xd80000000034c40000000000000000000000c00000000000000000bf3000d40000b80000b40000000000000, 0x36d0000000003000000000000002f00000002e02d000cc0000000000035000000000000000000000c80000000, 0xd80000b80000000000000000000000033000000000000000000000d40000000032000000000000000000000000031, 0xcc0000000000000000000000000000cb5000000000000000000000c40000000000000000c00034000, 0x32000000000000d4000003100000000000003000000002f02e000000d00000000000000036000, 0xc40000035000c00000bc0000000000000000000000000034000000000000000000000000d80000033000000, 0xd00000000000000000000000000000cc0036000000000000000000c80000000, 0x34000000000000000000000000033000000000000000d8003200000000000003100000003002f000000000d40, 0xcc0000000000000000c80000000036c40000c00000000000000000000000000000035000000000000000000000000, 0xd80000000000000000000000000000000000d40000000000000000000000000000d00000000000000000000, 0x35000000000000000000000000034000000000000000000033000000000000032000000031030000, 0xd00000000000000000cc0000000000c80000c40000000000000000000000000000000036000000000000000, 0xd80000000000000000000000000000d40000000000000, 0x36000000000000000000000000035000000000000000000034000000000000033000000032031, 0xd40000000000000000d00000000000cc0000c80000000000000000000000000000000000000000000000000, 0xd80000000000000, 0x36000000000000000000035000000000000034000000033032000, 0xd80000000000000000d40000000000d00000cc0000000000000000000000000000000000000000000000000000000, 0x0, 0x36000000000000035000000034033000000000000, 0xd80000000000d40000d00000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x36000000035034000000000000000000000000000, 0xd80000d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x0, 0x36035000000000000000000000000000000000000000000000000, 0x0, 0xd80000000000000, 0x36000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Nat := #[0x808080808080808080808093929c92a0969fa6a39ca9a8afaeadb4, 0x808080808080808080808093939c92a0969fa6a29ca9a8afaeadb4, 0x808080808080808080808092939b93a0969fa5a39da9a8afaeadb4, 0x808080808080808080808092919b929f959fa5a29ca9a8afaeadb4, 0x808080808080808080808092939c93a0959fa6a39ca9a8afaeadb4, 0x808080808080808080808093929c93a0969fa6a29ca9a8afaeadb4, 0x808080808080808080808092929a919f959fa4a19ca9a8afaeadb4, 0x808080808080808080808092929b919f959fa4a19ca9a8afaeadb4, 0x808080808080808080808092929b919f959fa4a19ba9a8afaeadb4, 0x808080808080808080808091929b919e959fa4a19ba9a8afaeadb4, 0x808080808080808080808093929c919f959fa5a19ba9a8afaeadb4, 0x808080808080808080808092929b919f959fa4a29ca9a8afaeadb4, 0x808080808080808080808092929b929f949fa4a29ca9a8afaeadb4, 0x808080808080808080808092919b929f959fa5a29ca9a8afaeadb4, 0x808080808080808080808092919b919f959fa5a19ca9a8afaeadb4, 0x808080808080808080808092919a919f959fa4a29ba9a8afaeadb4, 0x808080808080808080808092929a909e959fa4a19ca9a8afaeadb4, 0x808080808080808080808092929a919e959fa5a29ba9a8afaeadb4, 0x808080808080808080808092939b919e959fa5a29ba9a8afaeadb4, 0x808080808080808080808092929b92a0959fa5a39ba9a8afaeadb4, 0x808080808080808080808091919b919f95a0a5a29ca9a9afaeadb4, 0x808080808080808080808092929c919f95a0a5a19ba9a8afaeadb4, 0x808080808080808080808092929b919f959fa5a29ba9a8afaeadb4, 0x808080808080808080808092929a919f959fa5a29ba9a8afaeadb4, 0x808080808080808080808092919b919f959fa5a29ba9a8afaeadb4, 0x808080808080808080808091919b919f959fa4a29ca9a8afaeadb4, 0x808080808080808080808092929b919f959fa5a19ca9a8afaeadb4]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Nat := #[0x808080808080808080808080808080808080808080807f7f7e7d80, 0x808080808080808080808080808080808080808080807f7f7e807c, 0x80807f808080808080808080808080808080808080807f7e807e7d, 0x8080808080808080808080808080808080808080808080807f7e7d, 0x8080808080808080808080808080808080808080807f807e7e7d7c, 0x808080808080808080808080808080808080808080807f7e7e7d7d, 0x8080808080808080808080808080808080808080808080807f7e7e, 0x808080808080808080808080808080808080808080807f7f7f7e7e, 0x80808080808080808080808080808080808080808080807f7f7e7d, 0x808080808080808080808080808080808080808080807f7f7f7e7d, 0x8080808080808080808080808080808080808080807f7f7f7e7d7d, 0x808080808080808080808080808080808080808080807f7f7e7d7d, 0x80808080808080808080808080808080808080808080807e7e7d7d, 0x808080808080808080808080808080808080808080807f7f7e7d7d, 0x808080808080808080808080808080808080808080807f7f7e7d7c, 0x808080808080808080808080808080808080808080807f7f7e7e7d, 0x80808080808080808080808080808080808080808080807f7f7e7d, 0x808080808080808080808080808080808080808080807f7f7e7e7d, 0x8080808080808080808080808080808080808080807f7f7e7e7e7d, 0x80808080808080808080808080808080808080807f807e7e7e7c7c, 0x807f7f808080808080808080808080808080808080807f7f7e7d7d, 0x808080808080808080808080808080808080808080807f7f7e7e7c, 0x808080808080808080808080808080808080808080807f7f7f7d7d, 0x808080808080808080808080808080808080808080807f7f7e7e7d, 0x808080808080808080808080808080808080808080807f7e7e7d7c, 0x808080808080808080808080808080808080808080807f7f7e7e7d, 0x808080808080808080808080808080808080808080807f7f7f7e7d]
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==54-1) || H2PoolDual.rowBoundHalf 54 a table m u v
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked0 : every 2 (fun k => good (0+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked2 : every 2 (fun k => good (2+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked4 : every 2 (fun k => good (4+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked6 : every 2 (fun k => good (6+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked8 : every 2 (fun k => good (8+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked10 : every 2 (fun k => good (10+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked12 : every 2 (fun k => good (12+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked14 : every 2 (fun k => good (14+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked16 : every 2 (fun k => good (16+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked18 : every 2 (fun k => good (18+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked20 : every 2 (fun k => good (20+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked22 : every 2 (fun k => good (22+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked24 : every 2 (fun k => good (24+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked26 : every 1 (fun k => good (26+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 27) : good a.val=true := by
  by_cases h0 : a.val < 2
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h2 : a.val < 4
  · have step := List.all_eq_true.mp checked2 (a.val-2) (List.mem_range.mpr (by omega))
    simpa only [show 2+(a.val-2)=a.val by omega] using step
  by_cases h4 : a.val < 6
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h6 : a.val < 8
  · have step := List.all_eq_true.mp checked6 (a.val-6) (List.mem_range.mpr (by omega))
    simpa only [show 6+(a.val-6)=a.val by omega] using step
  by_cases h8 : a.val < 10
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h10 : a.val < 12
  · have step := List.all_eq_true.mp checked10 (a.val-10) (List.mem_range.mpr (by omega))
    simpa only [show 10+(a.val-10)=a.val by omega] using step
  by_cases h12 : a.val < 14
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h14 : a.val < 16
  · have step := List.all_eq_true.mp checked14 (a.val-14) (List.mem_range.mpr (by omega))
    simpa only [show 14+(a.val-14)=a.val by omega] using step
  by_cases h16 : a.val < 18
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h18 : a.val < 20
  · have step := List.all_eq_true.mp checked18 (a.val-18) (List.mem_range.mpr (by omega))
    simpa only [show 18+(a.val-18)=a.val by omega] using step
  by_cases h20 : a.val < 22
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h22 : a.val < 24
  · have step := List.all_eq_true.mp checked22 (a.val-22) (List.mem_range.mpr (by omega))
    simpa only [show 22+(a.val-22)=a.val by omega] using step
  by_cases h24 : a.val < 26
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h26 : a.val < 27
  · have step := List.all_eq_true.mp checked26 (a.val-26) (List.mem_range.mpr (by omega))
    simpa only [show 26+(a.val-26)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 54)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 54, ∃ s : Finset (Fin 54), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=54) (by decide) 38 (by decide) 443 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (H2PoolDual.rowBound_of_half (n:=54) (m:=m) (table:=table) (u:=u) (v:=v)
      (fun a ha => by have step := all_rows a; simpa [good,ha] using step))
    (at_allowed (n:=54) (f:=fun a => H2PoolDual.surplus 54 a 443 u v) (by decide +kernel)) p turn
end H2Pooled54
end

noncomputable section
namespace H2Bridge

open Finset

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

end H2Bridge
end

noncomputable section
namespace H2SwapTailCore
open Finset

/-- The strong row-exchange property on a specified board. -/
abbrev Swap {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧
    (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
    4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card

/-- A surplus over the row-exchange trials gives four new colors on this board. -/
theorem of_average {n : ℕ} (σ : Equiv.Perm (Fin n))
    (trials : ∃ x : Fin n, ∃ s : Finset (Fin n),
      (∀ y ∈ s, H2LongRows.legal x y) ∧
      3 * s.card < ∑ y ∈ s, (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card) :
    Swap σ := by
  classical
  obtain ⟨x, s, legal, more⟩ := trials
  have hit : ∃ y ∈ s, 4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
    by_contra! fail
    have bounded := sum_le_sum (s := s) (g := fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [sum_const, smul_eq_mul] at bounded
    omega
  obtain ⟨y, hy, gain⟩ := hit
  exact ⟨x, y, (legal y hy).1, (legal y hy).2, gain⟩


end H2SwapTailCore
end

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro n par lo hi σ turn
  obtain ⟨t, ht⟩ := par
  interval_cases n
  · exact H2SwapTailCore.of_average σ (H2Pooled48.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled50.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled52.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled54.trials σ turn)
  · omega
