import OMAStatements.S_oeis_a188788_gf
import Mathlib
-- ID: oeis-a188788-gf
-- UTC: 2026-12-23T05:02:01Z
-- SHA: fbd75dffc1ccd6141fbec524fc274162057f2ea7
-- Model: GPT-6

-- A word of four signed axes determines all displacements from the starting cell.
open OMA.S_oeis_a188788_gf PowerSeries
open Finset
abbrev D := Fin 4 × Bool
abbrev W := D × D × D × D
def step (d : D) (j : Fin 4) : ℤ := if j = d.1 then (if d.2 then 1 else -1) else 0
def p (w : W) (i : Fin 5) (j : Fin 4) : ℤ :=
  let a := step w.1 j
  let b := a + step w.2.1 j
  let c := b + step w.2.2.1 j
  let d := c + step w.2.2.2 j
  ![0,a,b,c,d] i
def lo (w : W) (j : Fin 4) : ℤ :=
  min 0 (min (p w 1 j) (min (p w 2 j) (min (p w 3 j) (p w 4 j))))
def hi (w : W) (j : Fin 4) : ℤ :=
  max 0 (max (p w 1 j) (max (p w 2 j) (max (p w 3 j) (p w 4 j))))
def width (w : W) (j : Fin 4) := (hi w j - lo w j).toNat
def good (w : W) := ∀ i k, p w i = p w k → i = k
instance (w : W) : Decidable (good w) := by unfold good; infer_instance
def key (w : W) : List ℕ :=
  if good w then List.insertionSort (· ≤ ·) [width w 0,width w 1,width w 2,width w 3] else []
def dirs : List D := [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true),(3,false),(3,true)]
def block (a b : D) := List.insertionSort (· ≤ ·) (dirs.flatMap fun c => dirs.map fun d => key (a,b,c,d))
def straight : List (List ℕ) :=
  List.replicate 15 [] ++ [[0,0,0,4]] ++ List.replicate 6 [0,0,1,2] ++
    List.replicate 12 [0,0,1,3] ++ List.replicate 6 [0,0,2,2] ++ List.replicate 24 [0,1,1,2]
def turn : List (List ℕ) :=
  List.replicate 16 [] ++ List.replicate 4 [0,0,1,2] ++ List.replicate 2 [0,0,1,3] ++
    List.replicate 2 [0,0,2,2] ++ List.replicate 12 [0,1,1,1] ++
    List.replicate 20 [0,1,1,2] ++ List.replicate 8 [1,1,1,1]
def dir (w : W) : Fin 4 → D := ![w.1,w.2.1,w.2.2.1,w.2.2.2]
abbrev Walk (n : ℕ) := {u : Fin 5 → Fin 4 → Fin n // Function.Injective u ∧
  ∀ i : Fin 4, GridAdj (u i.castSucc) (u i.succ)}
set_option maxHeartbeats 0 in
set_option maxRecDepth 2048 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188788_gf.main := by
  have swap (x y : ℤ) : (x-y).natAbs = (y-x).natAbs := by omega
  have ds (w : W) (i : Fin 4) (j : Fin 4) :
      p w i.succ j = p w i.castSucc j + step (dir w i) j := by
    fin_cases i <;> simp [p, dir, Fin.succ]
  have unitD : ∀ d : D, ∑ j, (step d j).natAbs = 1 := by decide +kernel
  have injD : ∀ d e : D, (∀ j, step d j = step e j) → d = e := by decide +kernel
  have getD (f : Fin 4 → ℤ) (h : ∑ j, (f j).natAbs = 1) : ∃ d, ∀ j, f j = step d j := by
    rw [Fin.sum_univ_four] at h
    have H : ∃ i, (f i).natAbs = 1 := by
      by_contra! hh
      have := hh 0
      have := hh 1
      have := hh 2
      have := hh 3
      omega
    obtain ⟨i,hi⟩ := H
    have hz (j : Fin 4) (hne : j ≠ i) : f j = 0 := by
      have le := Finset.sum_le_sum_of_subset (f := fun k => (f k).natAbs) (Finset.subset_univ ({j,i} : Finset (Fin 4)))
      rw [Finset.sum_pair hne, Fin.sum_univ_four] at le
      omega
    rcases Int.natAbs_eq_iff.mp hi with hi|hi
    · refine ⟨(i,true), fun j => ?_⟩
      by_cases hj : j = i <;> simp [step, hj, hi, hz]
    · refine ⟨(i,false), fun j => ?_⟩
      by_cases hj : j = i <;> simp [step, hj, hi, hz]
  have count (n : ℕ) : a n = ∑ w : W, if good w then ∏ j, (n - width w j) else 0 := by
    let T := (w : {w : W // good w}) × ((j : Fin 4) → Fin (n - width w.val j))
    let point (x : T) (i : Fin 5) (j : Fin 4) : ℤ :=
      (x.2 j).val - lo x.1.val j + p x.1.val i j
    have bounds (w : W) (j : Fin 4) (z : ℤ) :
        (∀ i, 0 ≤ z + p w i j ∧ z + p w i j < (n : ℤ)) ↔
          0 ≤ z + lo w j ∧ z + lo w j < (↑(n - width w j) : ℤ) := by
      simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
      change (0 ≤ z + 0 ∧ z + 0 < (n : ℤ)) ∧
        (0 ≤ z + p w 1 j ∧ z + p w 1 j < (n : ℤ)) ∧
        (0 ≤ z + p w 2 j ∧ z + p w 2 j < (n : ℤ)) ∧
        (0 ≤ z + p w 3 j ∧ z + p w 3 j < (n : ℤ)) ∧
        (0 ≤ z + p w 4 j ∧ z + p w 4 j < (n : ℤ)) ↔ _
      have hl : lo w j ≤ 0 := min_le_left _ _
      have hh : 0 ≤ hi w j := le_max_left _ _
      trans -z ≤ lo w j ∧ hi w j < (n : ℤ) - z
      · simp only [lo, hi, le_min_iff, max_lt_iff]
        omega
      · unfold width
        omega
    have bd (x : T) (i : Fin 5) (j : Fin 4) :
        0 ≤ point x i j ∧ point x i j < (n : ℤ) := by
      apply (bounds x.1.val j ((x.2 j).val - lo x.1.val j)).mpr _ i
      have := (x.2 j).isLt
      omega
    let cell (x : T) (i : Fin 5) (j : Fin 4) : Fin n :=
      ⟨(point x i j).toNat, by have := bd x i j; omega⟩
    have cv (x : T) (i : Fin 5) (j : Fin 4) :
        ((cell x i j).val : ℤ) = point x i j := Int.toNat_of_nonneg (bd x i j).1
    have diff (x : T) (i : Fin 4) (j : Fin 4) :
        point x i.succ j - point x i.castSucc j = step (dir x.1.val i) j := by
      unfold point
      rw [ds]
      ring
    let build (x : T) : Walk n := ⟨cell x, by
      constructor
      · intro i k h
        apply x.1.property i k
        funext j
        have eq := congrArg (fun u : Fin 4 → Fin n => ((u j).val : ℤ)) h
        change ((cell x i j).val : ℤ) = (cell x k j).val at eq
        rw [cv, cv] at eq
        exact add_left_cancel eq
      · intro i
        unfold GridAdj
        rw [← unitD (dir x.1.val i)]
        apply Finset.sum_congr rfl
        intro j _
        rw [cv, cv, ← diff, swap]⟩
    have one : Function.Injective build := by
      intro x y he
      have ep (i j) : point x i j = point y i j := by
        rw [← cv, ← cv]
        exact congrArg (fun w : Walk n => ((w.val i j).val : ℤ)) he
      have de (i : Fin 4) : dir x.1.val i = dir y.1.val i := by
        apply injD
        intro j
        rw [← diff, ← diff, ep, ep]
      have we : x.1 = y.1 := by
        apply Subtype.ext
        exact Prod.ext (de 0) (Prod.ext (de 1) (Prod.ext (de 2) (de 3)))
      obtain ⟨u,s⟩ := x
      obtain ⟨v,t⟩ := y
      change u = v at we
      subst v
      suffices s = t by rw [this]
      funext j
      apply Fin.ext
      have e := ep 0 j
      simp only [point] at e
      omega
    have onto : Function.Surjective build := by
      rintro ⟨u,hu,adj⟩
      have ex (i : Fin 4) : ∃ d, ∀ j, (u i.succ j).val - ((u i.castSucc j).val : ℤ) = step d j := by
        apply getD (fun j => (u i.succ j).val - ((u i.castSucc j).val : ℤ))
        simpa only [GridAdj, swap] using adj i
      choose d hd using ex
      let w : W := (d 0,d 1,d 2,d 3)
      have dw (i : Fin 4) : dir w i = d i := by fin_cases i <;> rfl
      have up (i : Fin 5) (j : Fin 4) :
          ((u i j).val : ℤ) = (u 0 j).val + p w i j := by
        induction i using Fin.induction with
        | zero => change _ = _ + (0 : ℤ); simp
        | succ i ih => rw [ds, dw, ← hd]; omega
      have gw : good w := by
        intro i k he
        apply hu
        funext j
        apply Fin.ext
        have h1 := up i j
        have h2 := up k j
        rw [he] at h1
        omega
      have fit (j) := (bounds w j (u 0 j).val).mp (by
        intro i
        rw [← up]
        exact ⟨by omega, by omega⟩)
      let t := fun j => (⟨((u 0 j).val + lo w j).toNat, by
        have := fit j
        omega⟩ : Fin (n - width w j))
      let x : T := ⟨⟨w,gw⟩,t⟩
      refine ⟨x, Subtype.ext ?_⟩
      funext i j
      apply Fin.ext
      change (cell x i j).val = (u i j).val
      suffices ((cell x i j).val : ℤ) = (u i j).val by omega
      rw [cv, up]
      change (↑(((u 0 j).val + lo w j).toNat) : ℤ) - lo w j + p w i j = _
      rw [Int.toNat_of_nonneg (fit j).1]
      ring
    change Nat.card (Walk n) = _
    rw [← Nat.card_congr (Equiv.ofBijective build ⟨one,onto⟩)]
    unfold T
    rw [Nat.card_sigma]
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro w hw
      simp at hw
      simp [hw]
    · intro w
      simp [w.property]
  -- Signed coordinate permutations preserve widths up to permutation.
  let wt (n : ℕ) (w : W) := if good w then ∏ j, (n - width w j) else 0
  let pair (n : ℕ) (a b : D) := ∑ c : D, ∑ d : D, wt n (a,b,c,d)
  have symmP (n : ℕ) (a b : D) (e : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) :
      pair n a b = pair n (e a.1, xor (s a.1) a.2) (e b.1, xor (s b.1) b.2) := by
    let E : Equiv.Perm D :=
      { toFun := fun d => (e d.1, xor (s d.1) d.2)
        invFun := fun d => (e.symm d.1, xor (s (e.symm d.1)) d.2)
        left_inv := by intro d; simp
        right_inv := by intro d; simp }
    have st (d : D) (j : Fin 4) : step (E d) (e j) = if s j then - step d j else step d j := by
      by_cases hj : j = d.1
      · subst j; cases hs : s d.1 <;> cases hd : d.2 <;> simp [step,E,hs,hd]
      · simp [step,E,hj]
    unfold pair
    apply Fintype.sum_equiv E
    intro c
    apply Fintype.sum_equiv E
    intro d
    let w : W := (a,b,c,d)
    let v : W := (E a,E b,E c,E d)
    change wt n w = wt n v
    have pe (i : Fin 5) (j : Fin 4) : p v i (e j) = if s j then -p w i j else p w i j := by
      fin_cases i <;> cases hs : s j <;> simp [p,w,v,st,hs] <;> ring
    have ge : good w ↔ good v := by
      constructor
      · intro h i k eq
        apply h i k
        funext j
        have := congrFun eq (e j)
        rw [pe,pe] at this
        split at this <;> omega
      · intro h i k eq
        apply h i k
        funext j
        obtain ⟨l,rfl⟩ := e.surjective j
        rw [pe,pe,eq]
    unfold wt
    by_cases hw : good w
    · rw [if_pos hw, if_pos (ge.mp hw)]
      apply Fintype.prod_equiv e
      intro j
      unfold width hi lo
      simp only [pe]
      have aux (a b c d : ℤ) :
          max 0 (max (-a) (max (-b) (max (-c) (-d)))) -
            min 0 (min (-a) (min (-b) (min (-c) (-d)))) =
          max 0 (max a (max b (max c d))) - min 0 (min a (min b (min c d))) := by
        have mn (x y : ℤ) : max (-x) (-y) = -min x y := by omega
        have mx (x y : ℤ) : min (-x) (-y) = -max x y := by omega
        simp only [mn, mx]
        omega
      cases hs : s j
      · simp only [Bool.false_eq_true, if_false]
      · simp only [if_true, aux]
    · rw [if_neg hw, if_neg (mt ge.mpr hw)]
  have normalize (n : ℕ) (a b : D) : pair n a b =
      if a = b then pair n (0,false) (0,false) else
        if a.1 = b.1 then pair n (0,false) (0,true) else pair n (0,false) (1,false) := by
    let e := Equiv.swap a.1 0
    have ea : e a.1 = 0 := Equiv.swap_apply_left _ _
    by_cases h : a = b
    · subst b
      simpa [ea] using symmP n a a e (fun _ => a.2)
    rw [if_neg h]
    by_cases k : a.1 = b.1
    · have h2 : xor a.2 b.2 = true := by
        have hn : a.2 ≠ b.2 := fun hh => h (Prod.ext k hh)
        exact (by decide : ∀ x y : Bool, x ≠ y → xor x y = true) _ _ hn
      have eb : e b.1 = 0 := by rw [← k,ea]
      rw [if_pos k]
      simpa only [ea,eb,h2,Bool.xor_self] using symmP n a b e (fun _ => a.2)
    · rw [if_neg k]
      have ne : (0 : Fin 4) ≠ e b.1 := by rw [← ea]; exact e.injective.ne k
      let g := e.trans (Equiv.swap (e b.1) 1)
      have ga : g a.1 = 0 := by
        simp only [g, Equiv.trans_apply, ea]
        exact Equiv.swap_apply_of_ne_of_ne ne (by decide)
      have gb : g b.1 = 1 := Equiv.swap_apply_left _ _
      simpa [ga,gb,Ne.symm k] using symmP n a b g (fun j => if j = a.1 then a.2 else b.2)
  -- Straight, reverse, and perpendicular prefixes exhaust the possibilities.
  have sumD (f : D → ℕ) : ∑ d, f d = (dirs.map f).sum := by
    have eq : dirs.toFinset = univ := by
      ext ⟨i,b⟩
      fin_cases i <;> cases b <;> decide
    rw [← eq, List.sum_toFinset f (by decide +kernel : dirs.Nodup)]
  have sumB (a b : D) (f : List ℕ → ℕ) :
      ∑ c : D, ∑ d : D, f (key (a,b,c,d)) = ((block a b).map f).sum := by
    unfold block
    rw [((List.perm_insertionSort _ _).map f).sum_eq, List.map_flatMap, sumD]
    simp only [sumD, List.map_map, Function.comp_def]
    have flat (l : List D) (g : D → List ℕ) :
        (l.flatMap g).sum = (l.map (fun x => (g x).sum)).sum := by
      induction l with
      | nil => rfl
      | cons x l ih => simp [ih]
    rw [flat]
  let val (n : ℕ) (l : List ℕ) := if l = [] then 0 else (l.map (fun k => n-k)).prod
  have auxVal (n : ℕ) (x y z t : ℕ) :
      val n (List.insertionSort (· ≤ ·) [x,y,z,t]) = (n-x)*(n-y)*(n-z)*(n-t) := by
    have h := List.perm_insertionSort (· ≤ ·) [x,y,z,t]
    have hn : List.insertionSort (· ≤ ·) [x,y,z,t] ≠ [] := by
      intro he
      have hh := h.length_eq
      rw [he] at hh
      exact (by decide : (0 : ℕ) ≠ 4) hh
    unfold val
    rw [if_neg hn, (h.map _).prod_eq]
    simp [mul_assoc]
  have vk (n : ℕ) (w : W) :
      (if good w then ∏ j, (n - width w j) else 0) = val n (key w) := by
    unfold key
    rw [apply_ite (val n)]
    simp only [auxVal, Fin.prod_univ_four]
    rfl
  have outer (x y : ℕ) :
      (∑ a : D, ∑ b : D, if a = b then x else if a.1 = b.1 then 0 else y) = 8*x + 48*y := by
    simp [sumD, dirs]
    ring
  have b1 : block (0,false) (0,false) = straight := by decide +kernel
  have b2 : block (0,false) (0,true) = List.replicate 64 [] := by decide +kernel
  have b3 : block (0,false) (1,false) = turn := by decide +kernel
  have formula (n : ℕ) : a n =
      8*n^3*(n-4) + 240*n^2*(n-1)*(n-2) + 192*n^2*(n-1)*(n-3) +
      144*n^2*(n-2)^2 + 576*n*(n-1)^3 + 1152*n*(n-1)^2*(n-2) + 384*(n-1)^4 := by
    rw [count]
    have toBlock (a b : D) : pair n a b = ((block a b).map (val n)).sum := by
      unfold pair wt
      simp only [vk]
      exact sumB a b (val n)
    have back : pair n (0,false) (0,true) = 0 := by
      rw [toBlock, b2]
      simp [val]
    have hb (a b : D) : pair n a b = if a = b then pair n (0,false) (0,false)
        else if a.1 = b.1 then 0 else pair n (0,false) (1,false) := by
      rw [normalize n a b, back]
    change (∑ w : W, wt n w) = _
    simp only [Fintype.sum_prod_type (α₁ := D) (α₂ := D × D × D),
      Fintype.sum_prod_type (α₁ := D) (α₂ := D × D), Fintype.sum_prod_type (α₁ := D) (α₂ := D)]
    change (∑ a : D, ∑ b : D, pair n a b) = _
    have allPairs : (∑ a : D, ∑ b : D, pair n a b) =
        8 * pair n (0,false) (0,false) + 48 * pair n (0,false) (1,false) := by
      refine Eq.trans ?_ (outer _ _)
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => hb a b
    rw [allPairs]
    rw [toBlock, toBlock, b1, b3]
    simp only [straight, turn, List.map_append, List.map_replicate, List.sum_append,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    simp [val]
    ring
  have recu (n : ℕ) (hn : 9 ≤ n) :
      (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
    have pol (m : ℕ) (hm : 4 ≤ m) : (a m : ℤ) =
        8*(m:ℤ)^3*(m-4) + 240*(m:ℤ)^2*(m-1)*(m-2) + 192*(m:ℤ)^2*(m-1)*(m-3) +
          144*(m:ℤ)^2*(m-2)^2 + 576*(m:ℤ)*(m-1)^3 + 1152*(m:ℤ)*(m-1)^2*(m-2) + 384*((m:ℤ)-1)^4 := by
      rw [formula]
      push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m),
        Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_sub hm]
      rfl
    simp (disch := omega) only [pol, Nat.cast_sub, Nat.cast_ofNat]
    ring
  refine ⟨?_, recu⟩
  let F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ))
  have lhs : F * (1 - X)^5 = F - (5:ℕ) • (F * X^1) + (10:ℕ) • (F * X^2) -
      (10:ℕ) • (F * X^3) + (5:ℕ) • (F * X^4) - F * X^5 := by
    simp only [nsmul_eq_mul]; push_cast; ring
  have rhs : (8 : PowerSeries ℚ) * X ^ 2 * (192 + 3966 * X + 4506 * X ^ 2 - 877 * X ^ 3 +
        305 * X ^ 4 + 23 * X ^ 5 - 27 * X ^ 6) =
      (1536:ℕ) • X^2 + (31728:ℕ) • X^3 + (36048:ℕ) • X^4 - (7016:ℕ) • X^5 +
        (2440:ℕ) • X^6 + (184:ℕ) • X^7 - (216:ℕ) • X^8 := by
    simp only [nsmul_eq_mul]; push_cast; ring
  change F * _ = _
  rw [lhs, rhs]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases hn : 9 ≤ n
  · have eq : (a n : ℚ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) -
        5 * a (n - 4) + a (n - 5) := by exact_mod_cast recu n hn
    simp (disch := omega) only [if_pos, if_neg]
    push_cast
    rw [eq]
    ring
  · have h : n ≤ 8 := by omega
    interval_cases n <;> norm_num [formula]
