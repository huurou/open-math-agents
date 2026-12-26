import OMAStatements.S_kagey_060_sign_patterns_fibonacci
import Mathlib

/-!
Proof. Write `s₀` for the sign of the first two terms of `x :: y :: r`. A word of a subsequence
either uses both `x` and `y` as its first two terms, and then it is `s₀` followed by a word of
`y :: r` (or the single letter `s₀`), or its second term lies in `r`, and then it is one letter
followed by a word of `r` (or a single letter). A word with first letter `s₀` and tail a word of
`r` is also `s₀` followed by a word of `y :: r`. So the words of `x :: y :: r` lie in
`{[s₀], [!s₀]} ∪ s₀ · words (y :: r) ∪ (!s₀) · words r`, which gives
`a(x :: y :: r) ≤ 2 + a(y :: r) + a(r)` and, by induction, `a(l) + 2 ≤ F_{n+2}`.
For the matching lower bound take a list whose every term is an extreme of the terms after it,
alternately the minimum and the maximum, for example `-n, n-1, -(n-2), ...`. Then each of the
four pieces above is realized, the pieces are disjoint, and the count is exactly `F_{n+2} - 2`.
-/

namespace OMA.kagey060_proof

open OMA.S_kagey_060_sign_patterns_fibonacci

theorem sw_cons2 (x y : ℝ) (r : List ℝ) :
    signWord (x :: y :: r) = decide (x < y) :: signWord (y :: r) := by
  first
  | rfl
  | simp [signWord]
  | rw [signWord]

theorem sw_single (x : ℝ) : signWord [x] = [] := by
  first
  | rfl
  | simp [signWord]
  | rw [signWord]

theorem cons_inj' (b : Bool) : Function.Injective (List.cons b) :=
  fun _ _ h => (List.cons.inj h).2

theorem words_finite (l : List ℝ) : (words l).Finite := by
  apply (l.sublists.map signWord).finite_toSet.subset
  rintro w ⟨s, hs, -, rfl⟩
  exact List.mem_map.2 ⟨s, List.mem_sublists.2 hs, rfl⟩

theorem words_short (l : List ℝ) (hl : l.length ≤ 1) : words l = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨s, hs, hlen, -⟩
  have := hs.length_le
  omega

theorem nil_not_mem_words (l : List ℝ) : ([] : List Bool) ∉ words l := by
  rintro ⟨s, -, hlen, hw⟩
  rcases s with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [sw_cons2] at hw
    exact List.cons_ne_nil _ _ hw

theorem words_mono {l₁ l₂ : List ℝ} (h : l₁.Sublist l₂) : words l₁ ⊆ words l₂ := by
  rintro w ⟨s, hs, hlen, rfl⟩
  exact ⟨s, hs.trans h, hlen, rfl⟩

/-- The set containing the words of `x :: y :: r`, where `s₀` is the sign of `x, y`. -/
def Cover (s₀ : Bool) (y : ℝ) (r : List ℝ) : Set (List Bool) :=
  ({[s₀], [!s₀]} : Set (List Bool)) ∪ (List.cons s₀ '' words (y :: r)) ∪
    (List.cons (!s₀) '' words r)

theorem cover_finite (s₀ : Bool) (y : ℝ) (r : List ℝ) : (Cover s₀ y r).Finite := by
  unfold Cover
  refine ((Set.Finite.insert _ (Set.finite_singleton _)).union ?_).union ?_
  · exact (words_finite _).image _
  · exact (words_finite _).image _

theorem cover_ncard (s₀ : Bool) (y : ℝ) (r : List ℝ) :
    (Cover s₀ y r).ncard ≤ 2 + (words (y :: r)).ncard + (words r).ncard := by
  unfold Cover
  have h1 : (({[s₀], [!s₀]} : Set (List Bool))).ncard ≤ 2 := by
    have := Set.ncard_insert_le ([s₀] : List Bool) ({[!s₀]} : Set (List Bool))
    rw [Set.ncard_singleton] at this
    omega
  have h2 : (List.cons s₀ '' words (y :: r)).ncard = (words (y :: r)).ncard :=
    Set.ncard_image_of_injective _ (cons_inj' s₀)
  have h3 : (List.cons (!s₀) '' words r).ncard = (words r).ncard :=
    Set.ncard_image_of_injective _ (cons_inj' (!s₀))
  have h4 := Set.ncard_union_le
    (({[s₀], [!s₀]} : Set (List Bool)) ∪ (List.cons s₀ '' words (y :: r)))
    (List.cons (!s₀) '' words r)
  have h5 := Set.ncard_union_le ({[s₀], [!s₀]} : Set (List Bool))
    (List.cons s₀ '' words (y :: r))
  omega

theorem pair_mem (s₀ d : Bool) (y : ℝ) (r : List ℝ) : [d] ∈ Cover s₀ y r := by
  unfold Cover
  apply Set.mem_union_left
  apply Set.mem_union_left
  cases d <;> cases s₀ <;> simp

theorem key (s₀ : Bool) (y : ℝ) (r : List ℝ) (d : Bool) (b : ℝ) (t : List ℝ)
    (h : (b :: t).Sublist r) :
    d :: signWord (b :: t) ∈ Cover s₀ y r := by
  cases t with
  | nil =>
    rw [sw_single]
    exact pair_mem s₀ d y r
  | cons c t' =>
    have hv : signWord (b :: c :: t') ∈ words r := ⟨b :: c :: t', h, by simp, rfl⟩
    have hd : d = s₀ ∨ d = !s₀ := by
      cases d <;> cases s₀ <;> simp
    unfold Cover
    rcases hd with hd | hd
    · apply Set.mem_union_left
      apply Set.mem_union_right
      exact ⟨_, words_mono (List.sublist_cons_self y r) hv, by rw [hd]⟩
    · apply Set.mem_union_right
      exact ⟨_, hv, by rw [hd]⟩

theorem words_subset_cover (x y : ℝ) (r : List ℝ) :
    words (x :: y :: r) ⊆ Cover (decide (x < y)) y r := by
  rintro w ⟨s, hs, hlen, rfl⟩
  rcases s with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · simp at hlen
  rw [sw_cons2]
  rcases List.sublist_cons_iff.1 hs with h1 | ⟨q, hq, h1⟩
  · -- `x` is not used
    have h2 : (b :: t).Sublist r := by
      rcases List.sublist_cons_iff.1 h1 with h3 | ⟨q', hq', h3⟩
      · exact (List.sublist_cons_self a (b :: t)).trans h3
      · have hq'' := (List.cons.inj hq').2
        rw [← hq''] at h3
        exact h3
    exact key _ y r _ b t h2
  · have ha := (List.cons.inj hq).1
    have hq' := (List.cons.inj hq).2
    rw [← hq'] at h1
    rcases List.sublist_cons_iff.1 h1 with h3 | ⟨q', hq'', h3⟩
    · exact key _ y r _ b t h3
    · have hb := (List.cons.inj hq'').1
      have ht := (List.cons.inj hq'').2
      rw [← ht] at h3
      rw [ha, hb]
      cases t with
      | nil =>
        rw [sw_single]
        exact pair_mem _ _ y r
      | cons c t' =>
        unfold Cover
        apply Set.mem_union_left
        apply Set.mem_union_right
        exact ⟨signWord (y :: c :: t'),
          ⟨y :: c :: t', List.cons_sublist_cons.2 h3, by simp, rfl⟩, rfl⟩

theorem words_pair (x y : ℝ) : words [x, y] ⊆ {[decide (x < y)]} := by
  rintro w ⟨s, hs, hlen, rfl⟩
  have hle := hs.length_le
  have heq : s = [x, y] := hs.eq_of_length (by simp at hle ⊢; omega)
  subst heq
  rw [sw_cons2, sw_single]
  exact Set.mem_singleton _

theorem fib3 : Nat.fib (0 + 3) = 2 := by
  first
  | rfl
  | decide
  | norm_num

theorem fib4 : Nat.fib (1 + 3) = 3 := by
  first
  | rfl
  | decide
  | norm_num

theorem fib_step (L : ℕ) : Nat.fib (L + 2 + 3) = Nat.fib (L + 3) + Nat.fib (L + 1 + 3) := by
  rw [show L + 2 + 3 = L + 3 + 2 by omega, Nat.fib_add_two (n := L + 3),
    show L + 3 + 1 = L + 1 + 3 by omega]

theorem upper : ∀ n : ℕ, ∀ l : List ℝ, l.length = n + 1 →
    (words l).ncard + 2 ≤ Nat.fib (n + 3) := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih l hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  · simp at hl
  · obtain rfl : n = 0 := by simp at hl; omega
    have h0 : (words [x]).ncard = 0 := by simp [words_short [x] (by simp)]
    have := fib3
    omega
  · obtain rfl : n = 1 := by simp at hl; omega
    have := Set.ncard_le_ncard (words_pair x y) (Set.finite_singleton _)
    rw [Set.ncard_singleton] at this
    have := fib4
    omega
  · obtain rfl : n = r.length + 2 := by simp at hl; omega
    have hc := Set.ncard_le_ncard (words_subset_cover x y (z :: r)) (cover_finite _ y (z :: r))
    have hc2 := cover_ncard (decide (x < y)) y (z :: r)
    have i1 := ih (r.length + 1) (by omega) (y :: z :: r) (by simp)
    have i2 := ih r.length (by omega) (z :: r) (by simp)
    rw [fib_step]
    omega

/-- Every term is on the side `s` of all later terms, and the sides alternate. -/
def Good : Bool → List ℝ → Prop
  | _, [] => True
  | s, x :: l => (∀ y ∈ l, decide (x < y) = s) ∧ Good (!s) l

theorem lower_incl (s : Bool) (x y z : ℝ) (r' : List ℝ)
    (hx : ∀ w ∈ y :: z :: r', decide (x < w) = s)
    (hy : ∀ w ∈ z :: r', decide (y < w) = !s) :
    (List.cons s '' insert [] (words (y :: z :: r'))) ∪
      (List.cons (!s) '' insert [] (words (z :: r'))) ⊆ words (x :: y :: z :: r') := by
  rintro w (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
  · rcases hu with hu | ⟨t, ht, hlen, rfl⟩
    · subst hu
      refine ⟨[x, y], ?_, by simp, ?_⟩
      · exact List.cons_sublist_cons.2 (List.cons_sublist_cons.2 (List.nil_sublist _))
      · rw [sw_cons2, sw_single, hx y (by simp)]
    · rcases t with _ | ⟨a, t'⟩
      · simp at hlen
      refine ⟨x :: a :: t', List.cons_sublist_cons.2 ht, by simp, ?_⟩
      rw [sw_cons2, hx a (ht.subset (by simp))]
  · rcases hu with hu | ⟨t, ht, hlen, rfl⟩
    · subst hu
      refine ⟨[y, z], ?_, by simp, ?_⟩
      · exact (List.cons_sublist_cons.2 (List.cons_sublist_cons.2 (List.nil_sublist _))).cons x
      · rw [sw_cons2, sw_single, hy z (by simp)]
    · rcases t with _ | ⟨a, t'⟩
      · simp at hlen
      refine ⟨y :: a :: t', (List.cons_sublist_cons.2 ht).cons x, by simp, ?_⟩
      rw [sw_cons2, hy a (ht.subset (by simp))]

theorem lower_ncard (s : Bool) (l₁ l₂ : List ℝ) :
    ((List.cons s '' insert [] (words l₁)) ∪
      (List.cons (!s) '' insert [] (words l₂))).ncard =
      ((words l₁).ncard + 1) + ((words l₂).ncard + 1) := by
  have hd : Disjoint (List.cons s '' insert [] (words l₁))
      (List.cons (!s) '' insert [] (words l₂)) := by
    rw [Set.disjoint_left]
    rintro w ⟨u, -, rfl⟩ ⟨v, -, hv⟩
    have h1 := (List.cons.inj hv).1
    cases s <;> simp at h1
  rw [Set.ncard_union_eq hd (((words_finite _).insert _).image _)
    (((words_finite _).insert _).image _)]
  rw [Set.ncard_image_of_injective _ (cons_inj' s),
    Set.ncard_image_of_injective _ (cons_inj' (!s)),
    Set.ncard_insert_of_notMem (nil_not_mem_words _) (words_finite _),
    Set.ncard_insert_of_notMem (nil_not_mem_words _) (words_finite _)]

theorem lower : ∀ n : ℕ, ∀ (s : Bool) (l : List ℝ), Good s l → l.length = n + 1 →
    Nat.fib (n + 3) ≤ (words l).ncard + 2 := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih s l hg hl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  · simp at hl
  · obtain rfl : n = 0 := by simp at hl; omega
    have := fib3
    omega
  · obtain rfl : n = 1 := by simp at hl; omega
    have hm : [decide (x < y)] ∈ words [x, y] := ⟨[x, y], List.Sublist.refl _, by simp,
      by rw [sw_cons2, sw_single]⟩
    have hpos : 0 < (words [x, y]).ncard :=
      (Set.ncard_pos (words_finite _)).2 ⟨_, hm⟩
    have := fib4
    omega
  · obtain rfl : n = r.length + 2 := by simp at hl; omega
    have hg1 : (∀ w ∈ y :: z :: r, decide (x < w) = s) ∧ Good (!s) (y :: z :: r) := hg
    have hg2 : (∀ w ∈ z :: r, decide (y < w) = !s) ∧ Good (!!s) (z :: r) := hg1.2
    have i1 := ih (r.length + 1) (by omega) (!s) (y :: z :: r) hg1.2 (by simp)
    have i2 := ih r.length (by omega) (!!s) (z :: r) hg2.2 (by simp)
    have hsub := lower_incl s x y z r hg1.1 hg2.1
    have hc := Set.ncard_le_ncard hsub (words_finite _)
    rw [lower_ncard] at hc
    rw [fib_step]
    omega

/-- An alternating list `-n, n - 1, -(n - 2), ...` (or its negative, according to `s`). -/
noncomputable def U : Bool → ℕ → List ℝ
  | _, 0 => []
  | true, n + 1 => (-((n : ℝ) + 1)) :: U false n
  | false, n + 1 => ((n : ℝ) + 1) :: U true n

theorem U_length : ∀ (n : ℕ) (s : Bool), (U s n).length = n := by
  intro n
  induction n with
  | zero => intro s; cases s <;> simp [U]
  | succ n ih => intro s; cases s <;> simp [U, ih]

theorem U_bound : ∀ (n : ℕ) (s : Bool), ∀ y ∈ U s n, -(n : ℝ) ≤ y ∧ y ≤ n := by
  intro n
  induction n with
  | zero => intro s y hy; cases s <;> simp [U] at hy
  | succ n ih =>
    intro s y hy
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have key : ∀ (h : ℝ) (t : List ℝ), (-((n : ℝ) + 1) ≤ h ∧ h ≤ (n : ℝ) + 1) →
        (∀ y ∈ t, -(n : ℝ) ≤ y ∧ y ≤ n) → y ∈ h :: t →
        -((n + 1 : ℕ) : ℝ) ≤ y ∧ y ≤ ((n + 1 : ℕ) : ℝ) := by
      intro h t hh ht hy'
      push_cast
      rcases List.mem_cons.1 hy' with hy'' | hy''
      · rw [hy'']
        exact hh
      · have := ht y hy''
        constructor <;> linarith [this.1, this.2]
    cases s
    · have hy2 : y ∈ ((n : ℝ) + 1) :: U true n := hy
      exact key ((n : ℝ) + 1) (U true n) ⟨by linarith, le_refl _⟩ (ih true) hy2
    · have hy2 : y ∈ (-((n : ℝ) + 1)) :: U false n := hy
      exact key (-((n : ℝ) + 1)) (U false n) ⟨le_refl _, by linarith⟩ (ih false) hy2

theorem U_good : ∀ (n : ℕ) (s : Bool), Good s (U s n) := by
  intro n
  induction n with
  | zero => intro s; cases s <;> exact trivial
  | succ n ih =>
    intro s
    cases s
    · show (∀ y ∈ U true n, decide ((n : ℝ) + 1 < y) = false) ∧ Good true (U true n)
      refine ⟨fun y hy => ?_, ih true⟩
      have hb := U_bound n true y hy
      exact decide_eq_false (not_lt.2 (by linarith [hb.2]))
    · show (∀ y ∈ U false n, decide (-((n : ℝ) + 1) < y) = true) ∧ Good false (U false n)
      refine ⟨fun y hy => ?_, ih false⟩
      have hb := U_bound n false y hy
      exact decide_eq_true (by linarith [hb.1])

theorem U_nodup : ∀ (n : ℕ) (s : Bool), (U s n).Nodup := by
  intro n
  induction n with
  | zero => intro s; cases s <;> simp [U]
  | succ n ih =>
    intro s
    cases s
    · show (((n : ℝ) + 1) :: U true n).Nodup
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ih true⟩
      have hb := U_bound n true _ hmem
      linarith [hb.2]
    · show ((-((n : ℝ) + 1)) :: U false n).Nodup
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, ih false⟩
      have hb := U_bound n false _ hmem
      linarith [hb.1]

theorem solve : ∀ n : ℕ, 2 ≤ n →
    IsGreatest {k : ℕ | ∃ l : List ℝ, l.length = n ∧ l.Nodup ∧ (words l).ncard = k}
      (Nat.fib (n + 2) - 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : m + 1 + 2 = m + 3 := by omega
  rw [e]
  refine ⟨⟨U true (m + 1), U_length _ _, U_nodup _ _, ?_⟩, ?_⟩
  · have h1 := upper m (U true (m + 1)) (U_length _ _)
    have h2 := lower m true (U true (m + 1)) (U_good _ _) (U_length _ _)
    omega
  · rintro k ⟨l, hl, -, rfl⟩
    have h1 := upper m l hl
    omega

end OMA.kagey060_proof

theorem OMA.solution : type_of% @OMA.S_kagey_060_sign_patterns_fibonacci.main :=
  OMA.kagey060_proof.solve
