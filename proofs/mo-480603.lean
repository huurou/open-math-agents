import OMAStatements.S_mo_480603

open OMA.S_mo_480603

namespace P480603

theorem red_iff {x y : ℕ → ℕ} : Red x y ↔
    Nat.RecursiveIn {fun n => Part.some (y n)} (fun n => Part.some (x n)) := by
  unfold Red TuringReducible
  exact RecursiveIn.iff_nat

theorem red_refl (x : ℕ → ℕ) : Red x x := TuringReducible.refl _

theorem red_trans {x y z : ℕ → ℕ} (h1 : Red x y) (h2 : Red y z) : Red x z :=
  TuringReducible.trans h1 h2

theorem red_join {x y z : ℕ → ℕ} (h1 : Red x z) (h2 : Red y z) : Red (join x y) z := by
  rw [red_iff] at h1 h2 ⊢
  refine (h1.pair h2).of_eq fun n => ?_
  simp [join, Seq.seq]

theorem red_row (s : ℕ → ℕ) (i : ℕ) : Red (row s i) s := by
  rw [red_iff]
  have h1 : Nat.Partrec (fun n => Part.some (Nat.pair i n)) :=
    Nat.Partrec.of_primrec ((Nat.Primrec.const i).pair Nat.Primrec.id)
  have h2 : Nat.RecursiveIn {fun n => Part.some (s n)} (fun n => Part.some (s n)) :=
    .oracle _ rfl
  refine (h2.comp h1.recursiveIn).of_eq fun n => ?_
  simp [row]

/-! Countably many reals are computable from a given one -/

def stage (g : ℕ →. ℕ) : ℕ → Set (ℕ →. ℕ)
  | 0 => {(fun _ => 0 : ℕ →. ℕ), (Nat.succ : ℕ →. ℕ), (fun n => (Nat.unpair n).1 : ℕ →. ℕ),
      (fun n => (Nat.unpair n).2 : ℕ →. ℕ), g}
  | k + 1 => stage g k ∪
      (Set.image2 (fun f h : ℕ →. ℕ => (fun n => Nat.pair <$> f n <*> h n : ℕ →. ℕ))
        (stage g k) (stage g k) ∪
      (Set.image2 (fun f h : ℕ →. ℕ => (fun n => h n >>= f : ℕ →. ℕ)) (stage g k) (stage g k) ∪
      (Set.image2 (fun f h : ℕ →. ℕ => (fun p =>
          let (a, n) := Nat.unpair p
          n.rec (f a) fun y IH => do
            let i ← IH
            h (Nat.pair a (Nat.pair y i)) : ℕ →. ℕ)) (stage g k) (stage g k) ∪
      (fun f : ℕ →. ℕ => (fun a =>
          Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n) : ℕ →. ℕ)) '' stage g k)))

theorem stage_countable (g : ℕ →. ℕ) (k : ℕ) : (stage g k).Countable := by
  induction k with
  | zero =>
    exact ((((Set.countable_singleton g).insert _).insert _).insert _).insert _
  | succ k ih =>
    exact ih.union ((ih.image2 ih _).union ((ih.image2 ih _).union
      ((ih.image2 ih _).union (ih.image _))))

theorem stage_mono (g : ℕ →. ℕ) : Monotone (stage g) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem mem_stage {g f : ℕ →. ℕ} (h : Nat.RecursiveIn {g} f) : ∃ k, f ∈ stage g k := by
  induction h with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ => exact ⟨0, Or.inr (Or.inl rfl)⟩
  | left => exact ⟨0, Or.inr (Or.inr (Or.inl rfl))⟩
  | right => exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | oracle f hf =>
    rw [Set.mem_singleton_iff] at hf
    exact ⟨0, Or.inr (Or.inr (Or.inr (Or.inr hf)))⟩
  | pair _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨max a b + 1, Or.inr (Or.inl ⟨_, stage_mono g (le_max_left a b) ha, _,
      stage_mono g (le_max_right a b) hb, rfl⟩)⟩
  | comp _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨max a b + 1, Or.inr (Or.inr (Or.inl ⟨_, stage_mono g (le_max_left a b) ha, _,
      stage_mono g (le_max_right a b) hb, rfl⟩))⟩
  | prec _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨max a b + 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, stage_mono g (le_max_left a b) ha, _,
      stage_mono g (le_max_right a b) hb, rfl⟩)))⟩
  | rfind _ h1 =>
    obtain ⟨a, ha⟩ := h1
    exact ⟨a + 1, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, ha, rfl⟩)))⟩

theorem countable_below (x : ℕ → ℕ) : {y | Red y x}.Countable := by
  have h1 : (⋃ k, stage (fun n => Part.some (x n)) k).Countable :=
    Set.countable_iUnion fun k => stage_countable _ k
  have hinj : Function.Injective
      (fun y : ℕ → ℕ => (fun n => Part.some (y n) : ℕ →. ℕ)) := by
    intro y z h
    funext n
    exact Part.some_injective (congrFun h n)
  refine (h1.preimage hinj).mono ?_
  intro y hy
  obtain ⟨k, hk⟩ := mem_stage (red_iff.1 hy)
  exact Set.mem_iUnion.2 ⟨k, hk⟩

variable {F : (ℕ → ℕ) → (ℕ → ℕ)}

theorem iter_mono (hF : Increasing F) (r : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) :
    Red (F^[i] r) (F^[j] r) := by
  induction j, hij using Nat.le_induction with
  | base => exact red_refl _
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact red_trans ih (hF _).1

theorem iter_pres (hO : OrderPreserving F) {r r' : ℕ → ℕ} (h : Red r r') (i : ℕ) :
    Red (F^[i] r) (F^[i] r') := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hO _ _ ih

theorem iter_mem (F : (ℕ → ℕ) → (ℕ → ℕ)) (r : ℕ → ℕ) (i : ℕ) : F^[i] r ∈ Limit F r :=
  ⟨i, red_refl _⟩

theorem limit_ideal (hF : Increasing F) (hO : OrderPreserving F) (r : ℕ → ℕ) :
    IsIdeal F (Limit F r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨i, hi⟩ y hy
    exact ⟨i, red_trans hy hi⟩
  · rintro x ⟨i, hi⟩ y ⟨j, hj⟩
    exact ⟨max i j, red_join (red_trans hi (iter_mono hF r (le_max_left i j)))
      (red_trans hj (iter_mono hF r (le_max_right i j)))⟩
  · rintro x ⟨i, hi⟩
    refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact hO _ _ hi

theorem limit_least {r : ℕ → ℕ} {I : Set (ℕ → ℕ)} (hI : IsIdeal F I) (hr : r ∈ I) :
    Limit F r ⊆ I := by
  have h : ∀ i, F^[i] r ∈ I := by
    intro i
    induction i with
    | zero => exact hr
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hI.2.2 _ ih
  rintro y ⟨i, hi⟩
  exact hI.1 _ (h i) y hi

theorem no_top (hF : Increasing F) {r s : ℕ → ℕ} (hs : s ∈ Limit F r) :
    ∃ y ∈ Limit F r, ¬ Red y s := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨F^[i + 1] r, iter_mem F r _, fun h => ?_⟩
  rw [Function.iterate_succ_apply'] at h
  exact (hF _).2 (red_trans h hi)

theorem limit_mono (hO : OrderPreserving F) {r r' : ℕ → ℕ} (h : Red r r') :
    Limit F r ⊆ Limit F r' := by
  rintro y ⟨i, hi⟩
  exact ⟨i, red_trans hi (iter_pres hO h i)⟩

end P480603

open P480603 in
theorem OMA.solution : type_of% @OMA.S_mo_480603.main := by
  intro F hF hO
  refine ⟨fun r => ⟨⟨limit_ideal hF hO r, iter_mem F r 0⟩, fun I => limit_least, ?_,
    fun s => no_top hF, ⟨iter_mem F r, ?_⟩, ?_⟩, fun r r' => limit_mono hO, ?_, ?_, ?_⟩
  · have h : Limit F r = ⋃ i, {y | Red y (F^[i] r)} := by
      ext y
      simp [Limit]
    rw [h]
    exact Set.countable_iUnion fun i => countable_below _
  · rintro ⟨s, hs, h⟩
    obtain ⟨y, ⟨i, hi⟩, hy⟩ := no_top hF hs
    refine hy (red_trans hi ?_)
    rw [← h i]
    exact red_row s i
  · rintro t - hrt ⟨s, hs, h0, h⟩
    have h1 : ∀ i, row s i = F^[i] t := by
      intro i
      induction i with
      | zero => exact h0
      | succ i ih => rw [Function.iterate_succ_apply', ← ih, h]
    obtain ⟨y, ⟨i, hi⟩, hy⟩ := no_top hF hs
    refine hy (red_trans hi (red_trans (iter_pres hO hrt i) ?_))
    rw [← h1 i]
    exact red_row s i
  · intro r r' h h'
    exact Set.Subset.antisymm (limit_mono hO h) (limit_mono hO h')
  · intro r r' i h h'
    refine Set.Subset.antisymm ?_ (limit_mono hO h)
    exact limit_least (limit_ideal hF hO r) ((limit_ideal hF hO r).1 _ (iter_mem F r i) _ h')
  · intro G hG z hz r hr
    have h : ∀ i, Red (G^[i] r) (F^[i] r) := by
      intro i
      induction i with
      | zero => exact red_refl _
      | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact red_trans (hz _ (red_trans hr (iter_mono hG r (Nat.zero_le i)))) (hO _ _ ih)
    rintro y ⟨i, hi⟩
    exact ⟨i, red_trans hi (h i)⟩
