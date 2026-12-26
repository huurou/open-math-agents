import OMAStatements.S_mo_393967

open OMA.S_mo_393967 ZFSet Ordinal Function

universe u

namespace OMA.P393967

/-! ### Syntax -/

/-- All variables of the formula are smaller than this number. -/
def bound : Fml → ℕ
  | .mem i j => max i j + 1
  | .eq i j => max i j + 1
  | .neg φ => bound φ
  | .and φ ψ => max (bound φ) (bound ψ)
  | .all i φ => max (i + 1) (bound φ)

def imp (φ ψ : Fml) : Fml := .neg (.and φ (.neg ψ))
def iff (φ ψ : Fml) : Fml := .and (imp φ ψ) (imp ψ φ)
def ex (i : ℕ) (φ : Fml) : Fml := .neg (.all i (.neg φ))

/-- The relativization of a formula to the value of the variable `m`. -/
def rel (m : ℕ) : Fml → Fml
  | .mem i j => .mem i j
  | .eq i j => .eq i j
  | .neg φ => .neg (rel m φ)
  | .and φ ψ => .and (rel m φ) (rel m ψ)
  | .all i φ => .all i (imp (.mem i m) (rel m φ))

section sat
variable (M : ZFSet.{u}) (v : ℕ → ZFSet.{u})

@[simp] lemma sat_mem (i j) : Sat M v (.mem i j) ↔ v i ∈ v j := by simp [Sat]
@[simp] lemma sat_eq (i j) : Sat M v (.eq i j) ↔ v i = v j := by simp [Sat]
@[simp] lemma sat_neg (φ) : Sat M v (.neg φ) ↔ ¬ Sat M v φ := by simp [Sat]
@[simp] lemma sat_and (φ ψ) : Sat M v (.and φ ψ) ↔ Sat M v φ ∧ Sat M v ψ := by simp [Sat]
@[simp] lemma sat_all (i φ) : Sat M v (.all i φ) ↔ ∀ a ∈ M, Sat M (update v i a) φ := by simp [Sat]
@[simp] lemma sat_imp (φ ψ) : Sat M v (imp φ ψ) ↔ (Sat M v φ → Sat M v ψ) := by simp [imp]
@[simp] lemma sat_iff (φ ψ) : Sat M v (iff φ ψ) ↔ (Sat M v φ ↔ Sat M v ψ) := by
  simp only [iff, sat_and, sat_imp]; exact iff_iff_implies_and_implies.symm
@[simp] lemma sat_ex (i φ) : Sat M v (ex i φ) ↔ ∃ a ∈ M, Sat M (update v i a) φ := by simp [ex]

end sat

lemma sat_congr (M : ZFSet.{u}) (φ : Fml) : ∀ v w : ℕ → ZFSet.{u}, (∀ i < bound φ, v i = w i) →
    (Sat M v φ ↔ Sat M w φ) := by
  induction φ with
  | mem i j =>
    intro v w h
    simp only [bound] at h
    simp only [sat_mem]
    rw [h i (by omega), h j (by omega)]
  | eq i j =>
    intro v w h
    simp only [bound] at h
    simp only [sat_eq]
    rw [h i (by omega), h j (by omega)]
  | neg φ ih =>
    intro v w h
    simp only [sat_neg]
    rw [ih v w h]
  | and φ ψ ih1 ih2 =>
    intro v w h
    simp only [bound] at h
    simp only [sat_and]
    rw [ih1 v w fun i hi => h i (by omega), ih2 v w fun i hi => h i (by omega)]
  | all i φ ih =>
    intro v w h
    simp only [bound] at h
    simp only [sat_all]
    refine forall₂_congr fun a _ => ih _ _ fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, h j (by omega)]

lemma sat_rel (M : ZFSet.{u}) (m : ℕ) (φ : Fml) : ∀ v : ℕ → ZFSet.{u}, bound φ ≤ m → v m ⊆ M →
    (Sat M v (rel m φ) ↔ Sat (v m) v φ) := by
  induction φ with
  | mem i j => intros; simp [rel]
  | eq i j => intros; simp [rel]
  | neg φ ih =>
    intro v h hM
    simp only [rel, sat_neg]
    rw [ih v h hM]
  | and φ ψ ih1 ih2 =>
    intro v h hM
    simp only [bound] at h
    simp only [rel, sat_and]
    rw [ih1 v (by omega) hM, ih2 v (by omega) hM]
  | all i φ ih =>
    intro v h hM
    simp only [bound] at h
    have hmi : m ≠ i := by omega
    have hu : ∀ a, update v i a m = v m := fun a => by simp [hmi]
    simp only [rel, sat_all, sat_imp, sat_mem, update_self, hu]
    constructor
    · intro H a ha
      have := (ih (update v i a) (by omega) (by rw [hu]; exact hM)).1 (H a (hM ha) ha)
      rwa [hu] at this
    · intro H a _ ha
      refine (ih (update v i a) (by omega) (by rw [hu]; exact hM)).2 ?_
      rw [hu]
      exact H a ha

/-! ### Levels of the cumulative hierarchy -/

/-- `y` is a level of the hierarchy, as seen in `M`: there is a set `h` of earlier levels such that
the elements of `y` are the subsets of the elements of `h`. -/
def LevM (M y : ZFSet.{u}) : Prop :=
  ∃ h ∈ M, (∀ x ∈ M, x ∈ h → ∀ z ∈ M, (z ∈ x ↔ ∃ r ∈ M, (r ∈ h ∧ r ∈ x) ∧ ∀ s ∈ M, s ∈ z → s ∈ r)) ∧
    ∀ z ∈ M, (z ∈ y ↔ ∃ r ∈ M, r ∈ h ∧ ∀ s ∈ M, s ∈ z → s ∈ r)

/-- The formula for `LevM`, for the variable `i`, with bound variables `k, …, k + 4`. -/
def lev (k i : ℕ) : Fml :=
  ex k (.and
    (.all (k+1) (imp (.mem (k+1) k) (.all (k+2) (iff (.mem (k+2) (k+1))
      (ex (k+3) (.and (.and (.mem (k+3) k) (.mem (k+3) (k+1)))
        (.all (k+4) (imp (.mem (k+4) (k+2)) (.mem (k+4) (k+3))))))))))
    (.all (k+2) (iff (.mem (k+2) i)
      (ex (k+3) (.and (.mem (k+3) k)
        (.all (k+4) (imp (.mem (k+4) (k+2)) (.mem (k+4) (k+3)))))))))

lemma sat_lev (M : ZFSet.{u}) (v : ℕ → ZFSet.{u}) (k i : ℕ) (hi : i < k) :
    Sat M v (lev k i) ↔ LevM M (v i) := by
  have h0 : i ≠ k := by omega
  have h1 : i ≠ k + 1 := by omega
  have h2 : i ≠ k + 2 := by omega
  have h3 : i ≠ k + 3 := by omega
  have h4 : i ≠ k + 4 := by omega
  simp [lev, LevM, update_apply, h0, h1, h2, h3, h4]

lemma sub_of {θ : Ordinal.{u}} {z r : ZFSet.{u}} (hz : z ∈ V_ θ)
    (h : ∀ s ∈ V_ θ, s ∈ z → s ∈ r) : z ⊆ r :=
  fun s hs => h s ((isTransitive_vonNeumann θ).mem_trans hs hz) hs

lemma mem_of_sub {θ : Ordinal.{u}} {z r : ZFSet.{u}} (hr : r ∈ V_ θ) (h : z ⊆ r) : z ∈ V_ θ :=
  mem_vonNeumann_of_subset h hr

/-- If the elements of `x` are the subsets of members of a family of levels, then `x` is a level. -/
lemma level_step (x : ZFSet.{u}) (P : ZFSet.{u} → Prop) (hP : ∀ r, P r → r = V_ (rank r))
    (h : ∀ z, z ∈ x ↔ ∃ r, P r ∧ z ⊆ r) : x = V_ (rank x) := by
  ext z
  constructor
  · exact fun hz => mem_vonNeumann.2 (rank_lt_of_mem hz)
  · intro hz
    obtain ⟨r0, hr0, hle⟩ := lt_rank_iff.1 (mem_vonNeumann.1 hz)
    obtain ⟨r, hr, hsub⟩ := (h r0).1 hr0
    refine (h z).2 ⟨r, hr, ?_⟩
    rw [hP r hr]
    exact subset_vonNeumann.2 (hle.trans (rank_mono hsub))

lemma levM_level {θ : Ordinal.{u}} {y : ZFSet.{u}} (hy : y ∈ V_ θ) (h : LevM (V_ θ) y) :
    y = V_ (rank y) := by
  obtain ⟨h, hh, h1, h2⟩ := h
  have tr := isTransitive_vonNeumann θ
  have key : ∀ x : ZFSet.{u}, x ∈ h → x = V_ (rank x) := by
    intro x
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      intro hx
      have hxM := tr.mem_trans hx hh
      refine level_step x (fun r => r ∈ h ∧ r ∈ x) (fun r hr => ih r hr.2 hr.1) fun z => ?_
      constructor
      · intro hz
        have hzM := tr.mem_trans hz hxM
        obtain ⟨r, _, hr, hs⟩ := (h1 x hxM hx z hzM).1 hz
        exact ⟨r, hr, sub_of hzM hs⟩
      · rintro ⟨r, hr, hs⟩
        have hrM := tr.mem_trans hr.1 hh
        exact (h1 x hxM hx z (mem_of_sub hrM hs)).2 ⟨r, hrM, hr, fun s _ hsz => hs hsz⟩
  refine level_step y (fun r => r ∈ h) key fun z => ?_
  constructor
  · intro hz
    have hzM := tr.mem_trans hz hy
    obtain ⟨r, _, hr, hs⟩ := (h2 z hzM).1 hz
    exact ⟨r, hr, sub_of hzM hs⟩
  · rintro ⟨r, hr, hs⟩
    have hrM := tr.mem_trans hr hh
    exact (h2 z (mem_of_sub hrM hs)).2 ⟨r, hrM, hr, fun s _ hsz => hs hsz⟩

lemma levM_of_lt {γ θ : Ordinal.{u}} (h : γ < θ) : LevM (V_ θ) (V_ γ) := by
  have hmem : ∀ x, x ∈ ZFSet.sep (fun z => ∃ β < γ, z = V_ β) (V_ γ) ↔ ∃ β < γ, x = V_ β := by
    intro x
    rw [ZFSet.mem_sep]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨β, hβ, rfl⟩ := h
    exact vonNeumann_mem_of_lt hβ
  have hlt : ∀ β < γ, V_ β ∈ V_ θ := fun β hβ => vonNeumann_mem_of_lt (hβ.trans h)
  refine ⟨ZFSet.sep (fun z => ∃ β < γ, z = V_ β) (V_ γ), ?_, ?_, ?_⟩
  · refine mem_vonNeumann.2 (lt_of_le_of_lt ?_ h)
    exact subset_vonNeumann.1 fun x hx => (ZFSet.mem_sep.1 hx).1
  · intro x _ hx z hz
    obtain ⟨β, hβ, rfl⟩ := (hmem x).1 hx
    constructor
    · intro hzβ
      obtain ⟨a, ha, hza⟩ := mem_vonNeumann'.1 hzβ
      exact ⟨V_ a, hlt a (ha.trans hβ), ⟨(hmem _).2 ⟨a, ha.trans hβ, rfl⟩, vonNeumann_mem_of_lt ha⟩,
        fun s _ hs => hza hs⟩
    · rintro ⟨r, _, ⟨_, hr⟩, hs⟩
      exact mem_vonNeumann_of_subset (sub_of hz hs) hr
  · intro z hz
    constructor
    · intro hzγ
      obtain ⟨a, ha, hza⟩ := mem_vonNeumann'.1 hzγ
      exact ⟨V_ a, hlt a ha, (hmem _).2 ⟨a, ha, rfl⟩, fun s _ hs => hza hs⟩
    · rintro ⟨r, _, hr, hs⟩
      obtain ⟨β, hβ, rfl⟩ := (hmem r).1 hr
      exact mem_vonNeumann'.2 ⟨β, hβ, sub_of hz hs⟩

/-! ### The sentence and set reflection -/

lemma empty_mem {θ : Ordinal.{u}} {x : ZFSet.{u}} (h : x ∈ V_ θ) : (∅ : ZFSet.{u}) ∈ V_ θ :=
  mem_vonNeumann_of_subset (ZFSet.empty_subset x) h

lemma asg_update (x y z : ZFSet.{u}) : update (asg x y) 1 z = asg x z := by
  funext n
  by_cases h : n = 1
  · subst h; simp [asg]
  · simp [asg, h]

lemma refl_of_single {l : Ordinal.{u}} (H : SingleRepl l) : SetReflection l := by
  intro χ A hA h
  have hφ : ∀ θ x y, Models θ (.and χ (.all 2 (.neg (.mem 2 1)))) x y ↔
      Models θ χ x ∅ ∧ y = ∅ := by
    intro θ x y
    have h1 : y ∈ V_ θ → ((∀ a ∈ V_ θ, a ∉ y) ↔ y = ∅) := by
      intro hy
      rw [ZFSet.eq_empty]
      exact ⟨fun h a ha => h a ((isTransitive_vonNeumann θ).mem_trans ha hy) ha, fun h a _ => h a⟩
    have h2 : ∀ a, update (asg x y) 2 a 1 = y := fun a => by simp [asg]
    simp only [Models, sat_and, sat_all, sat_neg, sat_mem, update_self, h2]
    constructor
    · rintro ⟨hx, hy, hs, he⟩
      obtain rfl := (h1 hy).1 he
      exact ⟨⟨hx, hy, hs⟩, rfl⟩
    · rintro ⟨⟨hx, hy, hs⟩, rfl⟩
      exact ⟨hx, hy, hs, (h1 hy).2 rfl⟩
  obtain ⟨β, hβ, hB⟩ := H (.and χ (.all 2 (.neg (.mem 2 1)))) A hA (by
    intro x hx
    obtain ⟨α, hα, h'⟩ := h x hx
    refine ⟨α, hα, fun θ h1 h2 => ⟨∅, (hφ _ _ _).2 ⟨h' θ h1 h2, rfl⟩, fun y hy => ?_⟩⟩
    exact ((hφ _ _ _).1 hy).2)
  refine ⟨β, hβ, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hB x hx
  exact ((hφ _ _ _).1 hy).1

lemma single_of_refl {l : Ordinal.{u}} (H : SetReflection l) : SingleRepl l := by
  intro φ A hA h
  have hχ : ∀ θ x, Models θ (ex 1 φ) x ∅ ↔ ∃ y, Models θ φ x y := by
    intro θ x
    simp only [Models, sat_ex, asg_update]
    constructor
    · rintro ⟨hx, _, y, hy, hs⟩
      exact ⟨y, hx, hy, hs⟩
    · rintro ⟨y, hx, hy, hs⟩
      exact ⟨hx, empty_mem hx, y, hy, hs⟩
  obtain ⟨β, hβ, hB⟩ := H (ex 1 φ) A hA (by
    intro x hx
    obtain ⟨α, hα, h'⟩ := h x hx
    exact ⟨α, hα, fun θ h1 h2 => (hχ θ x).2 (h' θ h1 h2).exists⟩)
  exact ⟨β, hβ, fun x hx => (hχ β x).1 (hB x hx)⟩

/-! ### Local replacement -/

lemma local_of_refl {l : Ordinal.{u}} (H : SetReflection l) :
    LocalRepl l := by
  intro ψ A hA h
  obtain ⟨m, hm, hm2⟩ : ∃ m, bound ψ ≤ m ∧ 2 ≤ m := ⟨max (bound ψ) 2, by omega, by omega⟩
  let χ : Fml := ex m (.and (lev (m+1) m) (.and (.mem 0 m) (ex 1 (.and (.mem 1 m) (rel m ψ)))))
  have hχ : ∀ θ x, Models θ χ x ∅ ↔
      x ∈ V_ θ ∧ ∃ γ < θ, ∃ y, Models γ ψ x y := by
    intro θ x
    have e0 : ∀ W, update (asg x ∅) m W 0 = x := fun W => by
      rw [update_of_ne (by omega)]; simp [asg]
    have e1 : ∀ W y, update (update (asg x ∅) m W) 1 y m = W := fun W y => by
      rw [update_of_ne (by omega), update_self]
    have e2 : ∀ W y, W ∈ V_ θ → (Sat (V_ θ) (update (update (asg x ∅) m W) 1 y) (rel m ψ) ↔
        Sat W (asg x y) ψ) := by
      intro W y hW
      rw [sat_rel _ _ _ _ hm (by
        rw [e1]; exact (isTransitive_vonNeumann θ).subset_of_mem hW), e1]
      refine sat_congr _ _ _ _ fun i hi => ?_
      by_cases h1 : i = 1
      · subst h1; simp [asg]
      · rw [update_of_ne h1, update_of_ne (by omega)]
        simp [asg, h1]
    simp only [χ, Models, sat_ex, sat_and, sat_mem, sat_lev _ _ (m+1) m (by omega), update_self, e0,
      e1]
    constructor
    · rintro ⟨hx, _, W, hW, hL, hxW, y, hy, hyW, hs⟩
      refine ⟨hx, rank W, mem_vonNeumann.1 hW, y, ?_⟩
      rw [← levM_level hW hL]
      exact ⟨hxW, hyW, (e2 W y hW).1 hs⟩
    · rintro ⟨hx, γ, hγ, y, hxγ, hyγ, hs⟩
      have hW := vonNeumann_mem_of_lt hγ
      exact ⟨hx, empty_mem hx, V_ γ, hW, levM_of_lt hγ, hxγ, y,
        (isTransitive_vonNeumann θ).mem_trans hyγ hW, hyγ, (e2 _ y hW).2 hs⟩
  obtain ⟨β, hβ, hB⟩ := H χ A hA (by
    intro x hx
    obtain ⟨y, ⟨γ, hγ, hy⟩, _⟩ := h x hx
    refine ⟨γ, hγ, fun θ h1 _ => (hχ θ x).2 ⟨?_, γ, h1, y, hy⟩⟩
    exact vonNeumann_subset_of_le h1.le hy.1)
  have hsub : ∀ y, (∃ x ∈ A, ∃ θ < l, Models θ ψ x y) → y ∈ V_ β := by
    rintro y ⟨x, hx, hy⟩
    obtain ⟨_, γ, hγ, y', hy'⟩ := (hχ β x).1 (hB x hx)
    have : y = y' := (h x hx).unique hy ⟨γ, hγ.trans hβ, hy'⟩
    subst this
    exact vonNeumann_subset_of_le hγ.le hy'.2.1
  refine ⟨ZFSet.sep (fun y => ∃ x ∈ A, ∃ θ < l, Models θ ψ x y) (V_ β), ?_, fun y => ?_⟩
  · refine mem_vonNeumann.2 (lt_of_le_of_lt ?_ hβ)
    exact subset_vonNeumann.1 fun x hx => (ZFSet.mem_sep.1 hx).1
  · rw [ZFSet.mem_sep]
    exact ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩

/-! ### Limit replacement -/

/-- `χ(x)` holds in all levels, below `θ`, that contain `y`. -/
def Good (θ : Ordinal.{u}) (χ : Fml) (x y : ZFSet.{u}) : Prop :=
  ∀ γ < θ, y ∈ V_ γ → Models γ χ x ∅

/-- The formula for `Good`, for the variable `i`. -/
def good (m : ℕ) (χ : Fml) (i : ℕ) : Fml :=
  .all m (imp (.and (lev (m+2) m) (.mem i m)) (.and (.mem 0 m)
    (ex 1 (.and (.all (m+2) (.neg (.mem (m+2) 1))) (rel m χ)))))

lemma sat_good (θ : Ordinal.{u}) (χ : Fml) (m i : ℕ) (hm : bound χ ≤ m) (hm2 : 2 ≤ m) (him : i ≠ m)
    (v : ℕ → ZFSet.{u}) (hv : ∀ j < m, 2 ≤ j → v j = ∅) :
    Sat (V_ θ) v (good m χ i) ↔ Good θ χ (v 0) (v i) := by
  have tr := isTransitive_vonNeumann θ
  have e0 : ∀ W, update v m W 0 = v 0 := fun W => update_of_ne (by omega) _ _
  have ei : ∀ W, update v m W i = v i := fun W => update_of_ne him _ _
  have e1 : ∀ W y, update (update v m W) 1 y m = W := fun W y => by
    rw [update_of_ne (by omega), update_self]
  have e3 : ∀ W y a, update (update (update v m W) 1 y) (m+2) a 1 = y := fun W y a => by
    rw [update_of_ne (by omega), update_self]
  have e2 : ∀ W, W ∈ V_ θ → (Sat (V_ θ) (update (update v m W) 1 ∅) (rel m χ) ↔
      Sat W (asg (v 0) ∅) χ) := by
    intro W hW
    rw [sat_rel _ _ _ _ hm (by rw [e1]; exact tr.subset_of_mem hW), e1]
    refine sat_congr _ _ _ _ fun j hj => ?_
    by_cases h1 : j = 1
    · subst h1; simp [asg]
    · rw [update_of_ne h1, update_of_ne (by omega)]
      by_cases h0 : j = 0
      · subst h0; simp [asg]
      · rw [hv j (by omega) (by omega)]; simp [asg, h0]
  simp only [good, Good, Models, sat_all, sat_imp, sat_ex, sat_and, sat_neg, sat_mem,
    sat_lev _ _ (m+2) m (by omega), update_self, e0, ei, e3]
  constructor
  · intro H γ hγ hy
    have hW := vonNeumann_mem_of_lt hγ
    obtain ⟨hx, y', hy', he, hs⟩ := H _ hW ⟨levM_of_lt hγ, hy⟩
    have : y' = ∅ := by
      rw [ZFSet.eq_empty]
      exact fun a ha => he a (tr.mem_trans ha hy') ha
    subst this
    exact ⟨hx, empty_mem hx, (e2 _ hW).1 hs⟩
  · rintro H W hW ⟨hL, hy⟩
    have hW' := levM_level hW hL
    obtain ⟨hx, he, hs⟩ := H (rank W) (mem_vonNeumann.1 hW) (by rw [← hW']; exact hy)
    rw [← hW'] at hx he hs
    exact ⟨hx, ∅, tr.mem_trans he hW, fun a _ => ZFSet.notMem_empty a, (e2 _ hW).2 hs⟩

lemma refl_of_limit {l : Ordinal.{u}} (hl : Order.IsSuccLimit l) (H : LimitRepl l) :
    SetReflection l := by
  intro χ A hA h
  obtain ⟨m, hm, hm2⟩ : ∃ m, bound χ ≤ m ∧ 2 ≤ m := ⟨max (bound χ) 2, by omega, by omega⟩
  let ψ : Fml := .and (lev m 1) (.and (good m χ 1)
    (.all (m+1) (imp (.mem (m+1) 1) (imp (lev (m+2) (m+1)) (.neg (good m χ (m+1)))))))
  have hψ : ∀ θ x y, Models θ ψ x y ↔ x ∈ V_ θ ∧ ∃ γ < θ, y = V_ γ ∧ Good θ χ x (V_ γ) ∧
      ∀ δ < γ, ¬ Good θ χ x (V_ δ) := by
    intro θ x y
    have tr := isTransitive_vonNeumann θ
    have a0 : asg x y 0 = x := by simp [asg]
    have a1 : asg x y 1 = y := by simp [asg]
    have g1 : Sat (V_ θ) (asg x y) (good m χ 1) ↔ Good θ χ x y := by
      rw [sat_good θ χ m 1 hm hm2 (by omega) _ fun j _ hj => ?_, a0, a1]
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      simp [asg, h0, h1]
    have g2 : ∀ a, Sat (V_ θ) (update (asg x y) (m+1) a) (good m χ (m+1)) ↔ Good θ χ x a := by
      intro a
      rw [sat_good θ χ m (m+1) hm hm2 (by omega) _ fun j hj hj' => ?_, update_self,
        update_of_ne (by omega), a0]
      have h0 : j ≠ 0 := by omega
      have h1 : j ≠ 1 := by omega
      rw [update_of_ne (by omega)]
      simp [asg, h0, h1]
    have e1 : ∀ a, update (asg x y) (m+1) a 1 = y := fun a => by
      rw [update_of_ne (by omega), a1]
    simp only [ψ, Models, sat_all, sat_imp, sat_and, sat_neg, sat_mem,
      sat_lev _ _ m 1 (by omega), sat_lev _ _ (m+2) (m+1) (by omega), update_self, g1, g2, e1, a1]
    constructor
    · rintro ⟨hx, hy, hL, hg, hmin⟩
      have hy' := levM_level hy hL
      refine ⟨hx, rank y, mem_vonNeumann.1 hy, hy', by rw [← hy']; exact hg, fun δ hδ => ?_⟩
      have hδθ := hδ.trans (mem_vonNeumann.1 hy)
      refine hmin _ (vonNeumann_mem_of_lt hδθ) ?_ (levM_of_lt hδθ)
      rw [hy']
      exact vonNeumann_mem_of_lt hδ
    · rintro ⟨hx, γ, hγ, rfl, hg, hmin⟩
      refine ⟨hx, vonNeumann_mem_of_lt hγ, levM_of_lt hγ, hg, fun a ha haγ hL => ?_⟩
      have ha' := levM_level ha hL
      rw [ha']
      exact hmin _ (mem_vonNeumann.1 haγ)
  -- the least ordinal after which `χ(x)` always holds
  have hex : ∀ x ∈ A, ∃ α < l, (∀ θ, α < θ → θ < l → Models θ χ x ∅) ∧
      ∀ δ < α, ∃ θ, δ < θ ∧ θ ≤ α ∧ ¬ Models θ χ x ∅ := by
    intro x hx
    have hne : ∃ α, α < l ∧ ∀ θ, α < θ → θ < l → Models θ χ x ∅ := h x hx
    let S : Set Ordinal.{u} := {α | α < l ∧ ∀ θ, α < θ → θ < l → Models θ χ x ∅}
    have hS : S.Nonempty := hne
    have hmem : sInf S ∈ S := csInf_mem hS
    refine ⟨sInf S, hmem.1, hmem.2, fun δ hδ => ?_⟩
    have hδ' : δ ∉ S := notMem_of_lt_csInf' hδ
    have : ¬ ∀ θ, δ < θ → θ < l → Models θ χ x ∅ := fun hh => hδ' ⟨hδ.trans hmem.1, hh⟩
    push Not at this
    obtain ⟨θ, h1, h2, h3⟩ := this
    exact ⟨θ, h1, not_lt.1 fun hh => h3 (hmem.2 θ hh h2), h3⟩
  have hgraph : ∀ x ∈ A, ∀ α < l, (∀ θ, α < θ → θ < l → Models θ χ x ∅) →
      (∀ δ < α, ∃ θ, δ < θ ∧ θ ≤ α ∧ ¬ Models θ χ x ∅) →
      ∀ y, (∃ α' < l, ∀ θ, α' < θ → θ < l → Models θ ψ x y) ↔ y = V_ α := by
    intro x hx α hα h1 h2 y
    constructor
    · rintro ⟨α', hα', hy⟩
      -- evaluate at a large level
      have ht : max α α' < l := max_lt hα hα'
      have ht1 := hl.succ_lt ht
      obtain ⟨_, γ, hγ, rfl, hg, hmin⟩ := (hψ _ _ _).1
        (hy _ ((le_max_right α α').trans_lt (Order.lt_succ _)) ht1)
      congr 1
      refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
      · refine hmin α hlt fun δ hδ hδ' => ?_
        exact h1 δ (vonNeumann_mem_vonNeumann_iff.1 hδ') (hδ.trans ht1)
      · obtain ⟨θ, h3, h4, h5⟩ := h2 γ hlt
        exact h5 (hg θ ((h4.trans (le_max_left α α')).trans_lt (Order.lt_succ _))
          (vonNeumann_mem_of_lt h3))
    · rintro rfl
      refine ⟨α, hα, fun θ h3 h4 => (hψ _ _ _).2 ⟨(h1 θ h3 h4).1, α, h3, rfl, ?_, ?_⟩⟩
      · intro δ hδ hδ'
        exact h1 δ (vonNeumann_mem_vonNeumann_iff.1 hδ') (hδ.trans h4)
      · intro δ hδ hg
        obtain ⟨θ', h5, h6, h7⟩ := h2 δ hδ
        exact h7 (hg θ' (h6.trans_lt h3) (vonNeumann_mem_of_lt h5))
  obtain ⟨B, hB, hB'⟩ := H ψ A hA (by
    intro x hx
    obtain ⟨α, hα, h1, h2⟩ := hex x hx
    refine ⟨V_ α, (hgraph x hx α hα h1 h2 _).2 rfl, fun y hy => ?_⟩
    exact (hgraph x hx α hα h1 h2 y).1 hy)
  refine ⟨rank B, mem_vonNeumann.1 hB, fun x hx => ?_⟩
  obtain ⟨α, hα, h1, h2⟩ := hex x hx
  refine h1 _ ?_ (mem_vonNeumann.1 hB)
  have := rank_lt_of_mem ((hB' (V_ α)).2 ⟨x, hx, (hgraph x hx α hα h1 h2 _).2 rfl⟩)
  rwa [rank_vonNeumann] at this

/-! ### Inaccessible cardinals -/

lemma limit_of_inaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) : LimitRepl κ.ord := by
  intro ψ A hA h
  choose! F hF hF' using h
  have hFV : ∀ x ∈ A, F x ∈ V_ κ.ord := by
    intro x hx
    obtain ⟨α, hα, h1⟩ := hF x hx
    have hl := Cardinal.isSuccLimit_ord hκ.isRegular.aleph0_le
    have := (h1 _ (Order.lt_succ α) (hl.succ_lt hα)).2.1
    exact vonNeumann_subset_of_le (hl.succ_lt hα).le this
  have hcard : ZFSet.card A < κ := by
    have h1 : A ⊆ V_ (rank A) := subset_vonNeumann_self A
    refine (ZFSet.card_mono h1).trans_lt ?_
    rw [card_vonNeumann, ← hκ.preBeth_ord]
    exact Cardinal.preBeth_strictMono (mem_vonNeumann.1 hA)
  let f : Shrink.{u} A → Ordinal.{u} := fun a => rank (F ((equivShrink A).symm a))
  have hsup : iSup f < κ.ord := by
    refine Ordinal.iSup_lt_of_lt_cof ?_ fun a => ?_
    · rw [hκ.isRegular.cof_ord]
      exact hcard
    · exact mem_vonNeumann.1 (hFV _ ((equivShrink A).symm a).2)
  have hFsup : ∀ x ∈ A, rank (F x) ≤ iSup f := by
    intro x hx
    have := Ordinal.le_iSup f (equivShrink A ⟨x, hx⟩)
    simpa [f] using this
  have hl := Cardinal.isSuccLimit_ord hκ.isRegular.aleph0_le
  refine ⟨ZFSet.sep (fun y => ∃ x ∈ A, y = F x) (V_ (Order.succ (iSup f))), ?_, fun y => ?_⟩
  · refine mem_vonNeumann.2 (lt_of_le_of_lt ?_ (hl.succ_lt hsup))
    exact subset_vonNeumann.1 fun x hx => (ZFSet.mem_sep.1 hx).1
  · rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨x, hx, hF x hx⟩
    · rintro ⟨x, hx, hy⟩
      have : y = F x := hF' x hx y hy
      subst this
      exact ⟨mem_vonNeumann.2 (Order.lt_succ_of_le (hFsup x hx)), x, hx, rfl⟩

end OMA.P393967

open OMA.P393967 in
theorem OMA.solution : type_of% @OMA.S_mo_393967.main := by
  refine ⟨fun l hl _ => ⟨⟨refl_of_single, single_of_refl⟩,
    fun h => local_of_refl (refl_of_single h), fun h => single_of_refl (refl_of_limit hl h)⟩,
    fun κ hκ => ⟨limit_of_inaccessible hκ, ?_⟩⟩
  exact single_of_refl (refl_of_limit (Cardinal.isSuccLimit_ord hκ.isRegular.aleph0_le)
    (limit_of_inaccessible hκ))
