import OMAStatements.S_mo_179366

/-!
# A nonprincipal ultrafilter on the naturals yields an undetermined game

Source: https://mathoverflow.net/questions/179366
Credit: @Kay0k1

Two players alternately play naturals x 0, x 1, x 2, ... The moves cut the naturals into
consecutive blocks with cut points cut x k = x 0 + ... + x k + k. Player I owns the even
blocks. Player I wins iff the union of the even blocks lies in the ultrafilter U.
This game is determined exactly when U is principal.

Scope: a theorem about Gale-Stewart games. It formalizes the obstruction that a forcing
adding a nonprincipal ultrafilter on the naturals cannot preserve determinacy. Forcing and
models of ZF are not formalized.
-/

namespace Mo179366

def cut (x : ℕ → ℕ) (k : ℕ) : ℕ := (∑ i ∈ Finset.range (k + 1), x i) + k

def cnt (c : ℕ → ℕ) (m : ℕ) : ℕ := ((Finset.range (m + 1)).filter (fun k => c k ≤ m)).card

def S (c : ℕ → ℕ) : Set ℕ := {m | Even (cnt c m)}

def moves (c : ℕ → ℕ) (k : ℕ) : ℕ := if k = 0 then c 0 else c k - c (k - 1) - 1

def skip (j : ℕ) (c : ℕ → ℕ) (k : ℕ) : ℕ := if k < j then c k else c (k + 1)

lemma cut_succ (x : ℕ → ℕ) (k : ℕ) : cut x (k + 1) = cut x k + x (k + 1) + 1 := by
  unfold cut
  rw [Finset.sum_range_succ _ (k + 1)]
  omega

lemma cut_moves (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) : cut (moves c) = c := by
  funext k
  induction k with
  | zero => simp [cut, moves]
  | succ k ih =>
    rw [cut_succ, ih]
    have h := hc k
    have : moves c (k + 1) = c (k + 1) - c k - 1 := by simp [moves]
    omega

lemma skip_mono (j : ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) :
    ∀ n, skip j c n < skip j c (n + 1) := by
  intro n
  have hmono := strictMono_nat_of_lt_succ hc
  unfold skip
  split_ifs <;> exact hmono (by omega)

lemma le_apply (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) (n : ℕ) : n ≤ c n :=
  (strictMono_nat_of_lt_succ hc).le_apply

lemma cnt_skip (j : ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) (m : ℕ) (hm : c j ≤ m) :
    cnt c m = cnt (skip j c) m + 1 := by
  have h1 : j ≤ m := le_trans (le_apply c hc j) hm
  have himg : (Finset.range (m + 1)).filter (fun k => c k ≤ m)
      = insert j (((Finset.range (m + 1)).filter (fun k => skip j c k ≤ m)).image
          (fun k => if k < j then k else k + 1)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hci⟩
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inr ⟨i, ⟨hi, by simpa [skip, h] using hci⟩, by simp [h]⟩
      · exact Or.inl h
      · have e : ¬ i - 1 < j := by omega
        have e2 : i - 1 + 1 = i := by omega
        refine Or.inr ⟨i - 1, ⟨by omega, ?_⟩, ?_⟩
        · simp only [skip, if_neg e, e2]
          exact hci
        · rw [if_neg e, e2]
    · rintro (rfl | ⟨k, ⟨hk1, hk⟩, rfl⟩)
      · exact ⟨by omega, hm⟩
      by_cases h : k < j
      · rw [if_pos h]
        exact ⟨hk1, by simpa [skip, h] using hk⟩
      · rw [if_neg h]
        have hk' : c (k + 1) ≤ m := by simpa [skip, h] using hk
        have := le_apply c hc (k + 1)
        exact ⟨by omega, hk'⟩
  unfold cnt
  rw [himg, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro a b hab
    by_cases ha : a < j <;> by_cases hb : b < j <;> simp [ha, hb] at hab <;> omega
  · intro h
    rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
    by_cases hk0 : k < j
    · rw [if_pos hk0] at hk
      omega
    · rw [if_neg hk0] at hk
      omega

lemma parity (j : ℕ) (c : ℕ → ℕ) (hc : ∀ n, c n < c (n + 1)) (m : ℕ) (hm : c j ≤ m) :
    m ∈ S c ↔ m ∉ S (skip j c) := by
  simp only [S, Set.mem_setOf_eq]
  rw [cnt_skip j c hc m hm, Nat.even_add_one]

lemma not_both (U : Ultrafilter ℕ) (hU : ∀ a : ℕ, U ≠ pure a) (j : ℕ) (c : ℕ → ℕ)
    (hc : ∀ n, c n < c (n + 1)) (h : S c ∈ U ↔ S (skip j c) ∈ U) : False := by
  have hfin : ∀ s : Set ℕ, s.Finite → s ∉ U := by
    intro s hs hmem
    obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem hs hmem
    exact hU a ha
  have hlow : {m | m < c j}ᶜ ∈ U :=
    Ultrafilter.compl_mem_iff_notMem.mpr (hfin _ (Set.finite_lt_nat (c j)))
  by_cases hS : S c ∈ U
  · have hT := h.mp hS
    have : (S c ∩ S (skip j c)) ∩ {m | m < c j}ᶜ ∈ U :=
      Filter.inter_mem (Filter.inter_mem hS hT) hlow
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := Ultrafilter.nonempty_of_mem this
    have h3' : c j ≤ m := by simpa using h3
    exact (parity j c hc m h3').mp h1 h2
  · have hT : S (skip j c) ∉ U := fun t => hS (h.mpr t)
    have : ((S c)ᶜ ∩ (S (skip j c))ᶜ) ∩ {m | m < c j}ᶜ ∈ U :=
      Filter.inter_mem (Filter.inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr hS)
        (Ultrafilter.compl_mem_iff_notMem.mpr hT)) hlow
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := Ultrafilter.nonempty_of_mem this
    have h3' : c j ≤ m := by simpa using h3
    exact h1 ((parity j c hc m h3').mpr h2)

/-- Course-of-values recursion on finite prefixes. -/
def pref (f : List ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => pref f n ++ [f (pref f n)]

def seq (f : List ℕ → ℕ) (n : ℕ) : ℕ := f (pref f n)

lemma pref_eq (f : List ℕ → ℕ) (n : ℕ) : pref f n = (List.range n).map (seq f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, ← ih]
    rfl

lemma getD_pref (f : List ℕ → ℕ) (n i : ℕ) (h : i < n) : (pref f n).getD i 0 = seq f i := by
  rw [pref_eq]
  simp [List.getD_eq_getElem?_getD, h]

lemma moves_congr (c d : ℕ → ℕ) (k : ℕ) (h : ∀ i ≤ k, c i = d i) : moves c k = moves d k := by
  unfold moves
  split
  · exact h 0 (Nat.zero_le _)
  · rw [h k le_rfl, h (k - 1) (Nat.sub_le _ _)]

lemma hist (c d : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, c i = d i) :
    (List.range n).map (moves c) = (List.range n).map (moves d) := by
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  exact moves_congr c d k (fun i hi => h i (by omega))

lemma moves_eq (c : ℕ → ℕ) (k v : ℕ) (h : c (k + 1) = c k + 1 + v) : moves c (k + 1) = v := by
  have : moves c (k + 1) = c (k + 1) - c k - 1 := by simp [moves]
  omega

lemma no_I (U : Ultrafilter ℕ) (hU : ∀ a : ℕ, U ≠ pure a) (σ : List ℕ → ℕ)
    (hσ : ∀ x : ℕ → ℕ, (∀ n, x (2 * n) = σ ((List.range (2 * n)).map x)) →
      S (cut x) ∈ U) : False := by
  let f : List ℕ → ℕ := fun l =>
    if l.length = 0 then σ []
    else l.getD (l.length - 1) 0 + 1 +
      (if l.length = 1 then 0
       else if l.length % 2 = 1 then
         σ ((List.range (l.length - 1)).map (moves (skip 1 (fun i => l.getD i 0))))
       else σ ((List.range l.length).map (moves (fun i => l.getD i 0))))
  let d := seq f
  have hlen : ∀ n, (pref f n).length = n := by
    intro n
    simp [pref_eq]
  have d0 : d 0 = σ [] := by simp [d, seq, f, pref]
  have dstep : ∀ m, d (m + 1) = d m + 1 +
      (if m = 0 then 0
       else if m % 2 = 0 then σ ((List.range m).map (moves (skip 1 d)))
       else σ ((List.range (m + 1)).map (moves d))) := by
    intro m
    have hget : (pref f (m + 1)).getD m 0 = d m := getD_pref f (m + 1) m (by omega)
    change f (pref f (m + 1)) = _
    simp only [f, hlen, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero m), hget]
    congr 1
    by_cases h0 : m = 0
    · simp [h0]
    rw [if_neg (by omega : m + 1 ≠ 1), if_neg h0]
    by_cases he : m % 2 = 0
    · rw [if_pos (by omega : (m + 1) % 2 = 1), if_pos he]
      congr 1
      apply hist
      intro i hi
      unfold skip
      split
      · exact getD_pref f _ _ (by omega)
      · exact getD_pref f _ _ (by omega)
    · rw [if_neg (by omega : ¬ (m + 1) % 2 = 1), if_neg he]
      congr 1
      apply hist
      intro i hi
      exact getD_pref f _ _ hi
  have hd : ∀ n, d n < d (n + 1) := by
    intro n
    rw [dstep n]
    omega
  have hx : S (cut (moves d)) ∈ U := by
    apply hσ
    intro n
    cases n with
    | zero => simpa [moves] using d0
    | succ n =>
      have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [e]
      apply moves_eq
      rw [dstep (2 * n + 1), if_neg (by omega), if_neg (by omega)]
  have hy : S (cut (moves (skip 1 d))) ∈ U := by
    apply hσ
    intro n
    cases n with
    | zero => simpa [moves, skip] using d0
    | succ n =>
      have e : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [e]
      apply moves_eq
      have a1 : skip 1 d (2 * n + 1 + 1) = d (2 * n + 2 + 1) := by
        unfold skip
        rw [if_neg (by omega)]
      have a2 : skip 1 d (2 * n + 1) = d (2 * n + 2) := by
        unfold skip
        rw [if_neg (by omega)]
      rw [a1, a2, dstep (2 * n + 2), if_neg (by omega), if_pos (by omega)]
  rw [cut_moves d hd] at hx
  rw [cut_moves _ (skip_mono 1 d hd)] at hy
  exact not_both U hU 1 d hd ⟨fun _ => hy, fun _ => hx⟩

lemma no_II (U : Ultrafilter ℕ) (hU : ∀ a : ℕ, U ≠ pure a) (τ : List ℕ → ℕ)
    (hτ : ∀ x : ℕ → ℕ, (∀ n, x (2 * n + 1) = τ ((List.range (2 * n + 1)).map x)) →
      S (cut x) ∉ U) : False := by
  let f : List ℕ → ℕ := fun l =>
    if l.length = 0 then 0
    else l.getD (l.length - 1) 0 + 1 +
      (if l.length % 2 = 1 then
         τ ((List.range l.length).map (moves (fun i => l.getD i 0)))
       else τ ((List.range (l.length - 1)).map (moves (skip 0 (fun i => l.getD i 0)))))
  let d := seq f
  have hlen : ∀ n, (pref f n).length = n := by
    intro n
    simp [pref_eq]
  have dstep : ∀ m, d (m + 1) = d m + 1 +
      (if m % 2 = 0 then τ ((List.range (m + 1)).map (moves d))
       else τ ((List.range m).map (moves (skip 0 d)))) := by
    intro m
    have hget : (pref f (m + 1)).getD m 0 = d m := getD_pref f (m + 1) m (by omega)
    change f (pref f (m + 1)) = _
    simp only [f, hlen, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero m), hget]
    congr 1
    by_cases he : m % 2 = 0
    · rw [if_pos (by omega : (m + 1) % 2 = 1), if_pos he]
      congr 1
      apply hist
      intro i hi
      exact getD_pref f _ _ hi
    · rw [if_neg (by omega : ¬ (m + 1) % 2 = 1), if_neg he]
      congr 1
      apply hist
      intro i hi
      unfold skip
      split
      · exact getD_pref f _ _ (by omega)
      · exact getD_pref f _ _ (by omega)
  have hd : ∀ n, d n < d (n + 1) := by
    intro n
    rw [dstep n]
    omega
  have hx : S (cut (moves d)) ∉ U := by
    apply hτ
    intro n
    apply moves_eq
    rw [dstep (2 * n), if_pos (by omega)]
  have hy : S (cut (moves (skip 0 d))) ∉ U := by
    apply hτ
    intro n
    apply moves_eq
    have a1 : ∀ k, skip 0 d k = d (k + 1) := fun k => by simp [skip]
    rw [a1, a1, dstep (2 * n + 1), if_neg (by omega)]
  rw [cut_moves d hd] at hx
  rw [cut_moves _ (skip_mono 0 d hd)] at hy
  exact not_both U hU 0 d hd ⟨fun t => absurd t hx, fun t => absurd t hy⟩

lemma main_proof (U : Ultrafilter ℕ) :
    ((∃ σ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
        (∀ n, x (2 * n) = σ ((List.range (2 * n)).map x)) → S (cut x) ∈ U) ∨
      (∃ τ : List ℕ → ℕ, ∀ x : ℕ → ℕ,
        (∀ n, x (2 * n + 1) = τ ((List.range (2 * n + 1)).map x)) → S (cut x) ∉ U)) ↔
    ∃ a : ℕ, U = pure a := by
  constructor
  · intro h
    by_contra hne
    have hU : ∀ a : ℕ, U ≠ pure a := fun a ha => hne ⟨a, ha⟩
    rcases h with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
    · exact no_I U hU σ hσ
    · exact no_II U hU τ hτ
  · rintro ⟨a, rfl⟩
    left
    refine ⟨fun _ => a + 1, fun x hx => ?_⟩
    have h0 : x 0 = a + 1 := by simpa using hx 0
    have hc : ∀ k, a < cut x k := by
      intro k
      induction k with
      | zero => simp [cut, h0]
      | succ k ih =>
        rw [cut_succ]
        omega
    have : cnt (cut x) a = 0 := by
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      have := hc k
      omega
    change a ∈ S (cut x)
    simp [S, this]

end Mo179366

theorem OMA.solution : type_of% @OMA.S_mo_179366.main :=
  fun U => Mo179366.main_proof U
