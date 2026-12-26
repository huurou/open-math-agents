import OMAStatements.S_mo_288594

/-!
Source: https://mathoverflow.net/questions/288594
Credit: @Kay0k1

A set H obtained from Q n carries at most aleph_n colours, so P n can be applied inside H.
-/

namespace OMA.S_mo_288594

open Cardinal

lemma arrow_iff {κ lam μ : Cardinal.{0}} (h : SqArrow κ lam μ) {S A : Type} (hS : #S = κ)
    (hA : #A ≤ lam) (f : Finset S → A) :
    ∃ H : Set S, #H = κ ∧ #(f '' {s | (s : Set S) ⊆ H}) < μ := by
  obtain ⟨e⟩ : Nonempty (S ≃ κ.out) := Cardinal.eq.1 (by rw [hS, mk_out])
  obtain ⟨j⟩ : Nonempty (A ↪ lam.out) := by
    rw [← Cardinal.le_def, mk_out]; exact hA
  obtain ⟨H, hH, hf⟩ := h fun s => j (f (s.map e.symm.toEmbedding))
  refine ⟨e ⁻¹' H, ?_, lt_of_le_of_lt ?_ hf⟩
  · refine Eq.trans ?_ hH
    exact mk_congr (e.subtypeEquiv fun a => Iff.rfl)
  · rw [← mk_image_eq (f := j) j.injective]
    refine mk_le_mk_of_subset ?_
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨s.map e.toEmbedding, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hs hy
    · have : (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
        ext x; simp
      simp only [this]

lemma aleph_le (n : ℕ) : aleph n ≤ alephω :=
  aleph_le_aleph.2 (Ordinal.natCast_lt_omega0 n).le

lemma P0 : P 0 := by
  intro f
  refine ⟨Set.univ, by rw [mk_univ, mk_out], ?_⟩
  refine lt_of_le_of_lt (mk_set_le _) ?_
  rw [mk_out, Nat.cast_zero, aleph_zero]
  exact aleph0_lt_aleph_one

lemma arrow_mono {κ l l' μ μ' : Cardinal.{0}} (hl : l' ≤ l) (hμ : μ ≤ μ') (h : SqArrow κ l μ) :
    SqArrow κ l' μ' := by
  intro f
  obtain ⟨H, h1, h2⟩ := arrow_iff h (mk_out κ) (by rw [mk_out]; exact hl) f
  exact ⟨H, h1, h2.trans_le hμ⟩

lemma P_step (n : ℕ) : P (n + 1) ↔ P n ∧ Q n := by
  classical
  constructor
  · intro h
    refine ⟨arrow_mono (aleph_le_aleph.2 (by exact_mod_cast n.le_succ)) le_rfl h,
      arrow_mono le_rfl (aleph_le_aleph.2 ?_) h⟩
    exact_mod_cast Nat.succ_le_succ n.zero_le
  · rintro ⟨hP, hQ⟩ f
    obtain ⟨H, h1, h2⟩ := hQ f
    have h3 : #(f '' {s | (s : Set alephω.out) ⊆ H}) ≤ aleph n := by
      rw [← Order.lt_succ_iff, succ_aleph]
      exact_mod_cast h2
    obtain ⟨K, k1, k2⟩ := arrow_iff hP (S := H) h1 h3
      fun s => ⟨f (s.map (Function.Embedding.subtype _)), s.map (Function.Embedding.subtype _), by
        intro x hx
        simp only [Finset.coe_map, Set.mem_image] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact y.2, rfl⟩
    refine ⟨Subtype.val '' K, by rw [mk_image_eq Subtype.val_injective, k1], lt_of_le_of_lt ?_ k2⟩
    rw [← mk_image_eq (f := Subtype.val) Subtype.val_injective]
    refine mk_le_mk_of_subset ?_
    rintro _ ⟨s, hs, rfl⟩
    have hsH : ∀ x ∈ s, x ∈ H := fun x hx => by
      obtain ⟨y, -, rfl⟩ := hs hx
      exact y.2
    have hm : (s.subtype (· ∈ H)).map (Function.Embedding.subtype _) = s :=
      Finset.subtype_map_of_mem hsH
    refine ⟨_, ⟨s.subtype (· ∈ H), ?_, rfl⟩, ?_⟩
    · intro x hx
      have hx' : (x : alephω.out) ∈ s := by simpa using hx
      obtain ⟨y, hy, hyx⟩ := hs hx'
      rwa [← Subtype.ext hyx]
    · exact congrArg f hm

lemma P_iff (n : ℕ) : P n ↔ ∀ i < n, Q i := by
  induction n with
  | zero => simp [P0]
  | succ n ih =>
    rw [P_step, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩

lemma row_iff : Rowbottom alephω ↔ ∀ n, P n := by
  constructor
  · intro h n
    exact h.2 _ (aleph_lt_aleph.2 (Ordinal.natCast_lt_omega0 n))
  · intro h
    refine ⟨?_, fun lam hl => ?_⟩
    · rw [← aleph_zero]; exact aleph_lt_aleph.2 Ordinal.omega0_pos
    · rcases lt_or_ge lam ℵ₀ with h0 | h0
      · exact arrow_mono (h0.le.trans (by simp)) le_rfl (h 0)
      · obtain ⟨o, rfl⟩ := mem_range_aleph_iff.2 h0
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (aleph_lt_aleph.1 hl)
        exact h n

lemma row_iff' : Rowbottom alephω ↔ ∀ n, Q n := by
  rw [row_iff]
  exact ⟨fun h n => ((P_step n).1 (h (n + 1))).2, fun h n => (P_iff n).2 fun i _ => h i⟩

lemma jon (n : ℕ) (h : Q n) : Jonsson alephω := by
  intro f
  obtain ⟨j⟩ : Nonempty ((aleph (n + 1 : ℕ)).out ↪ alephω.out) := by
    rw [← Cardinal.le_def, mk_out, mk_out]; exact aleph_le _
  have hne : Nonempty (aleph (n + 1 : ℕ)).out := by
    rw [← mk_ne_zero_iff, mk_out]; exact (aleph_pos _).ne'
  obtain ⟨H, h1, h2⟩ := h fun s => Function.invFun j (f s)
  refine ⟨H, h1, fun hu => ?_⟩
  have : (fun s => Function.invFun j (f s)) '' {s | (s : Set alephω.out) ⊆ H} = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro y
    have : j y ∈ f '' {s | (s : Set alephω.out) ⊆ H} := by rw [hu]; trivial
    obtain ⟨s, hs, hsy⟩ := this
    exact ⟨s, hs, by simp only [hsy]; exact Function.leftInverse_invFun j.injective y⟩
  rw [this, mk_univ, mk_out] at h2
  exact lt_irrefl _ h2

lemma rw_eq (h : ¬ Rowbottom alephω) : RW = sInf {n | ¬ Q n} + 1 := by
  have hne : {n | ¬ Q n}.Nonempty := by
    rw [row_iff'] at h; push Not at h; exact h
  have h1 : ¬ Q (sInf {n | ¬ Q n}) := Nat.sInf_mem hne
  have h2 : ∀ i < sInf {n | ¬ Q n}, Q i := fun i hi => not_not.1 (Nat.notMem_of_lt_sInf hi)
  refine le_antisymm (Nat.sInf_le fun hP => h1 (((P_step _).1 hP).2)) ?_
  refine le_csInf ⟨_, fun hP => h1 (((P_step _).1 hP).2)⟩ fun m hm => ?_
  by_contra hlt
  exact hm ((P_iff m).2 fun i hi => h2 i (by omega))

lemma rw_gt (h : 1 < RW) : Jonsson alephω := by
  have h1 : P 1 := not_not.1 (Nat.notMem_of_lt_sInf h)
  exact jon 0 ((P_step 0).1 h1).2

end OMA.S_mo_288594

open OMA.S_mo_288594 in
theorem OMA.solution : type_of% @OMA.S_mo_288594.main := by
  refine ⟨⟨P0, fun n h => ((P_step n).1 h).1⟩, P_iff, ⟨row_iff, row_iff'⟩, rw_eq,
    ⟨jon, rw_gt, fun h => ?_⟩, fun n => ?_⟩
  · have hr : ¬ Rowbottom alephω := fun hr => h (jon 0 (row_iff'.1 hr 0))
    have h1 := rw_eq hr
    have h2 : ¬ 1 < RW := fun h' => h (rw_gt h')
    omega
  · rw [P_iff, row_iff']
    exact ⟨fun h hn i _ => h hn i, fun h hn i => by
      rcases lt_or_ge i n with hi | hi
      · exact hn i hi
      · exact h hn i hi⟩
