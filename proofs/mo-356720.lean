import OMAStatements.S_mo_356720

open OMA.S_mo_356720

private lemma linEq_sub {Div : Type} [AddCommGroup Div] {S : RiemannRochSystem Div}
    {D₁ D₂ E₁ E₂ : Div}
    (hD : S.linEq D₁ D₂) (hE : S.linEq E₁ E₂) : S.linEq (D₁ - E₁) (D₂ - E₂) := by
  simpa [sub_eq_add_neg] using S.linEq_add hD (S.linEq_neg hE)

private lemma rr_h0_ge_one {Div : Type} [AddCommGroup Div] (S : RiemannRochSystem Div)
    (D : Div) (hdeg : S.deg D = (S.g : ℤ)) :
    1 ≤ S.h0 D := by
  have hrr := S.riemann_roch D
  omega

theorem OMA.solution : type_of% @OMA.S_mo_356720.main := by
  intro Div _ S D₀ hD₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Surjectivity of degree-g effective representatives
    intro D hD
    have hdeg : S.deg (D + D₀) = (S.g : ℤ) := by
      rw [map_add, hD, hD₀, zero_add]
    have hge : 1 ≤ S.h0 (D + D₀) := rr_h0_ge_one S (D + D₀) hdeg
    obtain ⟨E, hEeff, hEeq⟩ := (S.exists_eff_iff (D + D₀)).mp hge
    refine ⟨hge, E, hEeff, ?_, ?_⟩
    · rw [S.linEq_deg hEeq, hdeg]
    · have h := linEq_sub hEeq (S.linEq_refl D₀)
      simpa using h
  · -- (2) Generic injectivity on {h0(E) = 1}
    intro E₁ E₂ hE₁ hE₂ hh0
    constructor
    · intro h
      have heq : S.linEq E₁ E₂ := by
        have h' := S.linEq_add h (S.linEq_refl D₀)
        simpa using h'
      exact S.unique_eff_of_h0_one E₁ hh0 hE₁ (S.linEq_refl E₁) hE₂ (S.linEq_symm heq)
    · intro h
      subst h
      exact S.linEq_refl _
  · -- (3a) Addition on the chart
    intro E₁ E₂ hE₁ hdeg₁ hE₂ hdeg₂
    have hdeg : S.deg (E₁ + E₂ - D₀) = (S.g : ℤ) := by
      rw [map_sub, map_add, hdeg₁, hdeg₂, hD₀]
      ring
    have hge : 1 ≤ S.h0 (E₁ + E₂ - D₀) := rr_h0_ge_one S _ hdeg
    refine ⟨hge, fun hh0 => ?_⟩
    obtain ⟨E₃, hE₃eff, hE₃eq⟩ := (S.exists_eff_iff (E₁ + E₂ - D₀)).mp hge
    have hgoal_eq : S.linEq (E₃ - D₀) ((E₁ - D₀) + (E₂ - D₀)) := by
      have h := linEq_sub hE₃eq (S.linEq_refl D₀)
      have hrw : (E₁ + E₂ - D₀) - D₀ = (E₁ - D₀) + (E₂ - D₀) := by abel
      rwa [hrw] at h
    refine ⟨E₃, ⟨hE₃eff, by rw [S.linEq_deg hE₃eq, hdeg], hgoal_eq⟩, ?_⟩
    rintro F ⟨hFeff, _, hFeq⟩
    have hF' : S.linEq F (E₁ + E₂ - D₀) := by
      have h := S.linEq_add hFeq (S.linEq_refl D₀)
      have hl : F - D₀ + D₀ = F := by abel
      have hr : (E₁ - D₀) + (E₂ - D₀) + D₀ = E₁ + E₂ - D₀ := by abel
      rwa [hl, hr] at h
    exact S.unique_eff_of_h0_one (E₁ + E₂ - D₀) hh0 hFeff hF' hE₃eff hE₃eq
  · -- (3b) Negation on the chart
    intro E hE hdegE
    have hdeg : S.deg (D₀ + D₀ - E) = (S.g : ℤ) := by
      rw [map_sub, map_add, hD₀, hdegE]
      ring
    have hge : 1 ≤ S.h0 (D₀ + D₀ - E) := rr_h0_ge_one S _ hdeg
    refine ⟨hge, fun hh0 => ?_⟩
    obtain ⟨E', hE'eff, hE'eq⟩ := (S.exists_eff_iff (D₀ + D₀ - E)).mp hge
    have hgoal_eq : S.linEq (E' - D₀) (-(E - D₀)) := by
      have h := linEq_sub hE'eq (S.linEq_refl D₀)
      have hrw : (D₀ + D₀ - E) - D₀ = -(E - D₀) := by abel
      rwa [hrw] at h
    refine ⟨E', ⟨hE'eff, by rw [S.linEq_deg hE'eq, hdeg], hgoal_eq⟩, ?_⟩
    rintro F ⟨hFeff, _, hFeq⟩
    have hF' : S.linEq F (D₀ + D₀ - E) := by
      have h := S.linEq_add hFeq (S.linEq_refl D₀)
      have hl : F - D₀ + D₀ = F := by abel
      have hr : -(E - D₀) + D₀ = D₀ + D₀ - E := by abel
      rwa [hl, hr] at h
    exact S.unique_eff_of_h0_one (D₀ + D₀ - E) hh0 hFeff hF' hE'eff hE'eq
  · -- (4a) Explicit chart transition D0 -> D1
    intro D₁ hD₁ E hE hdegE hh0
    have hdeg : S.deg (E + D₁ - D₀) = (S.g : ℤ) := by
      rw [map_sub, map_add, hdegE, hD₁, hD₀]
      ring
    obtain ⟨E', hE'eff, hE'eq⟩ := (S.exists_eff_iff (E + D₁ - D₀)).mp (by omega)
    have hgoal_eq : S.linEq (E' - D₁) (E - D₀) := by
      have h := linEq_sub hE'eq (S.linEq_refl D₁)
      have hrw : (E + D₁ - D₀) - D₁ = E - D₀ := by abel
      rwa [hrw] at h
    refine ⟨E', ⟨hE'eff, by rw [S.linEq_deg hE'eq, hdeg], hgoal_eq⟩, ?_⟩
    rintro F ⟨hFeff, _, hFeq⟩
    have hF' : S.linEq F (E + D₁ - D₀) := by
      have h := S.linEq_add hFeq (S.linEq_refl D₁)
      have hl : F - D₁ + D₁ = F := by abel
      have hr : (E - D₀) + D₁ = E + D₁ - D₀ := by abel
      rwa [hl, hr] at h
    exact S.unique_eff_of_h0_one (E + D₁ - D₀) hh0 hFeff hF' hE'eff hE'eq
  · -- (4b) Invertibility of the chart transition
    intro D₁ hD₁ E E' hE hE' hh0 htrans
    refine ⟨S.linEq_symm htrans, ?_⟩
    intro E'' hE'' hrev
    have heq : S.linEq E'' E := by
      have h1 := S.linEq_trans hrev htrans
      have h2 := S.linEq_add h1 (S.linEq_refl D₀)
      simpa using h2
    exact S.unique_eff_of_h0_one E hh0 hE'' heq hE (S.linEq_refl E)
  · -- (5) Non-speciality dimension formula
    intro D hgt
    have hneg : S.deg (S.K - D) < 0 := by
      rw [map_sub, S.deg_K]
      omega
    have h0K : S.h0 (S.K - D) = 0 := S.h0_neg_deg hneg
    refine ⟨h0K, ?_⟩
    have hrr := S.riemann_roch D
    rw [h0K] at hrr
    omega
