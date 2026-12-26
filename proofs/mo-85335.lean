import OMAStatements.S_mo_85335
import Mathlib

open OMA.S_mo_85335

theorem OMA.solution : type_of% @OMA.S_mo_85335.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (A1)
    intro K V _ _ _ b f u ⟨c, t, hc, hf0, hf1⟩ hnu ⟨μ, hfu⟩
    let α : K := b.repr u 0
    let β : K := b.repr u 1
    have hu : u = α • b 0 + β • b 1 := by
      have := (b.sum_repr u).symm
      rw [Fin.sum_univ_two] at this
      exact this
    have hβ : β ≠ 0 := by
      intro h0
      apply hnu α
      rw [hu, h0, zero_smul, add_zero]
    have hfu_eq : (α * c + β * t) • b 0 + (β * c) • b 1 = (μ * α) • b 0 + (μ * β) • b 1 := by
      have h1 : f u = (α * c + β * t) • b 0 + (β * c) • b 1 := by
        rw [hu, map_add, map_smul, map_smul, hf0, hf1, smul_add, smul_smul, smul_smul, smul_smul]
        rw [add_smul]; abel
      have h2 : μ • u = (μ * α) • b 0 + (μ * β) • b 1 := by
        rw [hu, smul_add, smul_smul, smul_smul]
      rw [← h1, hfu, h2]
    have hc0 : α * c + β * t = μ * α := by
      have := congrArg (fun v => b.repr v 0) hfu_eq
      simpa [map_add, map_smul] using this
    have hc1 : β * c = μ * β := by
      have := congrArg (fun v => b.repr v 1) hfu_eq
      simpa [map_add, map_smul] using this
    have hμ : μ = c := mul_left_cancel₀ hβ (by linear_combination -hc1)
    have ht : t = 0 := by
      subst hμ
      have : β * t = 0 := by linear_combination hc0
      exact (mul_eq_zero.mp this).resolve_left hβ
    refine ⟨c, fun x => ?_⟩
    have hx : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 := by
      have := (b.sum_repr x).symm
      rw [Fin.sum_univ_two] at this
      exact this
    rw [hx, map_add, map_smul, map_smul, hf0, hf1, ht, zero_smul, add_zero,
      smul_comm, smul_comm (b.repr x 1), smul_add]
  · -- (A2)
    intro K V _ _ _ b
    let f : V →ₗ[K] V :=
      { toFun := fun x => x + b.repr x 1 • b 0
        map_add' := fun x y => by simp [map_add, add_smul]; abel
        map_smul' := fun c x => by simp [map_smul, smul_add, smul_smul] }
    let g : V → V := fun x => x - b.repr x 1 • b 0
    have hfg : ∀ x, f (g x) = x := fun x => by
      simp [f, g, map_sub, map_smul]
    have hgf : ∀ x, g (f x) = x := fun x => by
      simp [f, g, map_add, map_smul]
    refine ⟨f, ⟨Function.LeftInverse.injective hgf, Function.RightInverse.surjective hfg⟩, ?_, ?_⟩
    · refine ⟨1, 1, one_ne_zero, ?_, ?_⟩
      · simp [f]
      · simp [f, add_comm]
    · rintro ⟨c, hc⟩
      have h0 : b 0 = c • b 0 := by simpa [f] using hc (b 0)
      have hc1 : c = 1 := by
        have := congrArg (fun v => b.repr v 0) h0
        simp at this
        exact this.symm
      have h1 : b 1 + b 0 = b 1 := by simpa [f, hc1] using hc (b 1)
      have hb0 : b 0 = 0 := by simpa using h1
      exact b.ne_zero 0 hb0
  · -- (B)
    intro K _ _
    have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q; ext <;> simp [shift] <;> ring
    · intro c p; ext <;> simp [shift] <;> ring
    · intro p
      rcases p with ⟨x, y, z⟩
      simp only [shift, Prod.mk.injEq, and_true]
      linear_combination z * h3
    · intro p
      rcases p with ⟨x, y, z⟩
      simp only [cubic, shift]
      linear_combination -(x ^ 2 * z + x * z ^ 2) * h3
    · rintro ⟨x, y, z⟩ hcub hgrad
      have hg1 : -3 * x ^ 2 + z ^ 2 = 0 := congrArg Prod.fst hgrad
      have hg3 : y ^ 2 + 2 * x * z = 0 := congrArg (fun q => q.2.2) hgrad
      have hz2 : z ^ 2 = 0 := by linear_combination hg1 + x ^ 2 * h3
      have hz : z = 0 := sq_eq_zero_iff.mp hz2
      subst hz
      have hy2 : y ^ 2 = 0 := by simpa using hg3
      have hy : y = 0 := sq_eq_zero_iff.mp hy2
      subst hy
      simp [cubic] at hcub
      simp [hcub]
    · simp [cubic]
    · simp [Tangent, grad]
    · rintro ⟨c, hc⟩
      have := congrArg Prod.fst hc
      simp at this
    · refine ⟨1, 0, one_ne_zero, ?_, ?_⟩ <;> simp [shift]
    · simp [cubic]
    · rintro ⟨c, hc⟩
      have := congrArg Prod.fst hc
      simp [shift] at this
