import OMAStatements.S_mo_227385
import Mathlib

open CategoryTheory OMA.S_mo_227385

private theorem homolMap_id.{u} {R : Type u} [CommRing R] (C : ChainCx R) (n : ℤ) :
    homolMap (idCM C) n = LinearMap.id := by
  ext x
  rfl

private theorem homolMap_comp.{u} {R : Type u} [CommRing R] {C D E : ChainCx R}
    (g : ChainMap D E) (f : ChainMap C D) (n : ℤ) :
    homolMap (compCM g f) n = (homolMap g n).comp (homolMap f n) := by
  ext x
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_227385.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C n
    rw [homolMap_id]; exact Function.bijective_id
  · intro R _ C D E f g
    refine ⟨fun hf hg n => by rw [homolMap_comp]; exact (hg n).comp (hf n),
      fun hf hgf n => by have h := hgf n; rw [homolMap_comp] at h; exact (Function.Bijective.of_comp_iff _ (hf n)).mp h,
      fun hg hgf n => by have h := hgf n; rw [homolMap_comp] at h; exact (Function.Bijective.of_comp_iff' (hg n) _).mp h⟩
  · intro R _ C D f g ⟨h, hh⟩ n
    ext a
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨h n a.1, ?_⟩
    have ha := hh n a.1
    have hda : C.d n a.1 = 0 := a.2
    rw [hda, map_zero, add_zero] at ha
    exact ha.symm
  · intro R _ C D f ⟨g, hgf, hfg⟩
    have hH1 : ∀ n, homolMap (compCM g f) n = homolMap (idCM C) n := by
      intro n
      rcases hgf with ⟨h, hh⟩
      ext a
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨h n a.1, ?_⟩
      have ha := hh n a.1
      rw [a.2, map_zero, add_zero] at ha
      exact ha.symm
    have hH2 : ∀ n, homolMap (compCM f g) n = homolMap (idCM D) n := by
      intro n
      rcases hfg with ⟨h, hh⟩
      ext a
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨h n a.1, ?_⟩
      have ha := hh n a.1
      rw [a.2, map_zero, add_zero] at ha
      exact ha.symm
    have hL : ∀ n, Function.LeftInverse (homolMap g n) (homolMap f n) := fun n x => by
      have := LinearMap.congr_fun (hH1 n) x
      rw [homolMap_comp, homolMap_id] at this; exact this
    have hR : ∀ n, Function.RightInverse (homolMap g n) (homolMap f n) := fun n x => by
      have := LinearMap.congr_fun (hH2 n) x
      rw [homolMap_comp, homolMap_id] at this; exact this
    exact ⟨fun n => ⟨(hL n).injective, (hR n).surjective⟩, g,
      fun n => ⟨(hR n).injective, (hL n).surjective⟩, fun n => ⟨hL n, hR n⟩⟩
  · intro R _ C
    exact ⟨idCM C, ⟨fun _ => 0, fun _ _ => by simp [idCM, compCM]⟩,
      ⟨fun _ => 0, fun _ _ => by simp [idCM, compCM]⟩⟩
  · intro R _ C D E f g ⟨f', hf1, hf2⟩ ⟨g', hg1, hg2⟩
    refine ⟨compCM f' g', ?_, ?_⟩
    · rcases hf1 with ⟨hf, hhf⟩; rcases hg1 with ⟨hg, hhg⟩
      refine ⟨fun n => hf n + f.f n ≫ hg n ≫ f'.f (n + 1), fun n x => ?_⟩
      have hcomm_d : ∀ (A B : ChainCx R) (u : ChainMap A B) (m : ℤ) (y : A.obj (m + 1)),
          dPred B m (u.f (m + 1) y) = u.f m (dPred A m y) := by
        intro A B u m y
        have hcm : u.f (m + 1) ≫ dPred B m = dPred A m ≫ u.f m := by
          dsimp only [dPred]
          rw [← Category.assoc, u.comm (m + 1), Category.assoc]
          have haux : ∀ (k : ℤ) (hk : k = m),
              u.f k ≫ eqToHom (congrArg B.obj hk) = eqToHom (congrArg A.obj hk) ≫ u.f m := by
            rintro k rfl; simp
          rw [haux ((m + 1) - 1) (by omega), ← Category.assoc]
        exact ConcreteCategory.congr_hom hcm y
      have h1 := hhf n x
      have h2 := hhg n (f.f n x)
      have h3 := congrArg (f'.f n) h2
      have hfc := ConcreteCategory.congr_hom (f.comm n) x
      change f'.f n (g'.f n (g.f n (f.f n x))) - x = _
      have hsplit : f'.f n (g'.f n (g.f n (f.f n x))) - x =
          ((compCM f' f).f n x - (idCM C).f n x) + f'.f n ((compCM g' g).f n (f.f n x) - (idCM D).f n (f.f n x)) := by
        change f'.f n (g'.f n (g.f n (f.f n x))) - x =
          (f'.f n (f.f n x) - x) + f'.f n (g'.f n (g.f n (f.f n x)) - f.f n x)
        rw [map_sub]; abel
      rw [hsplit, h1, h3]
      simp only [LinearMap.add_apply, map_add, ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [hcomm_d D C f' n (hg n (f.f n x))]
      rw [show f.f (n - 1) (C.d n x) = D.d n (f.f n x) from hfc.symm]
      have heq_f : ∀ (k : ℤ) (hk : k = n) (z : D.obj k),
          f'.f n (eqToHom (congrArg D.obj hk) z) = eqToHom (congrArg C.obj hk) (f'.f k z) := by
        rintro k rfl z; simp
      rw [heq_f (n - 1 + 1) (by omega)]
      abel
    · rcases hf2 with ⟨hf, hhf⟩; rcases hg2 with ⟨hg, hhg⟩
      refine ⟨fun n => hg n + g'.f n ≫ hf n ≫ g.f (n + 1), fun n x => ?_⟩
      have hcomm_d : ∀ (A B : ChainCx R) (u : ChainMap A B) (m : ℤ) (y : A.obj (m + 1)),
          dPred B m (u.f (m + 1) y) = u.f m (dPred A m y) := by
        intro A B u m y
        have hcm : u.f (m + 1) ≫ dPred B m = dPred A m ≫ u.f m := by
          dsimp only [dPred]
          rw [← Category.assoc, u.comm (m + 1), Category.assoc]
          have haux : ∀ (k : ℤ) (hk : k = m),
              u.f k ≫ eqToHom (congrArg B.obj hk) = eqToHom (congrArg A.obj hk) ≫ u.f m := by
            rintro k rfl; simp
          rw [haux ((m + 1) - 1) (by omega), ← Category.assoc]
        exact ConcreteCategory.congr_hom hcm y
      have h1 := hhg n x
      have h2 := hhf n (g'.f n x)
      have h3 := congrArg (g.f n) h2
      have hgc := ConcreteCategory.congr_hom (g'.comm n) x
      change g.f n (f.f n (f'.f n (g'.f n x))) - x = _
      have hsplit : g.f n (f.f n (f'.f n (g'.f n x))) - x =
          ((compCM g g').f n x - (idCM E).f n x) + g.f n ((compCM f f').f n (g'.f n x) - (idCM D).f n (g'.f n x)) := by
        change g.f n (f.f n (f'.f n (g'.f n x))) - x =
          (g.f n (g'.f n x) - x) + g.f n (f.f n (f'.f n (g'.f n x)) - g'.f n x)
        rw [map_sub]; abel
      rw [hsplit, h1, h3]
      simp only [LinearMap.add_apply, map_add, ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [hcomm_d D E g n (hf n (g'.f n x))]
      rw [show g'.f (n - 1) (E.d n x) = D.d n (g'.f n x) from hgc.symm]
      have heq_g : ∀ (k : ℤ) (hk : k = n) (z : D.obj k),
          g.f n (eqToHom (congrArg D.obj hk) z) = eqToHom (congrArg E.obj hk) (g.f k z) := by
        rintro k rfl z; simp
      rw [heq_g (n - 1 + 1) (by omega)]
      abel
