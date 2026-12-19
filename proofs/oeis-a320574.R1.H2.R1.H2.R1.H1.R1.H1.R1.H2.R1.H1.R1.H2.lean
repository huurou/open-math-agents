import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Credit: @huurou
-- The D4 normalization and several certificate-soundness lemmas are adapted
-- from @chenyangsu's merged proof proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean
-- (commit 4a8958001e46ec01c28d3bbacac25bc3aa56a65e).
-- The n=16 certificates and compressed factor and branching tables are new.

namespace Swap16

open Finset Equiv

/-! ### Part 1: Color set and D4 symmetry reductions -/

private def colors (n : ℕ) (τ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((τ p.1 : ℤ) - τ p.2) ^ 2)

private def GoodSwap (n : ℕ) (σ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  x ≠ y ∧
  (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
  4 ≤ (colors n (σ * Equiv.swap x y) \ colors n σ).card

private def HasGoodSwap (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, GoodSwap n σ x y

private def CentralSym (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, (σ i.rev).val = n - 1 - (σ i).val

private lemma centralSym_of_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) : CentralSym n σ := by
  intro i
  have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => (τ i.rev).val) h
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev] at h1
  omega

private lemma centralSym_rev_mul {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * (Fin.revPerm * σ) * Fin.revPerm = Fin.revPerm * σ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  calc Fin.revPerm * (Fin.revPerm * σ) * Fin.revPerm
      = (Fin.revPerm * Fin.revPerm) * (σ * Fin.revPerm) := by group
    _ = σ * Fin.revPerm := by rw [hrr, one_mul]
    _ = (Fin.revPerm * Fin.revPerm) * (σ * Fin.revPerm) := by rw [hrr, one_mul]
    _ = Fin.revPerm * (Fin.revPerm * σ * Fin.revPerm) := by group
    _ = Fin.revPerm * σ := by rw [h]

private lemma centralSym_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * σ⁻¹ * Fin.revPerm = σ⁻¹ := by
  have hrr : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp
  have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
    inv_eq_of_mul_eq_one_right hrr
  calc Fin.revPerm * σ⁻¹ * Fin.revPerm
      = Fin.revPerm⁻¹ * σ⁻¹ * Fin.revPerm⁻¹ := by rw [hinv]
    _ = (Fin.revPerm * σ * Fin.revPerm)⁻¹ := by group
    _ = σ⁻¹ := by rw [h]

private lemma colors_rev_mul (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    colors n (Fin.revPerm * τ) = colors n τ := by
  ext d
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have h1 : (τ p.1).val < n := (τ p.1).isLt
    have h2 : (τ p.2).val < n := (τ p.2).isLt
    have hc1 : (((n - ((τ p.1).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.1).val : ℤ) := by omega
    have hc2 : (((n - ((τ p.2).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.2).val : ℤ) := by omega
    rw [hc1, hc2]
    ring
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    have h1 : (τ p.1).val < n := (τ p.1).isLt
    have h2 : (τ p.2).val < n := (τ p.2).isLt
    have hc1 : (((n - ((τ p.1).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.1).val : ℤ) := by omega
    have hc2 : (((n - ((τ p.2).val + 1) : ℕ) : ℤ)) = (n : ℤ) - 1 - ((τ p.2).val : ℤ) := by omega
    rw [hc1, hc2]
    ring

private lemma colors_inv (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    colors n τ⁻¹ = colors n τ := by
  ext d
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hab ⊢
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hab (τ⁻¹.injective h)) with hlt | hgt
    · refine ⟨(τ⁻¹ a, τ⁻¹ b), hlt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      ring
    · refine ⟨(τ⁻¹ b, τ⁻¹ a), hgt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      ring
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at hab ⊢
    rcases lt_or_gt_of_ne (fun h => ne_of_lt hab (τ.injective h)) with hlt | hgt
    · refine ⟨(τ a, τ b), hlt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      ring
    · refine ⟨(τ b, τ a), hgt, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      ring

private lemma hasGoodSwap_rev_mul {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : HasGoodSwap n (Fin.revPerm * σ)) : HasGoodSwap n σ := by
  obtain ⟨x, y, hxy, hrev, hcard⟩ := h
  refine ⟨x, y, hxy, hrev, ?_⟩
  rw [mul_assoc, colors_rev_mul, colors_rev_mul] at hcard
  exact hcard

private lemma hasGoodSwap_inv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ)
    (h : HasGoodSwap n σ⁻¹) : HasGoodSwap n σ := by
  obtain ⟨x, y, hxy, hrev, hcard⟩ := h
  refine ⟨σ⁻¹ x, σ⁻¹ y, fun heq => hxy (σ⁻¹.injective heq), ?_, ?_⟩
  · intro i hi hri
    have hcomm_sig : ∀ u : Fin n, (σ u).rev = σ u.rev := fun u => by
      have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ u.rev) hsym
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] at h1
      exact h1
    have hsi : σ i = x ∨ σ i = y := by
      rcases hi with rfl | rfl <;> simp
    have hsri : (σ i).rev = x ∨ (σ i).rev = y := by
      rw [hcomm_sig]
      rcases hri with h1 | h1 <;> [left; right] <;> [rw [h1]; rw [h1]] <;> simp
    exact hrev (σ i) hsi hsri
  · have hswap : (σ * Equiv.swap (σ⁻¹ x) (σ⁻¹ y))⁻¹ = σ⁻¹ * Equiv.swap x y := by
      ext t
      simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
      by_cases htx : t = x
      · subst htx; simp
      · by_cases hty : t = y
        · subst hty; simp
        · have h1 : σ⁻¹ t ≠ σ⁻¹ x := fun e => htx (σ⁻¹.injective e)
          have h2 : σ⁻¹ t ≠ σ⁻¹ y := fun e => hty (σ⁻¹.injective e)
          simp [Equiv.swap_apply_of_ne_of_ne, htx, hty, h1, h2]
    rw [← colors_inv n (σ * Equiv.swap (σ⁻¹ x) (σ⁻¹ y)), ← colors_inv n σ, hswap]
    exact hcard

private lemma wlog_d4 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (σ : Equiv.Perm (Fin n))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ)
    (hmain : ∀ τ : Equiv.Perm (Fin n), CentralSym n τ →
      (τ ⟨0, by omega⟩).val < n / 2 →
      (τ ⟨0, by omega⟩).val ≤ (τ⁻¹ ⟨0, by omega⟩).val →
      (τ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - (τ ⟨0, by omega⟩).val →
      HasGoodSwap n τ) : HasGoodSwap n σ := by
  let a := min (σ ⟨0, by omega⟩).val (n - 1 - (σ ⟨0, by omega⟩).val)
  let b := min (σ⁻¹ ⟨0, by omega⟩).val (n - 1 - (σ⁻¹ ⟨0, by omega⟩).val)
  suffices hstep : ∀ ρ : Equiv.Perm (Fin n), Fin.revPerm * ρ * Fin.revPerm = ρ →
      min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) ≤
      min (ρ⁻¹ ⟨0, by omega⟩).val (n - 1 - (ρ⁻¹ ⟨0, by omega⟩).val) →
      HasGoodSwap n ρ by
    by_cases hab : a ≤ b
    · exact hstep σ hsym hab
    · apply hasGoodSwap_inv hsym
      apply hstep σ⁻¹ (centralSym_inv hsym)
      simp only [inv_inv]
      dsimp only [a, b] at hab
      omega
  intro ρ hρsym hρle
  have hρ_inv_rev : ∀ u : Fin n, (((Fin.revPerm * ρ : Equiv.Perm (Fin n))⁻¹) u).val = n - 1 - (ρ⁻¹ u).val := by
    intro u
    have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
      inv_eq_of_mul_eq_one_right (by ext i; simp)
    have h1 : ((Fin.revPerm * ρ : Equiv.Perm (Fin n))⁻¹) u = ρ⁻¹ u.rev := by
      rw [mul_inv_rev, hinv, Equiv.Perm.mul_apply, Fin.revPerm_apply]
    rw [h1]
    exact centralSym_of_eq (centralSym_inv hρsym) u
  by_cases hlt : (ρ ⟨0, by omega⟩).val < n / 2
  · have hmin1 : min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) = (ρ ⟨0, by omega⟩).val := by
      obtain ⟨m, rfl⟩ := heven; omega
    rw [hmin1] at hρle
    have hleL := le_trans hρle (Nat.min_le_left _ _)
    have hleR := le_trans hρle (Nat.min_le_right _ _)
    have hlt1 := (ρ⁻¹ ⟨0, by omega⟩).isLt
    exact hmain ρ (centralSym_of_eq hρsym) hlt hleL (by omega)
  · apply hasGoodSwap_rev_mul
    let τ := Fin.revPerm * ρ
    have hτ0 : (τ ⟨0, by omega⟩).val = n - 1 - (ρ ⟨0, by omega⟩).val := by
      simp only [τ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]; omega
    have hτ0_lt : (τ ⟨0, by omega⟩).val < n / 2 := by
      obtain ⟨m, rfl⟩ := heven; have := (ρ ⟨0, by omega⟩).isLt; omega
    have hτ_inv0 : (τ⁻¹ ⟨0, by omega⟩).val = n - 1 - (ρ⁻¹ ⟨0, by omega⟩).val := hρ_inv_rev ⟨0, by omega⟩
    have hmin1 : min (ρ ⟨0, by omega⟩).val (n - 1 - (ρ ⟨0, by omega⟩).val) = (τ ⟨0, by omega⟩).val := by
      obtain ⟨m, rfl⟩ := heven; have := (ρ ⟨0, by omega⟩).isLt; omega
    rw [hmin1] at hρle
    have hleL := le_trans hρle (Nat.min_le_left _ _)
    have hleR := le_trans hρle (Nat.min_le_right _ _)
    have hle1 := (ρ⁻¹ ⟨0, by omega⟩).isLt
    exact hmain τ (centralSym_of_eq (centralSym_rev_mul hρsym)) hτ0_lt (by omega) (by omega)

/-! ### Part 2: Pure Nat certificate verifier and soundness proof -/

private def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

private def sqDist (a b c d : Nat) : Nat :=
  absDiff a b * absDiff a b + absDiff c d * absDiff c d

private lemma sqDist_comm (a b c d : Nat) : sqDist a b c d = sqDist b a d c := by
  have habs : ∀ x y : Nat, absDiff x y = absDiff y x := fun x y => by
    unfold absDiff; split_ifs <;> omega
  unfold sqDist
  rw [habs a b, habs c d]

private lemma sqDist_cast_eq (a b c d : Nat) :
    (sqDist a b c d : ℤ) = ((a : ℤ) - b) ^ 2 + ((c : ℤ) - d) ^ 2 := by
  have hsq : ∀ x y : Nat, ((absDiff x y : Nat) : ℤ) * ((absDiff x y : Nat) : ℤ) = ((x : ℤ) - y) ^ 2 := by
    intro x y
    unfold absDiff
    split_ifs with h
    · have h1 : ((y - x : Nat) : ℤ) = (y : ℤ) - x := by omega
      rw [h1]; ring
    · have h1 : ((x - y : Nat) : ℤ) = (x : ℤ) - y := by omega
      rw [h1]; ring
  unfold sqDist
  push_cast
  rw [hsq a b, hsq c d]

private lemma absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split_ifs <;> omega

private lemma absDiff_lt {n a b : Nat} (ha : a < n) (hb : b < n) : absDiff a b < n := by
  unfold absDiff
  split_ifs <;> omega

-- Possible old legs: two fixed rooks, one fixed and one free, or two free rooks.
private def gapTo (xs : List Nat) (i a : Nat) : Bool :=
  xs.any (fun j => absDiff i j == a)

private def possibleLegs (fixed : List (Nat × Nat)) (fc fv : List Nat) (a b : Nat) : Bool :=
  (fixed.any (fun p => fixed.any (fun q => absDiff p.1 q.1 == a && absDiff p.2 q.2 == b))) ||
  ((fixed.any (fun p => gapTo fc p.1 a && gapTo fv p.2 b)) ||
    ((fc.any (fun i => gapTo fc i a)) && (fv.any (fun j => gapTo fv j b))))

-- Each distance has at most four ordered pairs of positive legs <16.
-- Store each pair in one byte and each distance within a 32-bit field.
private def factorTable16 : Array Nat := #[
  21678099889521391879230787822611345290969076003679708097981579773867921034309306006460130735070560721284496168714436304831623674337866237280020481831676499595705204520346911926355112247773031584840193576262934232814676656914131838374021415207458388162277220095223317379014420267532288,
  50183644050297741699073407397228658587471448790759168563317704720087372715748414941820780334317451363992429214230732329057178416013573173317053348937708389494294978325914488941287344381267141661099976697689783312637732492940332009433347907317204030028737846800349955781566769458577476,
  422108805005506328255418834103356965944282150211687591765854918885962907181327443461472783292047401408626003198634247213972189049548027367084573823416317712740238629757760097821106899525499590572947044211727851803926497322330567163231894533726878690181120,
  1650387611798699506438562233919426047172501072605022810653391639732400869552174066028671517381822057057392785285048011459362946349873580990973436280856383250948780180178588282993445301953492076590129315127949336457682808629898787898379336721733700861220937873476801099512094663887024029696,
  62565619254099106099844017523171017524913548846211427721984308873135167945157562524621601293427396668768004128797671149485908279969603695406405193013426138945568516212259640644181958162733779091551665763571368945342141768059337220276145435065129132176983469816630869262759179772231816,
  8675103127148079831980567223524947242609449952126350637752698567341778724797076697723252234828219094787516201148305190853183570877245289689282469511646008811196228733171774299773751112528347502278311542661218164991894564709138838881586949328176434372,
  3603894038370934900900698539736597402602828459077519591013250053996187674383275559956260933000520794959845037580921412252271968149878709739093731764243383552408382956494173869997944776254074211257151802947882333737099577572647039765255037216869847609472804510128080299226066049073921654784,
  45941970319585101029661329683132167303545251693708389759315509746608606316395487567610667767744677944987489542902988867770038493720960837879651071145338934492071012036567031907382919594101859791737097236471769094845888139361888604454203682129062569072652189696,
  797165887843405390709902008725782699628133076026648518761828934356850983153708452596082765405024877095174856313085526324979721471542960155097105258438207617485639828015855520508562727716389573564602010042368,
  110897752993548045645531165461847518732674619625662365772561588792499976989270679515875021399297941433952333023138492451233334997059406019609192487061261844682556922971004114612243664508746149775840957765343701158328720087518330192874893660377067342730228375139038923876238857433252044,
  1407516210881288918313569973988317287303501315094671059864700610123878545596201095521658567200647282238769847858257817992582694287601884311150159438592626735941065113961621314847110984749793219184552417977507139361454222872776823209138487927229985209712640,
  3066114125781221737041463197481374951608482168685120808431211095071067191740314172215152301938978268672520835171487841073127108849541385273099686910350156096052540735488,
  122479632626740905034640498170706769057944489910884894203602391090484323750229100683860552351884509184,
  89791737594336013488597988752422996161621183575359488,
  4703919738795935662080]

private def factors16 (d : Nat) : List (Nat × Nat) :=
  let word := ((factorTable16[d / 32]?.getD 0) >>> (32*(d%32))) % 4294967296
  [0,1,2,3].filterMap (fun i =>
    let byte := (word >>> (8*i)) % 256
    if byte == 0 then none else some (byte % 16, byte / 16))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem factors16_complete : ∀ a b : Fin 16, a.val = 0 ∨ b.val = 0 ∨
    (a.val, b.val) ∈ factors16 (a.val*a.val+b.val*b.val) := by decide +kernel

-- Use a padded row width of 32, so a cell (r,c) has bit index 32*r+c.
-- Include every fixed rook and every free-row/free-column combination.
private def allBits {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x ||| allBits f xs

private lemma allBits_has {α : Type} (f : α → Nat) {xs : List α} {x : α} {k : Nat}
    (hx : x ∈ xs) (hk : (f x).testBit k = true) : (allBits f xs).testBit k = true := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [allBits, hk]
    · simp [allBits, ih hmem]

private lemma oneBit {k : Nat} : (1 <<< k).testBit k = true := by simp

private def occupancy16 (fixed : List (Nat × Nat)) (fc fv : List Nat) : Nat :=
  allBits (fun t => 1 <<< (32*t.1+t.2)) fixed |||
  allBits (fun r => (allBits (fun c => 1 <<< c) fv) <<< (32*r)) fc

private def maskLegs (mask a b : Nat) : Bool :=
  ((mask >>> (32*a+b)) &&& mask != 0) || ((mask >>> (32*a-b)) &&& mask != 0)

private def rootUpTo : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, k => if k == (n+1)*(n+1) then n+1 else rootUpTo n k

private lemma rootUpTo_square {n b : Nat} (hb : b ≤ n) : rootUpTo n (b*b) = b := by
  induction n with
  | zero =>
    have hb0 : b = 0 := by omega
    subst b
    rfl
  | succ n ih =>
    by_cases h : b = n+1
    · subst b; simp [rootUpTo]
    · have hlt : b < n+1 := by omega
      have hne : b*b ≠ (n+1)*(n+1) := ne_of_lt (Nat.mul_self_lt_mul_self hlt)
      simp [rootUpTo, hne, ih (by omega)]
-- A positive horizontal gap a determines at most one nonnegative vertical gap
-- in a representation d = a*a + b*b. Only those representations need checking.
private def notInPossible (n : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (d : Nat) : Bool :=
  if n == 16 then
    (factors16 d).all (fun t => !(maskLegs (occupancy16 fixed fc fv) t.1 t.2))
  else
    (List.range n).all (fun a =>
      let b := rootUpTo n (d - a*a)
      a == 0 || b == 0 || a*a + b*b != d || !(possibleLegs fixed fc fv a b))

private def lookupFixed : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (c, v) :: rest, k => if c == k then some v else lookupFixed rest k

private lemma lookupFixed_mem {fixed : List (Nat × Nat)} {k v : Nat}
    (h : lookupFixed fixed k = some v) : (k, v) ∈ fixed := by
  induction fixed with
  | nil => simp [lookupFixed] at h
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    simp only [lookupFixed] at h
    by_cases hck : c == k
    · rw [if_pos hck] at h
      have hc : c = k := beq_iff_eq.mp hck
      have hw : w = v := Option.some.inj h
      subst hc; subst hw
      exact List.mem_cons.mpr (Or.inl rfl)
    · rw [if_neg hck] at h
      exact List.mem_cons_of_mem _ (ih h)

private def checkLeaf (n : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat)
    (x y u1 v1 u2 v2 u3 v3 u4 v4 : Nat) : Bool :=
  if x == y || x + y == n - 1 || !(u1 < v1 && u2 < v2 && u3 < v3 && u4 < v4) then false
  else
    match lookupFixed fixed x, lookupFixed fixed y,
          lookupFixed fixed u1, lookupFixed fixed v1,
          lookupFixed fixed u2, lookupFixed fixed v2,
          lookupFixed fixed u3, lookupFixed fixed v3,
          lookupFixed fixed u4, lookupFixed fixed v4 with
    | some vx, some vy, some wu1, some wv1, some wu2, some wv2, some wu3, some wv3, some wu4, some wv4 =>
      let sw (t w : Nat) : Nat := if t == x then vy else if t == y then vx else w
      let d1 := sqDist u1 v1 (sw u1 wu1) (sw v1 wv1)
      let d2 := sqDist u2 v2 (sw u2 wu2) (sw v2 wv2)
      let d3 := sqDist u3 v3 (sw u3 wu3) (sw v3 wv3)
      let d4 := sqDist u4 v4 (sw u4 wu4) (sw v4 wv4)
      d1 < d2 && d2 < d3 && d3 < d4 &&
        notInPossible n fixed fc fv d1 &&
        notInPossible n fixed fc fv d2 &&
        notInPossible n fixed fc fv d3 &&
        notInPossible n fixed fc fv d4
    | _, _, _, _, _, _, _, _, _, _ => false

mutual
  private inductive Cert where
    | L (x y u1 v1 u2 v2 u3 v3 u4 v4 : Nat)
    | C (c : Nat) (ch : CertList)
    | V (v : Nat) (ch : CertList)

  private inductive CertList where
    | nil
    | cons (key : Nat) (val : Cert) (tail : CertList)
end

private def CertList.hasKey (k : Nat) : CertList → Bool
  | .nil => false
  | .cons k' _ tail => (k' == k) || tail.hasKey k

mutual
  private def checkCert (n v0 : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) : Cert → Bool
    | .L x y u1 v1 u2 v2 u3 v3 u4 v4 => checkLeaf n fixed fc fv x y u1 v1 u2 v2 u3 v3 u4 v4
    | .C c ch =>
      (c < n) &&
      fc.any (fun x => x == c) &&
      fv.all (fun v => (c < v0 && (v == 0 || v == n - 1)) || ch.hasKey v) &&
      checkColList n v0 c fixed fc fv ch
    | .V v ch =>
      (v < n) &&
      fv.any (fun x => x == v) &&
      fc.all (fun c => (v == 0 && (c < v0 || n - 1 - v0 < c)) || ch.hasKey c) &&
      checkValList n v0 v fixed fc fv ch

  private def checkColList (n v0 c : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons v sub tail =>
      let fc' := fc.filter (fun x => x != c && x != n - 1 - c)
      let fv' := fv.filter (fun x => x != v && x != n - 1 - v)
      checkCert n v0 ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed) fc' fv' sub &&
      checkColList n v0 c fixed fc fv tail

  private def checkValList (n v0 v : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) :
      CertList → Bool
    | .nil => true
    | .cons c sub tail =>
      let fc' := fc.filter (fun x => x != c && x != n - 1 - c)
      let fv' := fv.filter (fun x => x != v && x != n - 1 - v)
      checkCert n v0 ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed) fc' fv' sub &&
      checkValList n v0 v fixed fc fv tail
end

private def Matches (n : Nat) (σ : Equiv.Perm (Fin n))
    (fixed : List (Nat × Nat)) (fc fv : List Nat) : Prop :=
  (∀ p ∈ fixed, ∃ h : p.1 < n, (σ ⟨p.1, h⟩).val = p.2) ∧
  (∀ i : Fin n, (∃ p ∈ fixed, p.1 = i.val) ∨ i.val ∈ fc) ∧
  (∀ i : Fin n, i.val ∈ fc → (σ i).val ∈ fv) ∧
  (∀ i : Fin n, (σ i).val ∈ fv → i.val ∈ fc)

private lemma gapTo_true {xs : List Nat} {i j : Nat} (hj : j ∈ xs) :
    gapTo xs i (absDiff i j) = true := by
  exact List.any_eq_true.mpr ⟨j, hj, by simp⟩

private lemma possibleLegs_true {n : Nat} {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat} (hm : Matches n σ fixed fc fv)
    (i j : Fin n) : possibleLegs fixed fc fv (absDiff i.val j.val)
      (absDiff (σ i).val (σ j).val) = true := by
  have value_eq (p : Nat × Nat) (hp : p ∈ fixed) {k : Fin n} (hk : p.1 = k.val) :
      p.2 = (σ k).val := by
    obtain ⟨h, he⟩ := hm.1 p hp
    rw [← he]
    exact congrArg (fun x => (σ x).val) (Fin.ext hk)
  rcases hm.2.1 i with ⟨p,hp,hi⟩ | hi <;> rcases hm.2.1 j with ⟨q,hq,hj⟩ | hj
  · simp only [possibleLegs, Bool.or_eq_true]
    left
    apply List.any_eq_true.mpr
    refine ⟨p,hp,List.any_eq_true.mpr ⟨q,hq,?_⟩⟩
    simp [hi,hj,value_eq p hp hi,value_eq q hq hj]
  · simp only [possibleLegs, Bool.or_eq_true]
    right
    left
    apply List.any_eq_true.mpr
    refine ⟨p,hp,?_⟩
    rw [hi,value_eq p hp hi]
    simp only [Bool.and_eq_true]
    exact ⟨gapTo_true hj,gapTo_true (hm.2.2.1 j hj)⟩
  · simp only [possibleLegs, Bool.or_eq_true]
    right
    left
    apply List.any_eq_true.mpr
    refine ⟨q,hq,?_⟩
    rw [hj,value_eq q hq hj,absDiff_comm i.val j.val,absDiff_comm (σ i).val (σ j).val]
    simp only [Bool.and_eq_true]
    exact ⟨gapTo_true hi,gapTo_true (hm.2.2.1 i hi)⟩
  · simp only [possibleLegs, Bool.or_eq_true]
    right
    right
    simp only [Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨i.val,hi,gapTo_true hj⟩,
      List.any_eq_true.mpr ⟨(σ i).val,hm.2.2.1 i hi,gapTo_true (hm.2.2.1 j hj)⟩⟩

private lemma occupancy_has_rook {σ : Equiv.Perm (Fin 16)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat} (hm : Matches 16 σ fixed fc fv)
    (i : Fin 16) : (occupancy16 fixed fc fv).testBit (32*i.val+(σ i).val) = true := by
  simp only [occupancy16, Nat.testBit_or, Bool.or_eq_true]
  rcases hm.2.1 i with ⟨p,hp,hi⟩ | hi
  · left
    have hpv : p.2 = (σ i).val := by
      obtain ⟨h,he⟩ := hm.1 p hp
      rw [←he]
      exact congrArg (fun x => (σ x).val) (Fin.ext hi)
    apply allBits_has _ hp
    rw [show p.1 = i.val from hi,show p.2 = (σ i).val from hpv]
    exact oneBit
  · right
    have hcol := allBits_has (fun c => 1 <<< c) (hm.2.2.1 i hi) oneBit
    apply allBits_has _ hi
    rw [Nat.testBit_shiftLeft]
    simp [hcol]

private lemma bit_intersects {m p q k : Nat} (hp : m.testBit p = true) (hq : m.testBit q = true)
    (h : k+p = q) : (m >>> k) &&& m ≠ 0 := by
  intro hz
  have t := congrArg (fun z : Nat => z.testBit p) hz
  simp [Nat.testBit_and,Nat.testBit_shiftRight,h,hp,hq] at t

private lemma maskLegs_true {σ : Equiv.Perm (Fin 16)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat} (hm : Matches 16 σ fixed fc fv)
    (i j : Fin 16) (hij : i.val < j.val) :
    maskLegs (occupancy16 fixed fc fv) (absDiff i.val j.val)
      (absDiff (σ i).val (σ j).val) = true := by
  have hi := occupancy_has_rook hm i
  have hj := occupancy_has_rook hm j
  have hdx : absDiff i.val j.val = j.val-i.val := by simp [absDiff,le_of_lt hij]
  rw [hdx]
  simp only [maskLegs,Bool.or_eq_true,bne_iff_ne]
  by_cases hy : (σ i).val ≤ (σ j).val
  · left
    apply bit_intersects hi hj
    simp [absDiff,hy]
    omega
  · right
    apply bit_intersects hi hj
    simp [absDiff,hy]
    have hiBound := (σ i).isLt
    have hjBound := (σ j).isLt
    omega

private lemma notInPossible_sound {n : Nat} {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat} {d : Nat}
    (hm : Matches n σ fixed fc fv) (hcheck : notInPossible n fixed fc fv d = true) :
    (d : ℤ) ∉ colors n σ := by
  intro hmem
  simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨⟨i,j⟩,hij,hd⟩
  have hsq : sqDist i.val j.val (σ i).val (σ j).val = d := by
    have h1 := sqDist_cast_eq i.val j.val (σ i).val (σ j).val
    exact_mod_cast (h1.trans hd)
  let a := absDiff i.val j.val
  let b := absDiff (σ i).val (σ j).val
  have hai : i.val < j.val := hij
  have hsij : (σ i).val ≠ (σ j).val := fun he => (ne_of_lt hai) (congrArg Fin.val (σ.injective (Fin.ext he)))
  have ha0 : a ≠ 0 := by dsimp [a]; unfold absDiff; split_ifs <;> omega
  have hb0 : b ≠ 0 := by dsimp [b]; unfold absDiff; split_ifs <;> omega
  have hdist : a*a + b*b = d := hsq
  have hsqrt : rootUpTo n (d-a*a) = b := by
    rw [show d-a*a = b*b by omega]
    exact rootUpTo_square (Nat.le_of_lt (absDiff_lt (σ i).isLt (σ j).isLt))
  by_cases hn : n = 16
  · subst n
    have a_lt : a < 16 := absDiff_lt i.isLt j.isLt
    have b_lt : b < 16 := absDiff_lt (σ i).isLt (σ j).isLt
    have hmemb : (a,b) ∈ factors16 d := by
      rw [← hdist]
      exact (factors16_complete ⟨a,a_lt⟩ ⟨b,b_lt⟩).resolve_left ha0 |>.resolve_left hb0
    simp only [notInPossible, beq_self_eq_true, if_true] at hcheck
    have h := List.all_eq_true.mp hcheck (a,b) hmemb
    simp [a,b,maskLegs_true hm i j hij] at h
  · simp only [notInPossible, beq_iff_eq, if_neg hn] at hcheck
    have h := List.all_eq_true.mp hcheck a (List.mem_range.mpr (absDiff_lt i.isLt j.isLt))
    rw [hsqrt, hdist, possibleLegs_true hm i j] at h
    simp [ha0,hb0] at h


private lemma checkLeaf_sound {n : Nat} (heven : Even n) {σ : Equiv.Perm (Fin n)}
    {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {x y u1 v1 u2 v2 u3 v3 u4 v4 : Nat}
    (hm : Matches n σ fixed fc fv)
    (hcheck : checkLeaf n fixed fc fv x y u1 v1 u2 v2 u3 v3 u4 v4 = true) :
    HasGoodSwap n σ := by
  unfold checkLeaf at hcheck
  have hbad : ¬ ((x == y || x + y == n - 1 || !(u1 < v1 && u2 < v2 && u3 < v3 && u4 < v4)) = true) := by
    intro h; rw [if_pos h] at hcheck; simp at hcheck
  rw [if_neg hbad] at hcheck
  have hxne : x ≠ y := by intro h; apply hbad; simp [h]
  have hxrev : x + y ≠ n - 1 := by intro h; apply hbad; simp [h]
  have hlt_u1v1 : u1 < v1 := by by_contra h; apply hbad; simp [h]
  have hlt_u2v2 : u2 < v2 := by by_contra h; apply hbad; simp [h]
  have hlt_u3v3 : u3 < v3 := by by_contra h; apply hbad; simp [h]
  have hlt_u4v4 : u4 < v4 := by by_contra h; apply hbad; simp [h]
  cases hx : lookupFixed fixed x with
  | none => rw [hx] at hcheck; simp at hcheck
  | some vx =>
  rw [hx] at hcheck
  cases hy : lookupFixed fixed y with
  | none => rw [hy] at hcheck; simp at hcheck
  | some vy =>
  rw [hy] at hcheck
  cases hu1 : lookupFixed fixed u1 with
  | none => rw [hu1] at hcheck; simp at hcheck
  | some wu1 =>
  rw [hu1] at hcheck
  cases hv1 : lookupFixed fixed v1 with
  | none => rw [hv1] at hcheck; simp at hcheck
  | some wv1 =>
  rw [hv1] at hcheck
  cases hu2 : lookupFixed fixed u2 with
  | none => rw [hu2] at hcheck; simp at hcheck
  | some wu2 =>
  rw [hu2] at hcheck
  cases hv2 : lookupFixed fixed v2 with
  | none => rw [hv2] at hcheck; simp at hcheck
  | some wv2 =>
  rw [hv2] at hcheck
  cases hu3 : lookupFixed fixed u3 with
  | none => rw [hu3] at hcheck; simp at hcheck
  | some wu3 =>
  rw [hu3] at hcheck
  cases hv3 : lookupFixed fixed v3 with
  | none => rw [hv3] at hcheck; simp at hcheck
  | some wv3 =>
  rw [hv3] at hcheck
  cases hu4 : lookupFixed fixed u4 with
  | none => rw [hu4] at hcheck; simp at hcheck
  | some wu4 =>
  rw [hu4] at hcheck
  cases hv4 : lookupFixed fixed v4 with
  | none => rw [hv4] at hcheck; simp at hcheck
  | some wv4 =>
  rw [hv4] at hcheck
  dsimp only at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, hn1⟩, hn2⟩, hn3⟩, hn4⟩ := hcheck
  obtain ⟨hx_lt, hσx⟩ := hm.1 (x, vx) (lookupFixed_mem hx)
  obtain ⟨hy_lt, hσy⟩ := hm.1 (y, vy) (lookupFixed_mem hy)
  obtain ⟨hu1_lt, hσu1⟩ := hm.1 (u1, wu1) (lookupFixed_mem hu1)
  obtain ⟨hv1_lt, hσv1⟩ := hm.1 (v1, wv1) (lookupFixed_mem hv1)
  obtain ⟨hu2_lt, hσu2⟩ := hm.1 (u2, wu2) (lookupFixed_mem hu2)
  obtain ⟨hv2_lt, hσv2⟩ := hm.1 (v2, wv2) (lookupFixed_mem hv2)
  obtain ⟨hu3_lt, hσu3⟩ := hm.1 (u3, wu3) (lookupFixed_mem hu3)
  obtain ⟨hv3_lt, hσv3⟩ := hm.1 (v3, wv3) (lookupFixed_mem hv3)
  obtain ⟨hu4_lt, hσu4⟩ := hm.1 (u4, wu4) (lookupFixed_mem hu4)
  obtain ⟨hv4_lt, hσv4⟩ := hm.1 (v4, wv4) (lookupFixed_mem hv4)
  let xf : Fin n := ⟨x, hx_lt⟩
  let yf : Fin n := ⟨y, hy_lt⟩
  refine ⟨xf, yf, fun heq => hxne (congrArg Fin.val heq), ?_, ?_⟩
  · intro i hi hri
    obtain ⟨m, rfl⟩ := heven
    rcases hi with rfl | rfl <;> rcases hri with h2 | h2 <;>
      (have hv := congrArg Fin.val h2; simp only [Fin.val_rev, xf, yf] at hv; omega)
  · let sw (t w : Nat) : Nat := if t == x then vy else if t == y then vx else w
    have hsw_eq : ∀ (t : Fin n) (w : Nat), (σ t).val = w →
        ((σ * Equiv.swap xf yf) t).val = sw t.val w := by
      intro t w htw
      simp only [Equiv.Perm.mul_apply, sw]
      by_cases htx : t.val = x
      · have ht : t = xf := Fin.ext htx
        rw [if_pos (beq_iff_eq.mpr htx), ht, Equiv.swap_apply_left]
        exact hσy
      · rw [if_neg (by simp [htx])]
        by_cases hty : t.val = y
        · have ht : t = yf := Fin.ext hty
          rw [if_pos (beq_iff_eq.mpr hty), ht, Equiv.swap_apply_right]
          exact hσx
        · rw [if_neg (by simp [hty]),
            Equiv.swap_apply_of_ne_of_ne (fun e => htx (congrArg Fin.val e))
              (fun e => hty (congrArg Fin.val e))]
          exact htw
    have hmem_col : ∀ (u v wu wv : Nat) (hu_lt : u < n) (hv_lt : v < n),
        u < v → (σ ⟨u, hu_lt⟩).val = wu → (σ ⟨v, hv_lt⟩).val = wv →
        (sqDist u v (sw u wu) (sw v wv) : ℤ) ∈ colors n (σ * Equiv.swap xf yf) := by
      intro u v wu wv hu_lt hv_lt huv hsu hsv
      simp only [colors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(⟨u, hu_lt⟩, ⟨v, hv_lt⟩), huv, ?_⟩
      rw [hsw_eq ⟨u, hu_lt⟩ wu hsu, hsw_eq ⟨v, hv_lt⟩ wv hsv]
      exact (sqDist_cast_eq u v (sw u wu) (sw v wv)).symm
    let d1 : ℤ := (sqDist u1 v1 (sw u1 wu1) (sw v1 wv1) : ℤ)
    let d2 : ℤ := (sqDist u2 v2 (sw u2 wu2) (sw v2 wv2) : ℤ)
    let d3 : ℤ := (sqDist u3 v3 (sw u3 wu3) (sw v3 wv3) : ℤ)
    let d4 : ℤ := (sqDist u4 v4 (sw u4 wu4) (sw v4 wv4) : ℤ)
    have hsub : ({d1, d2, d3, d4} : Finset ℤ) ⊆ colors n (σ * Equiv.swap xf yf) \ colors n σ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_sdiff]
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨hmem_col u1 v1 wu1 wv1 hu1_lt hv1_lt hlt_u1v1 hσu1 hσv1, notInPossible_sound hm hn1⟩
      · exact ⟨hmem_col u2 v2 wu2 wv2 hu2_lt hv2_lt hlt_u2v2 hσu2 hσv2, notInPossible_sound hm hn2⟩
      · exact ⟨hmem_col u3 v3 wu3 wv3 hu3_lt hv3_lt hlt_u3v3 hσu3 hσv3, notInPossible_sound hm hn3⟩
      · exact ⟨hmem_col u4 v4 wu4 wv4 hu4_lt hv4_lt hlt_u4v4 hσu4 hσv4, notInPossible_sound hm hn4⟩
    have hcard_le := Finset.card_le_card hsub
    have hne12 : d1 ≠ d2 := by dsimp [d1, d2, sw]; omega
    have hne13 : d1 ≠ d3 := by dsimp [d1, d3, sw]; omega
    have hne14 : d1 ≠ d4 := by dsimp [d1, d4, sw]; omega
    have hne23 : d2 ≠ d3 := by dsimp [d2, d3, sw]; omega
    have hne24 : d2 ≠ d4 := by dsimp [d2, d4, sw]; omega
    have hne34 : d3 ≠ d4 := by dsimp [d3, d4, sw]; omega
    have hcard4 : ({d1, d2, d3, d4} : Finset ℤ).card = 4 := by
      simp [hne12, hne13, hne14, hne23, hne24, hne34]
    omega

private lemma matches_step {n : Nat} {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) {fixed : List (Nat × Nat)} {fc fv : List Nat}
    (hm : Matches n σ fixed fc fv) {c v : Nat} (hc : c < n) (hσc : (σ ⟨c, hc⟩).val = v) :
    Matches n σ ((c, v) :: (n - 1 - c, n - 1 - v) :: fixed)
      (fc.filter (fun x => x != c && x != n - 1 - c))
      (fv.filter (fun x => x != v && x != n - 1 - v)) := by
  have hc2 : n - 1 - c < n := by omega
  have hσc2 : (σ ⟨n - 1 - c, hc2⟩).val = n - 1 - v := by
    have hrev : (⟨c, hc⟩ : Fin n).rev = ⟨n - 1 - c, hc2⟩ := by ext; simp [Fin.val_rev]; omega
    rw [← hrev, hsym ⟨c, hc⟩, hσc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨hc, hσc⟩
    · rcases List.mem_cons.mp hp' with rfl | hpf
      · exact ⟨hc2, hσc2⟩
      · exact hm.1 p hpf
  · intro i
    by_cases h1 : i.val = c
    · exact Or.inl ⟨(c, v), List.mem_cons.mpr (Or.inl rfl), h1.symm⟩
    · by_cases h2 : i.val = n - 1 - c
      · exact Or.inl ⟨(n - 1 - c, n - 1 - v), List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)), h2.symm⟩
      · rcases hm.2.1 i with ⟨p, hpf, hpi⟩ | hifc
        · exact Or.inl ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpf), hpi⟩
        · exact Or.inr (List.mem_filter.mpr ⟨hifc, by simp [h1, h2]⟩)
  · intro i hi
    rw [List.mem_filter] at hi ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi ⊢
    refine ⟨hm.2.2.1 i hi.1, ?_, ?_⟩
    · intro heq
      have : i = ⟨c, hc⟩ := σ.injective (Fin.ext (heq.trans hσc.symm))
      exact hi.2.1 (congrArg Fin.val this)
    · intro heq
      have : i = ⟨n - 1 - c, hc2⟩ := σ.injective (Fin.ext (heq.trans hσc2.symm))
      exact hi.2.2 (congrArg Fin.val this)
  · intro i hi
    rw [List.mem_filter] at hi ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi ⊢
    refine ⟨hm.2.2.2 i hi.1, ?_, ?_⟩
    · intro heq
      have : i = ⟨c, hc⟩ := Fin.ext heq
      exact hi.2.1 (by rw [this, hσc])
    · intro heq
      have : i = ⟨n - 1 - c, hc2⟩ := Fin.ext heq
      exact hi.2.2 (by rw [this, hσc2])

mutual
  private lemma checkCert_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (fixed : List (Nat × Nat)) (fc fv : List Nat) (cert : Cert)
      (hm : Matches n σ fixed fc fv)
      (hcheck : checkCert n v0 fixed fc fv cert = true) :
      HasGoodSwap n σ := by
    cases cert with
    | L x y u1 v1 u2 v2 u3 v3 u4 v4 =>
      exact checkLeaf_sound heven hm hcheck
    | C c ch =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hc, ⟨x, hmem_fc, hxc⟩⟩, hall⟩, hch⟩ := hcheck
      rw [hxc] at hmem_fc
      let v := (σ ⟨c, hc⟩).val
      have hv_mem : v ∈ fv := hm.2.2.1 ⟨c, hc⟩ hmem_fc
      have hnot_d4 : ¬ (c < v0 ∧ (v = 0 ∨ v = n - 1)) := by
        rintro ⟨hcv0, hv0 | hvn⟩
        · have heq : σ⁻¹ ⟨0, by omega⟩ = ⟨c, hc⟩ := by
            apply σ.injective
            change σ (σ.symm ⟨0, by omega⟩) = σ ⟨c, hc⟩
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hv0.symm
          have : (σ⁻¹ ⟨0, by omega⟩).val = c := congrArg Fin.val heq
          omega
        · have hrev0 : (σ (⟨c, hc⟩ : Fin n).rev).val = 0 := by
            have h1 := hsym ⟨c, hc⟩
            change (σ (⟨c, hc⟩ : Fin n).rev).val = n - 1 - v at h1
            omega
          have heq : σ⁻¹ ⟨0, by omega⟩ = (⟨c, hc⟩ : Fin n).rev := by
            apply σ.injective
            change σ (σ.symm ⟨0, by omega⟩) = σ (⟨c, hc⟩ : Fin n).rev
            rw [Equiv.apply_symm_apply]
            exact Fin.ext hrev0.symm
          have : (σ⁻¹ ⟨0, by omega⟩).val = n - 1 - c := by
            simp only [heq, Fin.val_rev, Fin.val_mk]; omega
          omega
      have hkey : ch.hasKey v = true := (hall v hv_mem).resolve_left hnot_d4
      exact checkColList_sound n v0 heven σ hsym hn hd4 c fixed fc fv ch hm hch hkey rfl
    | V v ch =>
      simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨⟨hv, ⟨y, hmem_fv, hyv⟩⟩, hall⟩, hch⟩ := hcheck
      rw [hyv] at hmem_fv
      let cf := σ⁻¹ ⟨v, hv⟩
      have hσcf : (σ cf).val = v := by simp [cf]
      have hcfc : cf.val ∈ fc := hm.2.2.2 cf (by rw [hσcf]; exact hmem_fv)
      have hnot_d4 : ¬ (v = 0 ∧ (cf.val < v0 ∨ n - 1 - v0 < cf.val)) := by
        rintro ⟨hv0, hbad⟩
        have hcf0 : cf = σ⁻¹ ⟨0, by omega⟩ := by
          dsimp [cf]; congr 1; exact Fin.ext hv0
        rw [hcf0] at hbad
        omega
      have hkey : ch.hasKey cf.val = true := (hall cf.val hcfc).resolve_left hnot_d4
      exact checkValList_sound n v0 heven σ hsym hn hd4 v fixed fc fv ch hm hch cf.isLt hkey hσcf

  private lemma checkColList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (c : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkColList n v0 c fixed fc fv ch = true)
      {hc : c < n} {v : Nat} (hkey : ch.hasKey v = true) (hσc : (σ ⟨c, hc⟩).val = v) :
      HasGoodSwap n σ := by
    cases ch with
    | nil => simp [CertList.hasKey] at hkey
    | cons v' sub tail =>
      simp only [checkColList, Bool.and_eq_true] at hch
      simp only [CertList.hasKey, Bool.or_eq_true, beq_iff_eq] at hkey
      rcases hkey with rfl | htail
      · exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hc hσc) hch.1
      · exact checkColList_sound n v0 heven σ hsym hn hd4 c fixed fc fv tail
          hm hch.2 htail hσc

  private lemma checkValList_sound (n v0 : Nat) (heven : Even n) (σ : Equiv.Perm (Fin n))
      (hsym : CentralSym n σ) (hn : 2 ≤ n)
      (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0)
      (v : Nat) (fixed : List (Nat × Nat)) (fc fv : List Nat) (ch : CertList)
      (hm : Matches n σ fixed fc fv)
      (hch : checkValList n v0 v fixed fc fv ch = true)
      {c : Nat} (hc : c < n) (hkey : ch.hasKey c = true) (hσc : (σ ⟨c, hc⟩).val = v) :
      HasGoodSwap n σ := by
    cases ch with
    | nil => simp [CertList.hasKey] at hkey
    | cons c' sub tail =>
      simp only [checkValList, Bool.and_eq_true] at hch
      simp only [CertList.hasKey, Bool.or_eq_true, beq_iff_eq] at hkey
      rcases hkey with rfl | htail
      · exact checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ sub
          (matches_step hsym hm hc hσc) hch.1
      · exact checkValList_sound n v0 heven σ hsym hn hd4 v fixed fc fv tail
          hm hch.2 hc htail hσc
end

private lemma matches_init {n v0 : Nat} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hsym : CentralSym n σ) (h0 : (σ ⟨0, by omega⟩).val = v0) :
    Matches n σ [(0, v0), (n - 1, n - 1 - v0)]
      ((List.range n).filter (fun x => x != 0 && x != n - 1))
      ((List.range n).filter (fun x => x != v0 && x != n - 1 - v0)) := by
  have hm0 : Matches n σ [] (List.range n) (List.range n) := by
    refine ⟨fun _ h => by simp at h, fun i => Or.inr (List.mem_range.mpr i.isLt),
      fun i _ => List.mem_range.mpr (σ i).isLt, fun i _ => List.mem_range.mpr i.isLt⟩
  simpa using matches_step hsym hm0 (c := 0) (v := v0) (by omega) h0

private lemma solve_v0 (n v0 : Nat) (heven : Even n) (hn : 2 ≤ n) (cert : Cert)
    (hcert : checkCert n v0 [(0, v0), (n - 1, n - 1 - v0)]
      ((List.range n).filter (fun x => x != 0 && x != n - 1))
      ((List.range n).filter (fun x => x != v0 && x != n - 1 - v0)) cert = true)
    (σ : Equiv.Perm (Fin n)) (hsym : CentralSym n σ)
    (h0 : (σ ⟨0, by omega⟩).val = v0)
    (hd4 : v0 ≤ (σ⁻¹ ⟨0, by omega⟩).val ∧ (σ⁻¹ ⟨0, by omega⟩).val ≤ n - 1 - v0) :
    HasGoodSwap n σ :=
  checkCert_sound n v0 heven σ hsym hn hd4 _ _ _ cert (matches_init hn hsym h0) hcert

/-! ### Part 3: Pruned certificates for n = 16 -/


private def packed (p : Nat) : Cert := .L (p % 16) (p / 16 % 16) (p / 256 % 16) (p / 4096 % 16) (p / 65536 % 16) (p / 1048576 % 16) (p / 16777216 % 16) (p / 268435456 % 16) (p / 4294967296 % 16) (p / 68719476736 % 16)
-- Postorder encoding: each word stores its tag (leaf, column, or value),
-- branch key, and either ten leaf coordinates or the branching coordinate
-- and number of children. The decoded tree is checked by checkCert.
private def takeCerts : Nat → List (Nat × Cert) → CertList × List (Nat × Cert)
  | 0, stk => (.nil, stk)
  | _+1, [] => (.nil, [])
  | n+1, (k,c)::stk =>
    let (ch, rest) := takeCerts n stk
    (.cons k c ch, rest)

private def decodeWord (stk : List (Nat × Cert)) (w : Nat) : List (Nat × Cert) :=
  let tag := w % 4
  let key := w / 4 % 16
  let data := w / 64
  if tag == 0 then (key, packed data)::stk
  else
    let (ch, rest) := takeCerts (data / 16) stk
    let coordinate := data % 16
    (key, if tag == 1 then .C coordinate ch else .V coordinate ch)::rest

private def decode (words : List Nat) : Cert :=
  ((words.foldl decodeWord []).head?).map Prod.snd |>.getD (packed 0)

private lemma checkedC {n v0 c : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat} {ch : CertList}
    (cover : ((c < n) && fc.any (fun x => x == c) &&
      fv.all (fun v => (c < v0 && (v == 0 || v == n - 1)) || ch.hasKey v)) = true)
    (checked : checkColList n v0 c fixed fc fv ch = true) :
    checkCert n v0 fixed fc fv (.C c ch) = true := by
  simp only [checkCert, Bool.and_eq_true] at cover ⊢
  exact ⟨cover, checked⟩

private lemma checkedV {n v0 v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat} {ch : CertList}
    (cover : ((v < n) && fv.any (fun x => x == v) &&
      fc.all (fun c => (v == 0 && (c < v0 || n - 1 - v0 < c)) || ch.hasKey c)) = true)
    (checked : checkValList n v0 v fixed fc fv ch = true) :
    checkCert n v0 fixed fc fv (.V v ch) = true := by
  simp only [checkCert, Bool.and_eq_true] at cover ⊢
  exact ⟨cover, checked⟩

private lemma checkedCCons {n v0 c v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {sub : Cert} {tail : CertList}
    (head : checkCert n v0 ((c,v)::(n-1-c,n-1-v)::fixed)
      (fc.filter (fun x => x != c && x != n-1-c))
      (fv.filter (fun x => x != v && x != n-1-v)) sub = true)
    (rest : checkColList n v0 c fixed fc fv tail = true) :
    checkColList n v0 c fixed fc fv (.cons v sub tail) = true := by
  simp only [checkColList, Bool.and_eq_true]
  exact ⟨head,rest⟩

private lemma checkedVCons {n v0 c v : Nat} {fixed : List (Nat × Nat)} {fc fv : List Nat}
    {sub : Cert} {tail : CertList}
    (head : checkCert n v0 ((c,v)::(n-1-c,n-1-v)::fixed)
      (fc.filter (fun x => x != c && x != n-1-c))
      (fv.filter (fun x => x != v && x != n-1-v)) sub = true)
    (rest : checkValList n v0 v fixed fc fv tail = true) :
    checkValList n v0 v fixed fc fv (.cons c sub tail) = true := by
  simp only [checkValList, Bool.and_eq_true]
  exact ⟨head,rest⟩
private def c0_0_1 : Cert :=
  decode [66763995482164, 66212280890416, 66212280890412, 66212280890408, 66212280890404, 66764129437728, 66764129437724, 66764129437720, 66764129437716, 66779103102992,
  66779103102988, 66488044897328, 66488047240236, 66764003084328, 67039959714852, 67040080874528, 67040080874524, 67040080874520, 67053985205268, 67053985205264, 66488047256588,
  10441, 12417]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_1 : checkCert 16 0 [(1, 1), (14, 14), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c0_0_1 = true := rfl

private def c0_0_24 : Cert :=
  decode [66504221000756, 66504221000752, 66504221000748, 66504221000744, 66504221000740, 66504221000736, 66504221000732, 66504221000728, 66504221000724, 66504220230672,
  66504220492812, 66504153908232, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_24 : checkCert 16 0 [(1, 2), (14, 13), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c0_0_24 = true := rfl

private def c0_0_37 : Cert :=
  decode [66504213677108, 66504221000752, 66211974933548, 66504214463528, 66504221000756, 66764127373356, 66504216544296, 66764127373348, 66504216560672, 66504216560668,
  66504216560664, 66504216560660, 66504216560656, 66504221000712, 10405, 66504214987808, 66504215249948, 66504219706420, 66763735435308, 66503885194280, 66764128159780,
  66503885210656, 66503885210652, 66503885210648, 66503885210644, 66504152597520, 66504220738568, 10393, 66504219968564, 66763802544172, 66503952303144, 66764128421924,
  66764128421920, 66503952319516, 66503952319512, 66503952319508, 66503952319504, 66504219968520, 10389, 66504019674128, 66504086799372, 66231419045896, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_37 : checkCert 16 0 [(1, 3), (14, 12), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c0_0_37 = true := rfl

private def c0_0_80 : Cert :=
  decode [66504213677108, 66212037865520, 66504221000748, 66504214463528, 66504221000756, 66763995482160, 66504214725672, 66504216544292, 66778566232096, 67775594240028,
  66504216560664, 66504214725652, 66504153891852, 66504153908232, 10405, 66212258242592, 66212254047260, 66503885456408, 66503952565268, 66504019690512, 66232559651852,
  66504153891848, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_80 : checkCert 16 0 [(1, 4), (14, 11), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c0_0_80 = true := rfl

private def c0_0_103 : Cert :=
  decode [66744802084916, 66504218133556, 66503482541104, 67002500172844, 66778364643364, 66503482541088, 66503482541084, 66779091863576, 66504213939216, 66504151024652,
  66504153908232, 10417, 66211974933548, 66504218657832, 66504220754996, 66744743626800, 66778566232108, 66778566232100, 66778566232096, 66778566232092, 66212262683672,
  66503683867664, 66779027605516, 66504153908232, 10405, 66212258242592, 66236853640220, 66504219706420, 66503885194288, 66503885456428, 66778767558692, 66503885194272,
  66778767558684, 66503885210648, 66503885456400, 66504152597516, 66504153908232, 10393, 66503952581652, 66233633148944, 66504086799412, 66504086258736, 66504086783020,
  66779094452260, 66504086520864, 66504086520860, 66779094452248, 66504086782992, 66504086537228, 66504086537224, 10381, 66231419045896, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_103 : checkCert 16 0 [(1, 5), (14, 10), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] c0_0_103 = true := rfl

private def c0_0_156 : Cert :=
  decode [66197127132212, 66744601020468, 66727622248496, 67002500172844, 66212275990568, 62656051689504, 58258001245212, 66779091863572, 66779033143312, 66779035994124,
  66470997656584, 10417, 66211974933548, 66504218657844, 66200348357680, 66503616758828, 66503616775208, 66200469517344, 66503616758812, 66504151548948, 58807757059088,
  66504151548940, 66470997935112, 10409, 66504221000740, 66237927383072, 66504219444276, 66778700482608, 66503818085420, 66236450987048, 66503818101792, 66503818101788,
  66778700449812, 66779034454032, 66504152335372, 66470997935112, 10397, 66503885472792, 66504221000756, 66695409993776, 66695409961004, 66234439177256, 66778834667552,
  66778834667548, 66778834438164, 66778834438160, 66778834667532, 66470997935112, 10389, 66233633148944, 66453818049588, 66729769732144, 66453817787436, 66232425909288,
  66729769699360, 66453817787420, 66778968885268, 66778968655888, 66453817803788, 66453688288264, 10381, 66231419045896, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_156 : checkCert 16 0 [(1, 6), (14, 9), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] c0_0_156 = true := rfl

private def c0_0_219 : Cert :=
  decode [66744735238196, 66181020987440, 66504218395700, 67294491054128, 67260131315756, 66504216544296, 67260131315748, 66504216544280, 67260131315732, 66504153891856,
  66504153891852, 66470997935112, 10413, 66503617020968, 66504221000756, 66744800020528, 66778566232108, 66504216544296, 66778566232100, 66504153891864, 66778566232084,
  66779033929744, 66504153891852, 66470997935112, 10405, 66504219182112, 66503818363932, 66504221000756, 66744408082480, 66678230091820, 66504216544296, 66778767558692,
  66504153891864, 66778767558676, 66778767329296, 66504153891852, 66470997935112, 10393, 66503952565268, 66436638180368, 66453818049548, 66470997918728, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_219 : checkCert 16 0 [(1, 7), (14, 8), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] c0_0_219 = true := rfl

private def c0_0_262 : Cert :=
  decode [66197127132212, 66181137969200, 66503549912116, 66710442379312, 66199215895596, 66199395775528, 66504216544292, 62930929596440, 66504216544276, 66504153891856,
  66470997918732, 66470995313672, 10413, 66503617020968, 66504220738612, 66744800020528, 66197248291884, 66778566232104, 66504216544292, 66504153891864, 66504216544276,
  66779033929744, 66470997918732, 66470997935112, 10405, 66503751255072, 66504221000732, 66503885456408, 66419458311188, 66436638180368, 66453818049548, 66470997918728, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_262 : checkCert 16 0 [(1, 8), (14, 7), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] c0_0_262 = true := rfl

private def c0_0_296 : Cert :=
  decode [66231419045888]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_296 : checkCert 16 0 [(2, 1), (13, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_296 = true := rfl

private def c0_0_297 : Cert :=
  decode [66453817787444, 66232425434160, 66232425434156, 66232425434152, 66453817787424, 66729769699356, 66778968885268, 66453817787408, 66453688288268, 66453688288264, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_297 : checkCert 16 0 [(3, 1), (12, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_297 = true := rfl

private def c0_0_308 : Cert :=
  decode [66436638196788, 66233431822384, 66712589830188, 66233431822376, 66436637918240, 66778901776412, 66778901776404, 66436508419088, 66436508419084, 66470733939720, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_308 : checkCert 16 0 [(4, 1), (11, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_308 = true := rfl

private def c0_0_319 : Cert :=
  decode [66419458049076, 66234438915120, 66197248291884, 66419458065448, 66419458049056, 66778834667548, 66419458065428, 66419458049040, 66470666830860, 66470666830856, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_319 : checkCert 16 0 [(5, 1), (10, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_319 = true := rfl

private def c0_0_330 : Cert :=
  decode [66503885472768]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_330 : checkCert 16 0 [(6, 1), (9, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_330 = true := rfl

private def c0_0_331 : Cert :=
  decode [66503818085428, 66236450987056, 66236450987052, 66236450987048, 66503818101792, 66503818101788, 66236450987028, 66503818085392, 66470996362252, 66470996362248, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_331 : checkCert 16 0 [(7, 1), (8, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_331 = true := rfl

private def c0_0_342 : Cert :=
  decode [66504149713972, 68135901994032, 68135901994028, 68135901994024, 66504153629728, 66237860274204, 68135901994004, 66779035731984, 68135901993996, 66470997935112, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_342 : checkCert 16 0 [(8, 1), (7, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_342 = true := rfl

private def c0_0_353 : Cert :=
  decode [67861091194880]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_353 : checkCert 16 0 [(9, 1), (6, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_353 = true := rfl

private def c0_0_354 : Cert :=
  decode [66504147354676, 67517829354544, 67569368962092, 66503616775208, 66503616758816, 67517829354524, 66504151548948, 66503616758800, 66470995575820, 66470995575816, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_354 : checkCert 16 0 [(10, 1), (5, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_354 = true := rfl

private def c0_0_365 : Cert :=
  decode [66504220754996, 67294491054128, 67260131315756, 67260131315752, 67260131315744, 67260131315740, 66778432014356, 66470997656592, 67260131315724, 66470997935112, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_365 : checkCert 16 0 [(11, 1), (4, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_365 = true := rfl

private def c0_0_376 : Cert :=
  decode [66504149451828, 66727619364912, 67002433276972, 67002433276968, 67002433276960, 67002433276956, 67002433276948, 66779033143312, 66779033143308, 66746879608840, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_376 : checkCert 16 0 [(12, 1), (3, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_376 = true := rfl

private def c0_0_387 : Cert :=
  decode [66744735238144]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_387 : checkCert 16 0 [(13, 1), (2, 14), (1, 9), (14, 6), (0, 0), (15, 15)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c0_0_387 = true := rfl

private def c0_0_295 : Cert :=
  .V 1 (.cons 2 c0_0_296 (.cons 3 c0_0_297 (.cons 4 c0_0_308 (.cons 5 c0_0_319 (.cons 6 c0_0_330 (.cons 7 c0_0_331 (.cons 8 c0_0_342 (.cons 9 c0_0_353 (.cons 10 c0_0_354 (.cons 11
  c0_0_365 (.cons 12 c0_0_376 (.cons 13 c0_0_387 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_295 : checkCert 16 0 [(1, 9), (14, 6), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] c0_0_295 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h0_0_296 (checkedVCons h0_0_297 (checkedVCons h0_0_308 (checkedVCons h0_0_319 (checkedVCons h0_0_330 (checkedVCons h0_0_331 (checkedVCons h0_0_342 (checkedVCons
  h0_0_353 (checkedVCons h0_0_354 (checkedVCons h0_0_365 (checkedVCons h0_0_376 (checkedVCons h0_0_387 (by rfl)))))))))))))

private def c0_0_388 : Cert :=
  decode [66744735238196, 66181137969200, 66504147092532, 66761713780784, 66779092125740, 67260131315748, 67260131315744, 67260131315740, 66778432014360, 66779033405456,
  67260131315724, 66470995313672, 10413, 67586280395816, 66504149451828, 66744735238192, 67861091194924, 67861091194916, 66778566232096, 66778566232092, 66778566232088,
  66779033929744, 66470997656588, 66746353977352, 10405, 66237927383072, 66236853640220, 66402278179892, 66744408082480, 66402278179884, 66778767558692, 66778767558688,
  66402278179868, 66778767558680, 66778767329296, 66470599721996, 66470599721992, 10393, 66234439177236, 66233449320464, 66232438492172, 66231419045896, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_388 : checkCert 16 0 [(1, 10), (14, 5), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] c0_0_388 = true := rfl

private def c0_0_431 : Cert :=
  decode [66487100916788, 66487103800372, 66486902981680, 66487101178920, 66778364643364, 67002433276960, 66487103783964, 66487103783960, 66487101178900, 66470930285580,
  66470931072008, 10417, 67311469596716, 66469857330228, 67586280395824, 66487102997544, 66487102997540, 66487102997536, 66487102997532, 66487102997528, 66486974284820,
  66470931072012, 66470931072008, 10409, 66469857330228, 66761847998512, 66487101965352, 67861091194916, 67861091194912, 67861091194908, 66487103800344, 66487101965332,
  66470931072012, 66470931072008, 10405, 66469922358324, 66504147878960, 61838406196264, 61838741740580, 66503750992928, 66503750992924, 66503750976536, 66779035994132,
  66470996100108, 66470996100104, 10401, 66469458871348, 66385098310704, 66236450987048, 66236450987044, 66385098327072, 66385098327068, 66385098310680, 66778700220436,
  66470532613132, 66470532613128, 10397, 66402211595288, 66419391464468, 66436571333648, 66453751202828, 66470931072008, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_431 : checkCert 16 0 [(1, 11), (14, 4), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c0_0_431 = true := rfl

private def c0_0_494 : Cert :=
  decode [66487100916788, 66486902981680, 66486970090548, 66486835872812, 66486835872808, 66486835872804, 66486835872800, 66486835872796, 66486835872792, 66486973236244,
  66486973236240, 66470931072008, 10413, 66487101703208, 66486970090548, 66761979889708, 66196011447336, 66196011447332, 66487103800352, 66487103800348, 66487103800344,
  66486974284820, 66486974284816, 66470931072008, 10405, 66487102227488, 66486638740508, 66469525980212, 66761587951660, 66196174435368, 66778767558692, 66402278196256,
  66402278196252, 66402278196248, 66402148680724, 66470599722000, 66470599721992, 10393, 66419324355636, 66195994670124, 66419458065448, 66778834667556, 66196174550048,
  66419458065436, 66419458065432, 66419328549908, 66419328549904, 66470666830856, 10389, 66436571333648, 66453751202828, 66470931072008, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_494 : checkCert 16 0 [(1, 12), (14, 3), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c0_0_494 = true := rfl

private def c0_0_547 : Cert :=
  decode [66486970090548, 66486902981680, 66487104062508, 66487101703208, 66487104062500, 66486571631648, 66486638740508, 66486705849368, 66486772958228, 66436638196752,
  66453818065932, 66470931072008, 12354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_547 : checkCert 16 0 [(1, 13), (14, 2), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c0_0_547 = true := rfl

private def c0_0_560 : Cert :=
  decode [66486970090548, 66213241665584, 66486902457392, 66486969041964, 66486970090536, 66486970090532, 66486970090528, 66486970090524, 66486968534040, 66486772958228,
  66486840067088, 66486906651660, 10414, 57708245431336, 66486902457392, 66486970090540, 66486970090536, 66486970090532, 66486970090528, 66487102489628, 66486705849368,
  66486772433940, 66486839542800, 66486906651660, 10406, 57708124271648, 57708124271644, 57708124271640, 66486902981680, 66487101441068, 66486974284840, 66487101965348,
  66487102227488, 66487102489628, 66486705849368, 66486772450324, 66487103259664, 66486907175948, 10390, 57691011511312, 66486974284812, 66486974284808, 12417]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0_560 : checkCert 16 0 [(1, 14), (14, 1), (0, 0), (15, 15)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c0_0_560 = true := rfl

private def c0_0 : Cert :=
  .C 1 (.cons 1 c0_0_1 (.cons 2 c0_0_24 (.cons 3 c0_0_37 (.cons 4 c0_0_80 (.cons 5 c0_0_103 (.cons 6 c0_0_156 (.cons 7 c0_0_219 (.cons 8 c0_0_262 (.cons 9 c0_0_295 (.cons 10 c0_0_388
  (.cons 11 c0_0_431 (.cons 12 c0_0_494 (.cons 13 c0_0_547 (.cons 14 c0_0_560 .nil))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h0_0 : checkCert 16 0 [(0, 0), (15, 15)] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] c0_0 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h0_0_1 (checkedCCons h0_0_24 (checkedCCons h0_0_37 (checkedCCons h0_0_80 (checkedCCons h0_0_103 (checkedCCons h0_0_156 (checkedCCons h0_0_219 (checkedCCons h0_0_262
  (checkedCCons h0_0_295 (checkedCCons h0_0_388 (checkedCCons h0_0_431 (checkedCCons h0_0_494 (checkedCCons h0_0_547 (checkedCCons h0_0_560 (by rfl)))))))))))))))

private def c1_1 : Cert :=
  decode [62383128840244, 66230345286704, 62383128840236, 66229808399400, 66229875508260, 66229942617120, 66230009725980, 66230076834840, 66230143943700, 66230211052560,
  66230277915660, 10418, 62383262795820, 66230342648880, 62383262533676, 66230345286696, 63486935439396, 66229942617120, 66230009725980, 66230076834840, 66230143173652,
  66230211052560, 66230277915660, 10410, 66230342648880, 62383262795820, 62383262795816, 66230345286692, 62383262795808, 66230009725980, 66230075802648, 66230143943700,
  66230211052560, 66230277915660, 10406, 62383262795808, 62383262795804, 62383262795800, 62383262795796, 62383262795792, 62383267006540, 66230345286664, 12417]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_1 : checkCert 16 1 [(1, 0), (14, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_1 = true := rfl

private def c1_2 : Cert :=
  decode [57691010761780, 57691007878192, 66231427663916, 66231424780336, 67298784972844, 67574804255784, 66231425566756, 66231425828896, 66231426091036, 66231426353176,
  66231426615316, 66231426877456, 66231427139596, 10410, 66231427663908, 66231427663904, 66231427663900, 66231427663896, 66231427663892, 57708056675344, 57673768240140,
  66231427696648, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_2 : checkCert 16 1 [(2, 0), (13, 15), (0, 1), (15, 14)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_2 = true := rfl

private def c1_3 : Cert :=
  decode [66177878510644, 66453751202864, 66453751202860, 66453817787444, 66453817803824, 66729769699372, 66177878510628, 66177878510624, 66177878510620, 66729769699352,
  66778968885264, 66231360030732, 66453688288264, 10409, 66177677659172, 66453818049568, 66453818049564, 66453818065972, 66453817803824, 66729769699372, 66729769699368,
  66729769699360, 66177878510620, 66177878510612, 66177878723600, 66231360030732, 66453817803784, 10393, 66453754610740, 66729635743792, 66729769699372, 66729769699364,
  66177878985760, 66177878985756, 66729769699352, 66778968885264, 66231360030732, 66453688042504, 10389, 66504086782992, 66504220476428, 66230282634248, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_3 : checkCert 16 1 [(3, 0), (12, 15), (0, 1), (15, 14)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_3 = true := rfl

private def c1_4 : Cert :=
  decode [66436504224816, 66436504224812, 66436504224808, 66436637918244, 66712589830176, 66436637918236, 66778901776408, 66436637934612, 66436508419088, 66436508419084, 10421,
  66436571333680, 66436571333676, 66436637918260, 66436638180400, 66712589830188, 66160702591012, 66160702591008, 66160702591004, 66778901776408, 66778900989968, 66436508419084,
  66436508419080, 10409, 66160434876452, 66436638180384, 66436575265820, 66160618704920, 66160618704916, 66504221000720, 66504019690508, 66230416065544, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_4 : checkCert 16 1 [(4, 0), (11, 15), (0, 1), (15, 14)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_4 = true := rfl

private def c1_5 : Cert :=
  decode [66486772958260, 66419324355636, 66419324355628, 66695343114280, 66419458065444, 66419458049056, 66778834667548, 66419455951896, 66778834405396, 66419328549904,
  66470666830856, 10417, 66419391464492, 66419458049076, 66419458065456, 66419458311212, 66419458065444, 66419457786928, 66419458311212, 66419458049060, 66419458049056,
  66143526065180, 66419458049048, 66419458311184, 66419261441036, 8354, 66778834667548, 66778834667544, 66419328549904, 66231226107916, 66470666830856, 10409, 66419324093492,
  66419395150896, 66143527638060, 66695409961000, 66778834667552, 66778834667548, 66778833618964, 66419328304144, 66231226107916, 66470666568712, 10405, 66419458311200,
  66419458311196, 66503952581684, 66503952581680, 66503952581676, 66503952581672, 66503952581664, 66503952581660, 66503952581652, 66503952319504, 66503952581644, 66504152859656,
  10393, 66744475191348, 66695208896560, 66504215757868, 66695409993764, 66695409993760, 66503946798108, 66695409960984, 66504215757840, 66504086258700, 8370, 66504215757868,
  66503948125220, 66778834667552, 66143527375900, 66778834667544, 66504153891856, 66231226337292, 66231418226696, 10389, 66503952581648, 66504219968524, 66230412657672, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_5 : checkCert 16 1 [(5, 0), (10, 15), (0, 1), (15, 14)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_5 = true := rfl

private def c1_6 : Cert :=
  decode [66486705849396, 66469525980212, 66402144486444, 66402278179880, 66678163015716, 66402278196256, 66402276344860, 66778767591448, 66402278196244, 66778767296528,
  66470599721992, 10417, 66402144224308, 66402211071024, 66678230091816, 66126351964196, 66778767558688, 66126351702044, 66778767558680, 66402211087380, 66231417997324,
  66470599459848, 10413, 66402278179892, 66402278179888, 66678162720812, 61676606727204, 66126351702048, 66126351702044, 66778767558680, 66778767296528, 66231417997324,
  66470599721992, 10409, 66402278179892, 66402278196272, 66126351964204, 66678230091816, 66126351964192, 66778767558684, 66778767558676, 66778767296528, 66231417997324,
  66470599721992, 10405, 66503885456416, 66503885456412, 66504221000756, 66504220754992, 66678095874092, 66678230091816, 66778767558688, 66126351702044, 66504220754964,
  66778767296528, 66231417997324, 66504153908232, 10393, 66503885472788, 66504219706384, 66504219706380, 66230412657672, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_6 : checkCert 16 1 [(6, 0), (9, 15), (0, 1), (15, 14)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_6 = true := rfl

private def c1_7 : Cert :=
  decode [66486968271920, 66486968271916, 66486638216232, 66486638216228, 66486636643360, 66486638216220, 66486636643352, 66486638232596, 66486638232592, 66486972466188, 10421,
  66486638740528, 66109078363180, 66385098310708, 66385098310704, 66385098310700, 66109176028196, 66109176028192, 66385098327068, 66385098327064, 66778700187664, 66231419045900,
  66470532613128, 10409, 66109176290340, 66503818347552, 66504221000732, 66503818363928, 66504219444244, 66504219444240, 66504221000716, 66230412657672, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_7 : checkCert 16 1 [(7, 0), (8, 15), (0, 1), (15, 14)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_7 = true := rfl

private def c1_8 : Cert :=
  decode [66486968255536, 66486968255532, 66486968009768, 66486632465444, 66486632465440, 66486632465436, 66486571123736, 66486632465428, 66486972449808, 66486972449804, 10421,
  66486571631664, 66091898495020, 66504147878964, 66503750976560, 66503750976556, 61710966578212, 66091999158304, 66503750992924, 66503750992920, 66779027605520, 66231419045900,
  66470996100104, 10409, 66091898495012, 66091999158304, 66503751255068, 66504219182104, 66504219182100, 66504219182096, 66504221000716, 66230412657672, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_8 : checkCert 16 1 [(8, 0), (7, 15), (0, 1), (15, 14)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_8 = true := rfl

private def c1_9_1 : Cert :=
  decode [66230412657664]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_1 : checkCert 16 1 [(1, 2), (14, 13), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c1_9_1 = true := rfl

private def c1_9_2 : Cert :=
  decode [66504221000704]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_2 : checkCert 16 1 [(1, 3), (14, 12), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c1_9_2 = true := rfl

private def c1_9_3 : Cert :=
  decode [66504221000704]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_3 : checkCert 16 1 [(1, 4), (14, 11), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c1_9_3 = true := rfl

private def c1_9_4 : Cert :=
  decode [66504220738612, 66744802117680, 66763993155628, 66779101038628, 66779101038624, 66779101038620, 66779101038616, 66779102840848, 66504220738572, 66504153908232, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_4 : checkCert 16 1 [(1, 5), (14, 10), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c1_9_4 = true := rfl

private def c1_9_15 : Cert :=
  decode [66504221000756, 66504220754992, 66744206493740, 66778566232104, 66778566232096, 66211621905436, 66504220754964, 66779025541136, 66231419045900, 66504153908232, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_15 : checkCert 16 1 [(1, 6), (14, 9), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c1_9_15 = true := rfl

private def c1_9_26 : Cert :=
  decode [66504216544308, 66504221000752, 66504221000748, 66504221000744, 66504221000740, 66504221000728, 66504153908244, 66504221000720, 66504221000716, 66470997935112, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_26 : checkCert 16 1 [(1, 7), (14, 8), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] c1_9_26 = true := rfl

private def c1_9_37 : Cert :=
  decode [66504221000756, 66504216560688, 39806700460076, 39806700460072, 39823972505636, 66778566232088, 66504153891860, 66779025541136, 66231419045900, 66470997935112, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_37 : checkCert 16 1 [(1, 8), (14, 7), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] c1_9_37 = true := rfl

private def c1_9_48 : Cert :=
  decode [66504216822836, 66744800020528, 39806700460076, 39823813220392, 39823971981344, 66778566232092, 66778566232084, 66779025541136, 66231419045900, 66470997918728, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_48 : checkCert 16 1 [(1, 9), (14, 6), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c1_9_48 = true := rfl

private def c1_9_59 : Cert :=
  decode [39823972505600]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_59 : checkCert 16 1 [(1, 10), (14, 5), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c1_9_59 = true := rfl

private def c1_9_60 : Cert :=
  decode [66469857084468, 66486967747632, 61728146429992, 61728305715236, 61728305190944, 61728305715228, 66778566232088, 66778566232084, 66231419045900, 66470930826248, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_60 : checkCert 16 1 [(1, 11), (14, 4), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c1_9_60 = true := rfl

private def c1_9_71 : Cert :=
  decode [66486970090548, 66486970090540, 66487102735400, 66486902981680, 66487101965356, 66487103783976, 66487103783968, 66487103783964, 66487103783956, 66487101965328,
  66486907175948, 8358, 66487103800352, 66778566264860, 66778566264856, 66487103800340, 66779025541136, 66470931072008, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_71 : checkCert 16 1 [(1, 12), (14, 3), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c1_9_71 = true := rfl

private def c1_9_90 : Cert :=
  decode [66486968517680, 66486970090540, 66486701655080, 66486701655076, 66486701655072, 66486701655068, 66486701655064, 66487103800340, 66486701147152, 66486972711948, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9_90 : checkCert 16 1 [(1, 13), (14, 2), (9, 0), (6, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c1_9_90 = true := rfl

private def c1_9 : Cert :=
  .C 1 (.cons 2 c1_9_1 (.cons 3 c1_9_2 (.cons 4 c1_9_3 (.cons 5 c1_9_4 (.cons 6 c1_9_15 (.cons 7 c1_9_26 (.cons 8 c1_9_37 (.cons 9 c1_9_48 (.cons 10 c1_9_59 (.cons 11 c1_9_60 (.cons
  12 c1_9_71 (.cons 13 c1_9_90 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_9 : checkCert 16 1 [(9, 0), (6, 15), (0, 1), (15, 14)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h1_9_1 (checkedCCons h1_9_2 (checkedCCons h1_9_3 (checkedCCons h1_9_4 (checkedCCons h1_9_15 (checkedCCons h1_9_26 (checkedCCons h1_9_37 (checkedCCons h1_9_48
  (checkedCCons h1_9_59 (checkedCCons h1_9_60 (checkedCCons h1_9_71 (checkedCCons h1_9_90 (by rfl)))))))))))))

private def c1_10 : Cert :=
  decode [66487101703220, 66487101703216, 66487101703212, 66744466540596, 44204746953776, 44221859714092, 66503948125220, 44222014297120, 44222014821404, 44222014821400,
  66470996870160, 44222014821388, 66231416948744, 10409, 66469257282612, 66333495804976, 44204746953772, 66779093665832, 66779094747168, 66779094747164, 66779094452244,
  66470331040784, 66231427696652, 66470331024392, 10405, 66503617020960, 66503617020956, 66503617020980, 66504218657840, 66504218657836, 66504218657832, 66504218657824,
  66504218657820, 66504218657812, 66504153908240, 66504218657804, 66504153908232, 10393, 66503616758836, 44204834952240, 44204834952236, 66503616775204, 44244408210464,
  66503616775216, 66503616758828, 66503616758820, 66779100776480, 66503616758812, 66503616758808, 66503616758800, 66504084440076, 8350, 66503616775216, 66503616775212,
  66503616775204, 66503616775200, 66503616758812, 66503616775192, 66503616775184, 66504084440076, 8346, 66504151548944, 66231486154764, 66504153629704, 10389, 66504221000720,
  66504221000716, 66230412657672, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_10 : checkCert 16 1 [(10, 0), (5, 15), (0, 1), (15, 14)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_10 = true := rfl

private def c1_11 : Cert :=
  decode [66487101441072, 66486970090540, 66486970090536, 66487103783972, 61762506068000, 66487101441052, 66487101441048, 66487103800340, 66486974284816, 66486974284812, 10421,
  66486835872816, 66487104062516, 66486835872816, 66486835872808, 66486835872804, 66486835872800, 66486835872796, 66486835872792, 66486835872788, 66470930023436, 66470931072008,
  10413, 66504147092532, 66504216544304, 66710442346540, 48620056612900, 48620057137184, 48620057137180, 48620057137176, 66779027605520, 66470997918732, 66470995313672, 10409,
  66164243311652, 66504221000756, 66504216560688, 66710442084396, 48641380716584, 48641447563300, 48641448087576, 48641448087572, 66779025016848, 66470997918732, 66470997935112,
  10401, 66487443784756, 66488110433328, 66710442084396, 48641380978728, 48641380978724, 66212089310232, 66194976549908, 66779025016848, 66470935004172, 66470932399112, 10397,
  66211971869720, 66211971869716, 66504221000720, 66504221000716, 66230412657672, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_11 : checkCert 16 1 [(11, 0), (4, 15), (0, 1), (15, 14)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_11 = true := rfl

private def c1_12 : Cert :=
  decode [66486902981684, 66452677461040, 66180282331180, 66452744045620, 66727487998000, 66779091863596, 53038420331556, 53038420855840, 53038420855836, 53038420855832,
  53038420855824, 66231419045900, 66470796854280, 10409, 66180282331172, 66181017645088, 66181017645084, 66727488260148, 66727488260144, 66779091863596, 53038353484840,
  53038420855840, 53038420855836, 53038420855828, 53038420855824, 66231419045900, 66504153908232, 10393, 66727488260148, 66727488260144, 53038353746988, 53038353746980,
  66779102578732, 66487376413736, 66779100252196, 66488043045920, 66488043045916, 66488047502360, 66487843570708, 66487913284624, 8354, 66779100252204, 66487376430120,
  66779100252196, 66488043045920, 66488043045916, 53038487751704, 66487843570708, 66487913284624, 8350, 66779091863576, 66779091863568, 66231419275276, 66470934742024, 10389,
  66212034523152, 66504221000716, 66230412657672, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_12 : checkCert 16 1 [(12, 0), (3, 15), (0, 1), (15, 14)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_12 = true := rfl

private def c1_13 : Cert :=
  decode [66469857330228, 66469857330224, 66469857330220, 66503415186480, 66469921047596, 66469921047592, 66469921047588, 66469921047584, 66469921047580, 66469921047576,
  66469921047572, 66469921047568, 66469727306764, 10410, 66197123511332, 66197123511328, 66197123511324, 66197123511320, 66197123511316, 66504213677072, 66488107549708,
  66230412657672, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_13 : checkCert 16 1 [(13, 0), (2, 15), (0, 1), (15, 14)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_13 = true := rfl

private def c1_14_1 : Cert :=
  decode [61832303477760]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_1 : checkCert 16 1 [(2, 2), (13, 13), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c1_14_1 = true := rfl

private def c1_14_2 : Cert :=
  decode [61832430093312]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_2 : checkCert 16 1 [(2, 3), (13, 12), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c1_14_2 = true := rfl

private def c1_14_3 : Cert :=
  decode [61832232174640, 61832164557868, 66779027605544, 61832030848036, 61831963739168, 61832431404060, 61832431141912, 61832430879764, 61832303477776, 61832236368908, 10370]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_3 : checkCert 16 1 [(2, 4), (13, 11), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c1_14_3 = true := rfl

private def c1_14_14 : Cert :=
  decode [61832232174640, 61832165065772, 61832097956904, 61832432976932, 61831963739168, 61832431404060, 61832431141912, 61832432993300, 61832432976912, 61832236368908, 10370]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_14 : checkCert 16 1 [(2, 5), (13, 10), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c1_14_14 = true := rfl

private def c1_14_25 : Cert :=
  decode [61832232174640, 61832165065772, 61832097956904, 61832030848036, 61832432976928, 61832431404060, 61832432993304, 61832432976916, 61832432976912, 61832236368908, 10370]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_25 : checkCert 16 1 [(2, 6), (13, 9), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c1_14_25 = true := rfl

private def c1_14_36 : Cert :=
  decode [61832232174640, 61832165065772, 61832097956904, 61832030848036, 61831963739168, 61832433255452, 61832431141912, 61832430879764, 61763713510416, 61832236368908, 10370]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_36 : checkCert 16 1 [(2, 7), (13, 8), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] c1_14_36 = true := rfl

private def c1_14_47 : Cert :=
  decode [61832231650352, 61832164541484, 61832097432616, 61832030848036, 61832299283488, 61832299283484, 61832299283480, 61832299283476, 61832299283472, 61832235844620, 10370]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_47 : checkCert 16 1 [(2, 8), (13, 7), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] c1_14_47 = true := rfl

private def c1_14_58 : Cert :=
  decode [61832231650352, 61832164541484, 61832097956904, 61832299283492, 61832297448480, 61832299283484, 61832299283480, 61832299283476, 61832299283472, 61832235844620, 10370]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_58 : checkCert 16 1 [(2, 9), (13, 6), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c1_14_58 = true := rfl

private def c1_14_69 : Cert :=
  decode [61832231650352, 61832165065772, 61832299283496, 61832297710628, 61832297448480, 61832299283484, 61832299283480, 61832299283476, 61832299283472, 61832298513420, 10370]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_69 : checkCert 16 1 [(2, 10), (13, 5), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c1_14_69 = true := rfl

private def c1_14_80 : Cert :=
  decode [61832232174640, 61832299283500, 61832297972776, 61832297710628, 61832297448480, 61832299283484, 61832299283480, 61832299283476, 61832298251280, 61832299283468, 10370]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_80 : checkCert 16 1 [(2, 11), (13, 4), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c1_14_80 = true := rfl

private def c1_14_91 : Cert :=
  decode [61832299283456]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_91 : checkCert 16 1 [(2, 12), (13, 3), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c1_14_91 = true := rfl

private def c1_14_92 : Cert :=
  decode [61832299283456]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14_92 : checkCert 16 1 [(2, 13), (13, 2), (14, 0), (1, 15), (0, 1), (15, 14)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c1_14_92 = true := rfl

private def c1_14 : Cert :=
  .C 2 (.cons 2 c1_14_1 (.cons 3 c1_14_2 (.cons 4 c1_14_3 (.cons 5 c1_14_14 (.cons 6 c1_14_25 (.cons 7 c1_14_36 (.cons 8 c1_14_47 (.cons 9 c1_14_58 (.cons 10 c1_14_69 (.cons 11
  c1_14_80 (.cons 12 c1_14_91 (.cons 13 c1_14_92 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h1_14 : checkCert 16 1 [(14, 0), (1, 15), (0, 1), (15, 14)] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] c1_14 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h1_14_1 (checkedCCons h1_14_2 (checkedCCons h1_14_3 (checkedCCons h1_14_14 (checkedCCons h1_14_25 (checkedCCons h1_14_36 (checkedCCons h1_14_47 (checkedCCons h1_14_58
  (checkedCCons h1_14_69 (checkedCCons h1_14_80 (checkedCCons h1_14_91 (checkedCCons h1_14_92 (by rfl)))))))))))))

private def c2_2_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_1 : checkCert 16 2 [(1, 1), (14, 14), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_2_1 = true := rfl

private def c2_2_2 : Cert :=
  decode [66230349743104]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_2 : checkCert 16 2 [(1, 3), (14, 12), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_2_2 = true := rfl

private def c2_2_3 : Cert :=
  decode [66470997656576]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_3 : checkCert 16 2 [(1, 4), (14, 11), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_2_3 = true := rfl

private def c2_2_4 : Cert :=
  decode [66470997656576]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_4 : checkCert 16 2 [(1, 5), (14, 10), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_2_4 = true := rfl

private def c2_2_5 : Cert :=
  decode [66470997935152, 66470997656620, 66470997656616, 66470997656612, 66470997656608, 66470997656604, 66470997656600, 66470997656596, 66470997656592, 66470997410828, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_5 : checkCert 16 2 [(1, 6), (14, 9), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_2_5 = true := rfl

private def c2_2_16 : Cert :=
  decode [66470997656624, 66470997656620, 66470997656616, 66470997656612, 66470997656608, 66470997656604, 66470997656600, 66470997656596, 66470997656592, 66470801048588, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_16 : checkCert 16 2 [(1, 7), (14, 8), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_2_16 = true := rfl

private def c2_2_27 : Cert :=
  decode [66470863717424, 66470997918764, 66470997656616, 66470997656612, 66470997656608, 66470997656604, 66470997656600, 66470997656596, 66470997918736, 66470800524300, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_27 : checkCert 16 2 [(1, 8), (14, 7), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_2_27 = true := rfl

private def c2_2_38 : Cert :=
  decode [66470997918768, 66470997918764, 44221880603688, 66470997918756, 66470997918752, 66470997918748, 66470997918744, 66470997918740, 66470997918736, 66470801048588, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_38 : checkCert 16 2 [(1, 9), (14, 6), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_2_38 = true := rfl

private def c2_2_49 : Cert :=
  decode [66470997935152, 66470997132332, 66470997935144, 61728280123428, 66470997935136, 66470997935132, 66194643458072, 66470997935124, 66470997935120, 66470801048588, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_49 : checkCert 16 2 [(1, 10), (14, 5), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_2_49 = true := rfl

private def c2_2_60 : Cert :=
  decode [66470930285616, 66470931072044, 66470931072040, 66470931072036, 66470931072032, 66470931072028, 66470997935128, 66470931072020, 66470931072016, 66470800786444, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_60 : checkCert 16 2 [(1, 11), (14, 4), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_2_60 = true := rfl

private def c2_2_71 : Cert :=
  decode [66470930285616, 66470930023468, 66470931072040, 66470931072036, 66470931072032, 66470931072028, 66470931072024, 66470931072020, 66470733939728, 66470930301964, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_71 : checkCert 16 2 [(1, 12), (14, 3), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_2_71 = true := rfl

private def c2_2_82 : Cert :=
  decode [61832303477760]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2_82 : checkCert 16 2 [(1, 14), (14, 1), (2, 0), (13, 15), (0, 2), (15, 13)] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_2_82 = true := rfl

private def c2_2 : Cert :=
  .C 1 (.cons 1 c2_2_1 (.cons 3 c2_2_2 (.cons 4 c2_2_3 (.cons 5 c2_2_4 (.cons 6 c2_2_5 (.cons 7 c2_2_16 (.cons 8 c2_2_27 (.cons 9 c2_2_38 (.cons 10 c2_2_49 (.cons 11 c2_2_60 (.cons
  12 c2_2_71 (.cons 14 c2_2_82 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_2 : checkCert 16 2 [(2, 0), (13, 15), (0, 2), (15, 13)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_2 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_2_1 (checkedCCons h2_2_2 (checkedCCons h2_2_3 (checkedCCons h2_2_4 (checkedCCons h2_2_5 (checkedCCons h2_2_16 (checkedCCons h2_2_27 (checkedCCons h2_2_38
  (checkedCCons h2_2_49 (checkedCCons h2_2_60 (checkedCCons h2_2_71 (checkedCCons h2_2_82 (by rfl)))))))))))))

private def c2_3_1 : Cert :=
  decode [66490337381440]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_1 : checkCert 16 2 [(1, 1), (14, 14), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_3_1 = true := rfl

private def c2_3_2 : Cert :=
  decode [66230278423552]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_2 : checkCert 16 2 [(1, 3), (14, 12), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_3_2 = true := rfl

private def c2_3_3 : Cert :=
  decode [66452681393204, 66453616739372, 66453616739368, 66453616739364, 66453616739360, 66453616739356, 66453616739352, 66453616739348, 66453755134992, 66470863176712, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_3 : checkCert 16 2 [(1, 4), (14, 11), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_3_3 = true := rfl

private def c2_3_14 : Cert :=
  decode [66504082605108, 66453818065964, 66453818065960, 66453818065956, 66453818065952, 66453818065948, 66453818065944, 66453818065940, 66453818065936, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_14 : checkCert 16 2 [(1, 5), (14, 10), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_3_14 = true := rfl

private def c2_3_25 : Cert :=
  decode [66504082605108, 66453817525292, 66453817525288, 66453817525284, 66453817525280, 66453817525276, 66453818065944, 66453817017364, 66453817525264, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_25 : checkCert 16 2 [(1, 6), (14, 9), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_3_25 = true := rfl

private def c2_3_36 : Cert :=
  decode [57383917979700, 66453817525292, 66453818065960, 66453818049572, 66453818065952, 66453818065948, 66453818065944, 66453817017364, 66453817525264, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_36 : checkCert 16 2 [(1, 7), (14, 8), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_3_36 = true := rfl

private def c2_3_47 : Cert :=
  decode [66504149713972, 66177878985772, 66453750416424, 66453750957092, 66453750957088, 66453750957084, 66453750957080, 66453486699540, 66453750957072, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_47 : checkCert 16 2 [(1, 8), (14, 7), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_3_47 = true := rfl

private def c2_3_58 : Cert :=
  decode [66504149697588, 66177878985772, 66177878985768, 66177878985764, 66177877150752, 66177877412892, 66177464060952, 66453817017364, 66177597967376, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_58 : checkCert 16 2 [(1, 9), (14, 6), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_3_58 = true := rfl

private def c2_3_69 : Cert :=
  decode [66469924193332, 66453818065964, 66453818065960, 66177876888612, 66453818065952, 66453818065948, 66177464060952, 66453817017364, 66453818065936, 66470997935112, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_69 : checkCert 16 2 [(1, 10), (14, 5), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_3_69 = true := rfl

private def c2_3_80 : Cert :=
  decode [66469857330228, 66453751202860, 66453751202856, 66453751202852, 66453751202848, 66453751202844, 66453751202840, 66453817017364, 66453751202832, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_80 : checkCert 16 2 [(1, 11), (14, 4), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_3_80 = true := rfl

private def c2_3_91 : Cert :=
  decode [66487103521844, 66453750154284, 66453751202856, 66453751202852, 66453751202848, 66453751202844, 66453751202840, 66453751202836, 66453750170640, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_91 : checkCert 16 2 [(1, 12), (14, 3), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_3_91 = true := rfl

private def c2_3_102 : Cert :=
  decode [61832236368896]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3_102 : checkCert 16 2 [(1, 14), (14, 1), (3, 0), (12, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_3_102 = true := rfl

private def c2_3 : Cert :=
  .C 1 (.cons 1 c2_3_1 (.cons 3 c2_3_2 (.cons 4 c2_3_3 (.cons 5 c2_3_14 (.cons 6 c2_3_25 (.cons 7 c2_3_36 (.cons 8 c2_3_47 (.cons 9 c2_3_58 (.cons 10 c2_3_69 (.cons 11 c2_3_80 (.cons
  12 c2_3_91 (.cons 14 c2_3_102 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_3 : checkCert 16 2 [(3, 0), (12, 15), (0, 2), (15, 13)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_3 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_3_1 (checkedCCons h2_3_2 (checkedCCons h2_3_3 (checkedCCons h2_3_14 (checkedCCons h2_3_25 (checkedCCons h2_3_36 (checkedCCons h2_3_47 (checkedCCons h2_3_58
  (checkedCCons h2_3_69 (checkedCCons h2_3_80 (checkedCCons h2_3_91 (checkedCCons h2_3_102 (by rfl)))))))))))))

private def c2_4_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_1 : checkCert 16 2 [(1, 1), (14, 14), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_4_1 = true := rfl

private def c2_4_2 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657704, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412657684, 66230412657676, 66230349743112, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_2 : checkCert 16 2 [(1, 3), (14, 12), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_4_2 = true := rfl

private def c2_4_13 : Cert :=
  decode [66504019690548, 66504216020016, 66504221000744, 66504221000740, 66504221000736, 66504221000732, 66504221000728, 66504221000724, 66504086782988, 66504153121800, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_13 : checkCert 16 2 [(1, 4), (14, 11), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_4_13 = true := rfl

private def c2_4_24 : Cert :=
  decode [66504019690548, 53038232112176, 66504221000744, 66504221000740, 66504221000736, 66504221000732, 66211823816728, 66504221000724, 66504086799372, 66504153121800, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_24 : checkCert 16 2 [(1, 5), (14, 10), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_4_24 = true := rfl

private def c2_4_35 : Cert :=
  decode [66436575265844, 53038485081136, 66212240560168, 66212240822308, 66212242198560, 66211756707868, 66212242198552, 66143439884308, 66453754610700, 66470733415432, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_35 : checkCert 16 2 [(1, 6), (14, 9), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_4_35 = true := rfl

private def c2_4_46 : Cert :=
  decode [66436638196788, 53038485081136, 66212240560168, 66504221000740, 66211689599008, 66504221000732, 66504221000728, 66504221000724, 66453818065932, 66470733939720, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_46 : checkCert 16 2 [(1, 7), (14, 8), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_4_46 = true := rfl

private def c2_4_57 : Cert :=
  decode [66436637918260, 53038420855856, 61830620599336, 66212240822308, 67264256794912, 66109080145948, 66126260015128, 66143439884308, 66453750957068, 66470733939720, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_57 : checkCert 16 2 [(1, 8), (14, 7), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_4_57 = true := rfl

private def c2_4_68 : Cert :=
  decode [66436637918260, 53038420855856, 66233631510568, 66233633148964, 66091983835168, 66109163704348, 66126343573528, 66143522721812, 66160485518348, 66470733939720, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_68 : checkCert 16 2 [(1, 9), (14, 6), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_4_68 = true := rfl

private def c2_4_79 : Cert :=
  decode [66436504224820, 53018098453552, 66504216822824, 66233096998948, 66504216822816, 66504216822812, 61641777228824, 66504216822804, 66453818065932, 66470733939720, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_79 : checkCert 16 2 [(1, 10), (14, 5), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_4_79 = true := rfl

private def c2_4_90 : Cert :=
  decode [66436571333684, 66486902981680, 66487104062504, 66487104062500, 66487104062496, 66487104062492, 66487104062488, 66487104062484, 66453751202828, 66470733677576, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_90 : checkCert 16 2 [(1, 11), (14, 4), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_4_90 = true := rfl

private def c2_4_101 : Cert :=
  decode [66486840067124, 66486839280688, 66486840067112, 66486840067108, 66486840067104, 66486840067100, 66486840067096, 66486840067092, 66486839297036, 66470733939720, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_101 : checkCert 16 2 [(1, 12), (14, 3), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_4_101 = true := rfl

private def c2_4_112 : Cert :=
  decode [61832430617600]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4_112 : checkCert 16 2 [(1, 14), (14, 1), (4, 0), (11, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_4_112 = true := rfl

private def c2_4 : Cert :=
  .C 1 (.cons 1 c2_4_1 (.cons 3 c2_4_2 (.cons 4 c2_4_13 (.cons 5 c2_4_24 (.cons 6 c2_4_35 (.cons 7 c2_4_46 (.cons 8 c2_4_57 (.cons 9 c2_4_68 (.cons 10 c2_4_79 (.cons 11 c2_4_90
  (.cons 12 c2_4_101 (.cons 14 c2_4_112 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_4 : checkCert 16 2 [(4, 0), (11, 15), (0, 2), (15, 13)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_4 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_4_1 (checkedCCons h2_4_2 (checkedCCons h2_4_13 (checkedCCons h2_4_24 (checkedCCons h2_4_35 (checkedCCons h2_4_46 (checkedCCons h2_4_57 (checkedCCons h2_4_68
  (checkedCCons h2_4_79 (checkedCCons h2_4_90 (checkedCCons h2_4_101 (checkedCCons h2_4_112 (by rfl)))))))))))))

private def c2_5_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_1 : checkCert 16 2 [(1, 1), (14, 14), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_5_1 = true := rfl

private def c2_5_2 : Cert :=
  decode [66230411592704]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_2 : checkCert 16 2 [(1, 3), (14, 12), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_5_2 = true := rfl

private def c2_5_3 : Cert :=
  decode [66504216544308, 53035198375984, 66504215757868, 66143437460516, 66143437722656, 66143437984796, 66419394106456, 66504216019984, 66504086258700, 66504153891848, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_3 : checkCert 16 2 [(1, 4), (14, 11), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_5_3 = true := rfl

private def c2_5_14 : Cert :=
  decode [66504220738612, 53038487702576, 66504221000748, 66504219952164, 66143437722656, 66504219952156, 66504219952152, 66504221000720, 66504086799372, 66504153908232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_14 : checkCert 16 2 [(1, 5), (14, 10), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_5_14 = true := rfl

private def c2_5_25 : Cert :=
  decode [66504220738612, 53038486703152, 48641514934316, 66143437460516, 66143437725728, 66143437984796, 66504221000752, 66504221000748, 66504219706408, 66504221000736,
  66504219952156, 66504220754964, 66504221000720, 66504153908236, 8345, 66143238230032, 66504086799372, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_25 : checkCert 16 2 [(1, 6), (14, 9), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_5_25 = true := rfl

private def c2_5_44 : Cert :=
  decode [66143438591028, 66504221000752, 48641512575020, 66143438591012, 66504221000736, 66143438591004, 66504221000728, 66504221000720, 66453818065932, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_44 : checkCert 16 2 [(1, 7), (14, 8), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_5_44 = true := rfl

private def c2_5_55 : Cert :=
  decode [66469857084468, 66487040607280, 48620057137196, 66143437460516, 66143438591008, 66143036904476, 66143104013336, 66143238557712, 66453750957068, 66470863701000, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_55 : checkCert 16 2 [(1, 8), (14, 7), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_5_55 = true := rfl

private def c2_5_66 : Cert :=
  decode [57415806224436, 53038420855856, 48620057137196, 66695343114288, 66504216544300, 66504216822824, 66504216544288, 66778834700316, 66504153891860, 66504153891856,
  66470997918732, 8357, 66142969795616, 66143036904476, 66143104013336, 66143238557712, 66177531169804, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_66 : checkCert 16 2 [(1, 9), (14, 6), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_5_66 = true := rfl

private def c2_5_85 : Cert :=
  decode [57415806224436, 66504082605104, 66504216822828, 66504216544304, 66695343114284, 66778834667556, 66142902424608, 66504147616796, 66778833618968, 66231226075152,
  66470997918732, 8357, 61711099485216, 66143036906524, 66504216544304, 66695343114284, 66778834438180, 66503885210656, 66503885194268, 66778834667544, 66231226075152,
  66470997918732, 8345, 66504216822800, 66453818065932, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_85 : checkCert 16 2 [(1, 10), (14, 5), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_5_85 = true := rfl

private def c2_5_112 : Cert :=
  decode [66487104062516, 66486902981680, 66487103259692, 66487104062500, 66487104062496, 66487104062492, 66487104062488, 66487104062480, 66453818065932, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_112 : checkCert 16 2 [(1, 11), (14, 4), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_5_112 = true := rfl

private def c2_5_123 : Cert :=
  decode [57415806224436, 66486902981680, 66486835872812, 66142903030820, 66142970139680, 66143037248540, 66143104357400, 66486840067088, 66486907175948, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_123 : checkCert 16 2 [(1, 12), (14, 3), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_5_123 = true := rfl

private def c2_5_134 : Cert :=
  decode [61832299283504, 61833180088364, 66761980938280, 61832299283492, 61832432976928, 66778834667548, 61832432976920, 61832432993300, 61832432993296, 61832303477772, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5_134 : checkCert 16 2 [(1, 14), (14, 1), (5, 0), (10, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_5_134 = true := rfl

private def c2_5 : Cert :=
  .C 1 (.cons 1 c2_5_1 (.cons 3 c2_5_2 (.cons 4 c2_5_3 (.cons 5 c2_5_14 (.cons 6 c2_5_25 (.cons 7 c2_5_44 (.cons 8 c2_5_55 (.cons 9 c2_5_66 (.cons 10 c2_5_85 (.cons 11 c2_5_112
  (.cons 12 c2_5_123 (.cons 14 c2_5_134 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_5 : checkCert 16 2 [(5, 0), (10, 15), (0, 2), (15, 13)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_5 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_5_1 (checkedCCons h2_5_2 (checkedCCons h2_5_3 (checkedCCons h2_5_14 (checkedCCons h2_5_25 (checkedCCons h2_5_44 (checkedCCons h2_5_55 (checkedCCons h2_5_66
  (checkedCCons h2_5_85 (checkedCCons h2_5_112 (checkedCCons h2_5_123 (checkedCCons h2_5_134 (by rfl)))))))))))))

private def c2_6_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_1 : checkCert 16 2 [(1, 1), (14, 14), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_6_1 = true := rfl

private def c2_6_2 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657708, 66230412657704, 66230412657696, 66230412657692, 66230412657684, 66230412657680, 66230412657676, 66230349726728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_2 : checkCert 16 2 [(1, 3), (14, 12), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_6_2 = true := rfl

private def c2_6_13 : Cert :=
  decode [66504215512116, 53037883984944, 48640911216684, 44084554638376, 66211821656096, 66211821918236, 66504215774228, 66211958034448, 66504086782988, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_13 : checkCert 16 2 [(1, 4), (14, 11), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_6_13 = true := rfl

private def c2_6_24 : Cert :=
  decode [57278692886580, 53037883984944, 66504221000748, 66126258477096, 66126257854496, 66126258477084, 66126258477076, 66160619753488, 66504086799372, 66504153908232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_24 : checkCert 16 2 [(1, 5), (14, 10), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_6_24 = true := rfl

private def c2_6_35 : Cert :=
  decode [66503885472820, 53037883984944, 48640911216684, 44084487791656, 66126257856544, 66126258116636, 66125991254036, 66160283881488, 66504086799372, 66470996624392, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_35 : checkCert 16 2 [(1, 6), (14, 9), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_6_35 = true := rfl

private def c2_6_46 : Cert :=
  decode [66503885472820, 66504216282160, 66504221000748, 44084487791656, 66126257854496, 66504221000732, 66504221000724, 66504221000720, 66453818065932, 66470996624392, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_46 : checkCert 16 2 [(1, 7), (14, 8), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_6_46 = true := rfl

private def c2_6_57 : Cert :=
  decode [66402144224308, 53038418496560, 48620054777900, 44084487791656, 66402213708848, 66778767558700, 66678162720808, 66402215265316, 66126258477080, 66470934742036,
  66402148434960, 66470599476236, 8353, 66125857036316, 66125991254036, 66160284209168, 66453750957068, 66470599197704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_57 : checkCert 16 2 [(1, 8), (14, 7), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_6_57 = true := rfl

private def c2_6_76 : Cert :=
  decode [66503885456436, 53038418496560, 48620054777900, 44221389874216, 66125789927456, 66125857036316, 66125991254036, 66160284209168, 66177464060940, 66470996624392, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_76 : checkCert 16 2 [(1, 9), (14, 6), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_6_76 = true := rfl

private def c2_6_87 : Cert :=
  decode [57415529400372, 66402077131824, 66402211349548, 66402211071024, 66401942914092, 66401942914084, 66401942914080, 66401942914076, 66402147370008, 66402147370000,
  66470599459852, 8361, 66125788715040, 66125855823900, 66125990041620, 66160284209168, 66453419607052, 66470599476232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_87 : checkCert 16 2 [(1, 10), (14, 5), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_6_87 = true := rfl

private def c2_6_106 : Cert :=
  decode [66469855773748, 66486902981680, 66487103259692, 66487104062504, 66487104062496, 66487104062492, 66487103013908, 66487104062480, 66453751202828, 66470599721992, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_106 : checkCert 16 2 [(1, 11), (14, 4), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_6_106 = true := rfl

private def c2_6_117 : Cert :=
  decode [66486705849396, 66486902981680, 66486835872812, 66487102997544, 61676271182880, 61676204074012, 66125991597076, 66486840067088, 66486907175948, 66470929515528, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_117 : checkCert 16 2 [(1, 12), (14, 3), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_6_117 = true := rfl

private def c2_6_128 : Cert :=
  decode [61831829521408]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6_128 : checkCert 16 2 [(1, 14), (14, 1), (6, 0), (9, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_6_128 = true := rfl

private def c2_6 : Cert :=
  .C 1 (.cons 1 c2_6_1 (.cons 3 c2_6_2 (.cons 4 c2_6_13 (.cons 5 c2_6_24 (.cons 6 c2_6_35 (.cons 7 c2_6_46 (.cons 8 c2_6_57 (.cons 9 c2_6_76 (.cons 10 c2_6_87 (.cons 11 c2_6_106
  (.cons 12 c2_6_117 (.cons 14 c2_6_128 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_6 : checkCert 16 2 [(6, 0), (9, 15), (0, 2), (15, 13)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_6 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_6_1 (checkedCCons h2_6_2 (checkedCCons h2_6_13 (checkedCCons h2_6_24 (checkedCCons h2_6_35 (checkedCCons h2_6_46 (checkedCCons h2_6_57 (checkedCCons h2_6_76
  (checkedCCons h2_6_87 (checkedCCons h2_6_106 (checkedCCons h2_6_117 (checkedCCons h2_6_128 (by rfl)))))))))))))

private def c2_7_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_1 : checkCert 16 2 [(1, 1), (14, 14), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_7_1 = true := rfl

private def c2_7_2 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657708, 66230412657704, 66230412657700, 66230412657688, 66230412657684, 66230412657680, 66230412657676, 66230349726728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_2 : checkCert 16 2 [(1, 3), (14, 12), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_7_2 = true := rfl

private def c2_7_13 : Cert :=
  decode [66504221000756, 66211755913264, 66504221000748, 66504221000744, 66504221000740, 66504221000728, 66504221000724, 66504221000720, 66504086782988, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_13 : checkCert 16 2 [(1, 4), (14, 11), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_7_13 = true := rfl

private def c2_7_24 : Cert :=
  decode [57295806957620, 66212034523184, 48499797790764, 66504215249968, 66779027638316, 66503816774692, 66503818085408, 66503818101788, 66504153629720, 66504152335376,
  66504153891852, 8361, 66211754286116, 66211755072536, 36824544828756, 66160619753488, 66504086258700, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_24 : checkCert 16 2 [(1, 5), (14, 10), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_7_24 = true := rfl

private def c2_7_43 : Cert :=
  decode [66504221000756, 52897760682032, 66109077199916, 44101667659816, 66109077724196, 66504221000752, 66504221000748, 66504219706408, 66504221000736, 66504220754972,
  66504220754964, 66504221000720, 66504153908236, 8345, 66143036906516, 66160619753488, 66504086799372, 66470997935112, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_43 : checkCert 16 2 [(1, 6), (14, 9), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_7_43 = true := rfl

private def c2_7_62 : Cert :=
  decode [66503818363956, 66504221000752, 66109077199916, 66504221000744, 39703621148708, 66504221000728, 66143036906516, 66504221000720, 66453818065932, 66470996362248, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_62 : checkCert 16 2 [(1, 7), (14, 8), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_7_62 = true := rfl

private def c2_7_73 : Cert :=
  decode [66503818347572, 66487040607280, 66109077199916, 44101667659816, 66109077724196, 66108744277016, 66143036906516, 66160217100304, 66453750957068, 66470996362248, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_73 : checkCert 16 2 [(1, 8), (14, 7), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_7_73 = true := rfl

private def c2_7_84 : Cert :=
  decode [66503818347572, 66503817823280, 48619503554604, 44221456982056, 66503818347568, 66503818347564, 66503818347560, 66503818347552, 66503818085404, 66503818101780,
  66504152335376, 66470996362252, 8357, 66108744277016, 66143036906516, 66160217100304, 66453816493068, 66470996362248, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_84 : checkCert 16 2 [(1, 9), (14, 6), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_7_84 = true := rfl

private def c2_7_103 : Cert :=
  decode [66469922620468, 66504082605104, 66504216822828, 66504215249968, 66503818363948, 66503818363940, 66503818363936, 66503818101788, 66504153908248, 66504152335376,
  66470997918732, 8361, 61727743680548, 61693316833304, 66109078328340, 66504216822800, 66453818065932, 66470996362248, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_103 : checkCert 16 2 [(1, 10), (14, 5), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_7_103 = true := rfl

private def c2_7_122 : Cert :=
  decode [66469857330228, 66486902981680, 66487103259692, 66487104062504, 66487104062500, 66487104062488, 66487103013908, 66487104062480, 66453751202828, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_122 : checkCert 16 2 [(1, 11), (14, 4), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_7_122 = true := rfl

private def c2_7_133 : Cert :=
  decode [57415594706996, 61779830639664, 61762103480364, 61744923628584, 61727743680548, 61693316833304, 66143037248532, 66160217100304, 66177877412876, 66470929253384, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_133 : checkCert 16 2 [(1, 12), (14, 3), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_7_133 = true := rfl

private def c2_7_144 : Cert :=
  decode [61832297186352, 61832297186348, 61832297186344, 61831894811684, 61831894811680, 61831894811676, 61831896106008, 61831894811668, 61831896122384, 61831896122380, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7_144 : checkCert 16 2 [(1, 14), (14, 1), (7, 0), (8, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_7_144 = true := rfl

private def c2_7 : Cert :=
  .C 1 (.cons 1 c2_7_1 (.cons 3 c2_7_2 (.cons 4 c2_7_13 (.cons 5 c2_7_24 (.cons 6 c2_7_43 (.cons 7 c2_7_62 (.cons 8 c2_7_73 (.cons 9 c2_7_84 (.cons 10 c2_7_103 (.cons 11 c2_7_122
  (.cons 12 c2_7_133 (.cons 14 c2_7_144 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_7 : checkCert 16 2 [(7, 0), (8, 15), (0, 2), (15, 13)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_7_1 (checkedCCons h2_7_2 (checkedCCons h2_7_13 (checkedCCons h2_7_24 (checkedCCons h2_7_43 (checkedCCons h2_7_62 (checkedCCons h2_7_73 (checkedCCons h2_7_84
  (checkedCCons h2_7_103 (checkedCCons h2_7_122 (checkedCCons h2_7_133 (checkedCCons h2_7_144 (by rfl)))))))))))))

private def c2_8_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_1 : checkCert 16 2 [(1, 1), (14, 14), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_8_1 = true := rfl

private def c2_8_2 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657708, 66230412657704, 66230412657700, 66230412657688, 66230412657684, 66230412657680, 66230412657676, 66230349726728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_2 : checkCert 16 2 [(1, 3), (14, 12), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_8_2 = true := rfl

private def c2_8_13 : Cert :=
  decode [66504221000756, 52915007396912, 66504221000748, 66504221000744, 66504221000740, 66504221000728, 66504221000724, 66504221000720, 66504086782988, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_13 : checkCert 16 2 [(1, 4), (14, 11), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_8_13 = true := rfl

private def c2_8_24 : Cert :=
  decode [66504219182132, 66211688804400, 66504221000748, 66211688343592, 66211687178276, 66504219706392, 66504221000752, 66504219968556, 66504219182116, 66504219182112,
  66504220754972, 66504219182104, 66504220754960, 66504221000716, 8341, 66504221000720, 66504086799372, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_24 : checkCert 16 2 [(1, 5), (14, 10), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_8_24 = true := rfl

private def c2_8_43 : Cert :=
  decode [66503750976564, 52914940550192, 48516977659948, 44118847527976, 35339934374948, 66744733173808, 66778633373740, 66503883637800, 66503750976544, 66504153629724,
  66504152073236, 66503750976528, 66504152073228, 8345, 66143437725716, 66160619753488, 66504086258700, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_43 : checkCert 16 2 [(1, 6), (14, 9), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_8_43 = true := rfl

private def c2_8_62 : Cert :=
  decode [66504221000756, 66504221000752, 66504221000748, 44118847527976, 66504221000740, 66125789929496, 66504221000724, 66160619753488, 66453818065932, 66470997935112, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_62 : checkCert 16 2 [(1, 7), (14, 8), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_8_62 = true := rfl

private def c2_8_73 : Cert :=
  decode [66503751238708, 66367851611184, 66367851611180, 44118847527976, 66367851611172, 35425296849944, 66142969798676, 66160149991440, 66453285372940, 66470996100104, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_73 : checkCert 16 2 [(1, 8), (14, 7), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_8_73 = true := rfl

private def c2_8_84 : Cert :=
  decode [66504147878964, 52914940550192, 48516894039084, 44118847527976, 66744733173808, 66503750976556, 66503751255080, 66503750976544, 66779092912156, 66504152073236,
  66504152073232, 66470996100108, 8357, 35425296849944, 66142969798676, 66160149991440, 66177877150732, 66470996100104, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_84 : checkCert 16 2 [(1, 9), (14, 6), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_8_84 = true := rfl

private def c2_8_103 : Cert :=
  decode [66469924193332, 66504082605104, 66504216822828, 66091899021352, 61710698028068, 61710496701464, 66504216822832, 66503952581676, 66504219427876, 66504219427872,
  66504153908252, 66504153908248, 66504153908240, 66504216822796, 8341, 66504216822800, 66453818065932, 66470997935112, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_103 : checkCert 16 2 [(1, 10), (14, 5), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_8_103 = true := rfl

private def c2_8_122 : Cert :=
  decode [66469857330228, 66486902981680, 66487103259692, 66487104062504, 66487104062500, 66487104062488, 66487103013908, 66487104062480, 66453751202828, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_122 : checkCert 16 2 [(1, 11), (14, 4), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_8_122 = true := rfl

private def c2_8_133 : Cert :=
  decode [57415661553716, 61779830901808, 61762170589228, 61744990737448, 61710698028068, 61710496701464, 66142970139668, 66160149991440, 66177877150732, 66470928991240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_133 : checkCert 16 2 [(1, 12), (14, 3), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_8_133 = true := rfl

private def c2_8_144 : Cert :=
  decode [61832297448496, 61832297448492, 61831963214888, 61831963214884, 61831961658400, 66779092912156, 61831961658392, 61831963231252, 61831963231248, 61831963231244, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8_144 : checkCert 16 2 [(1, 14), (14, 1), (8, 0), (7, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_8_144 = true := rfl

private def c2_8 : Cert :=
  .C 1 (.cons 1 c2_8_1 (.cons 3 c2_8_2 (.cons 4 c2_8_13 (.cons 5 c2_8_24 (.cons 6 c2_8_43 (.cons 7 c2_8_62 (.cons 8 c2_8_73 (.cons 9 c2_8_84 (.cons 10 c2_8_103 (.cons 11 c2_8_122
  (.cons 12 c2_8_133 (.cons 14 c2_8_144 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_8 : checkCert 16 2 [(8, 0), (7, 15), (0, 2), (15, 13)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_8_1 (checkedCCons h2_8_2 (checkedCCons h2_8_13 (checkedCCons h2_8_24 (checkedCCons h2_8_43 (checkedCCons h2_8_62 (checkedCCons h2_8_73 (checkedCCons h2_8_84
  (checkedCCons h2_8_103 (checkedCCons h2_8_122 (checkedCCons h2_8_133 (checkedCCons h2_8_144 (by rfl)))))))))))))

private def c2_9_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_1 : checkCert 16 2 [(1, 1), (14, 14), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_9_1 = true := rfl

private def c2_9_2 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657708, 66230412657704, 66230412657696, 66230412657692, 66230412657684, 66230412657680, 66230412657676, 66230349726728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_2 : checkCert 16 2 [(1, 3), (14, 12), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_9_2 = true := rfl

private def c2_9_13 : Cert :=
  decode [66504218919988, 52932187265072, 66504221000748, 66504221000744, 66504221000736, 66504221000732, 66504221000724, 66504221000720, 66504086782988, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_13 : checkCert 16 2 [(1, 4), (14, 11), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_9_13 = true := rfl

private def c2_9_24 : Cert :=
  decode [57330233772084, 52932200107056, 48534157791276, 66211620955176, 39720867863584, 66211754286108, 66211620955156, 66504221000720, 66504086799372, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_24 : checkCert 16 2 [(1, 5), (14, 10), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_9_24 = true := rfl

private def c2_9_35 : Cert :=
  decode [66504218919988, 52932200107056, 48534157791276, 39755160754216, 39720801015840, 66211620594716, 66143437464596, 66160619753488, 66504086799372, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_35 : checkCert 16 2 [(1, 6), (14, 9), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_9_35 = true := rfl

private def c2_9_46 : Cert :=
  decode [66504214725684, 66504214725680, 66504214725676, 39755160754216, 66504214725664, 66744802084912, 66503683867692, 66503683867688, 66503682573348, 66503683884056,
  66503683867668, 66504151811088, 66504151811084, 8349, 66142902690836, 66504214725648, 66453818049548, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_46 : checkCert 16 2 [(1, 7), (14, 8), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_9_46 = true := rfl

private def c2_9_65 : Cert :=
  decode [66504149697588, 52932199844912, 48534073970732, 39755160754216, 66504216822832, 66504216822828, 66504216822824, 66504216822820, 66504216822808, 66504153891860,
  66470930826256, 66504153891852, 8353, 39823410468892, 66142902690836, 66160703311888, 66453750957068, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_65 : checkCert 16 2 [(1, 8), (14, 7), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_9_65 = true := rfl

private def c2_9_84 : Cert :=
  decode [66504147616820, 52932199844912, 48534073970732, 39755160754216, 39823477577760, 39823410468892, 66142902690836, 66160701214736, 66177876888588, 66470995837960, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_84 : checkCert 16 2 [(1, 9), (14, 6), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_9_84 = true := rfl

private def c2_9_95 : Cert :=
  decode [57330166929460, 53018099452976, 48620057137196, 66486968779824, 66761981691948, 66779027376164, 61745459893280, 66418321392668, 66470662390808, 66470662390800,
  66470929761292, 8361, 39823477577760, 39823410468892, 66142901478420, 66160701214736, 66177876888588, 66194918344712, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_95 : checkCert 16 2 [(1, 10), (14, 5), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_9_95 = true := rfl

private def c2_9_114 : Cert :=
  decode [66469922096180, 66486902981680, 66487104062508, 66487104062504, 66487104062496, 66487104062492, 66487103013908, 66487104062480, 66453751202828, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_114 : checkCert 16 2 [(1, 11), (14, 4), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_9_114 = true := rfl

private def c2_9_125 : Cert :=
  decode [66487101965364, 66486902981680, 66486835872812, 66487102997544, 61727810787360, 61727743678492, 66142903030804, 66486840067088, 66486907175948, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_125 : checkCert 16 2 [(1, 12), (14, 3), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_9_125 = true := rfl

private def c2_9_136 : Cert :=
  decode [61832030848000]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9_136 : checkCert 16 2 [(1, 14), (14, 1), (9, 0), (6, 15), (0, 2), (15, 13)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_9_136 = true := rfl

private def c2_9 : Cert :=
  .C 1 (.cons 1 c2_9_1 (.cons 3 c2_9_2 (.cons 4 c2_9_13 (.cons 5 c2_9_24 (.cons 6 c2_9_35 (.cons 7 c2_9_46 (.cons 8 c2_9_65 (.cons 9 c2_9_84 (.cons 10 c2_9_95 (.cons 11 c2_9_114
  (.cons 12 c2_9_125 (.cons 14 c2_9_136 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_9 : checkCert 16 2 [(9, 0), (6, 15), (0, 2), (15, 13)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_9_1 (checkedCCons h2_9_2 (checkedCCons h2_9_13 (checkedCCons h2_9_24 (checkedCCons h2_9_35 (checkedCCons h2_9_46 (checkedCCons h2_9_65 (checkedCCons h2_9_84
  (checkedCCons h2_9_95 (checkedCCons h2_9_114 (checkedCCons h2_9_125 (checkedCCons h2_9_136 (by rfl)))))))))))))

private def c2_10_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_1 : checkCert 16 2 [(1, 1), (14, 14), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_10_1 = true := rfl

private def c2_10_2 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657708, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412657680, 66230412657676, 66230349726728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_2 : checkCert 16 2 [(1, 3), (14, 12), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_10_2 = true := rfl

private def c2_10_13 : Cert :=
  decode [66504216544308, 52949379976240, 44170471018540, 66693262510128, 66504214709288, 66504216544292, 66504216560672, 66504214725660, 66779102873624, 66504216560660,
  66504216560652, 8357, 44118914372640, 44101734503452, 44084554634264, 66504216019984, 66504086782988, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_13 : checkCert 16 2 [(1, 4), (14, 11), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_10_13 = true := rfl

private def c2_10_32 : Cert :=
  decode [66504218657844, 52949379976240, 66504221000748, 66504221000752, 66779027638316, 66504220754980, 66504218657824, 66504218657820, 66504218657816, 66504220754960,
  66504153908236, 8357, 44118914374688, 44239104860188, 66504221000752, 66504219706412, 66504219706404, 66504219706400, 66504219706396, 66504219706392, 66504219706384,
  66504153908236, 8345, 66504221000720, 66504086799372, 66504153908232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_32 : checkCert 16 2 [(1, 5), (14, 10), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_10_32 = true := rfl

private def c2_10_59 : Cert :=
  decode [66504221000756, 52949379976240, 44170471018540, 44136027395108, 44118847525920, 66504221000752, 66504221000748, 66504221000744, 66504221000736, 66504220738588,
  66504221000724, 66504153908240, 66504153908236, 8349, 66504221000752, 66504221000748, 66504219706408, 66504221000736, 66504220738588, 66504220754964, 66504221000720,
  66504153908236, 8345, 66160619753488, 66504086799372, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_59 : checkCert 16 2 [(1, 6), (14, 9), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_10_59 = true := rfl

private def c2_10_86 : Cert :=
  decode [66504221000756, 66504221000752, 66504221000748, 66504221000740, 44118847525920, 66504221000732, 66693262477360, 66779027605548, 66503885472808, 66504220754980,
  66504220738584, 66504153908244, 66231419275280, 66504153908236, 8345, 66160619753488, 66453818065932, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_86 : checkCert 16 2 [(1, 7), (14, 8), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_10_86 = true := rfl

private def c2_10_105 : Cert :=
  decode [57347346794548, 52949379976240, 44170387197996, 44136027395108, 66693260150832, 66779027605548, 66778826311720, 66486968779812, 66779092387864, 66470928466964,
  66470930547728, 66470928991244, 8353, 44221456978972, 44221389870104, 66160703311888, 66177878985740, 66194920441864, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_105 : checkCert 16 2 [(1, 8), (14, 7), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_10_105 = true := rfl

private def c2_10_124 : Cert :=
  decode [66504149697588, 52949379714096, 44170387197996, 66504215757872, 66504215757868, 66504216822824, 66504215757856, 66503946290204, 66504153891860, 66504153891856,
  66470997918732, 8357, 44221524087840, 44221456978972, 44221389870104, 66160703311888, 66177878510604, 44221880611848, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_124 : checkCert 16 2 [(1, 9), (14, 6), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_10_124 = true := rfl

private def c2_10_143 : Cert :=
  decode [66503617037364, 66504082605104, 66504215757868, 44221591196708, 66503948387360, 44221456978972, 44221389870104, 66504215757840, 66453818065932, 66470995575816, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_143 : checkCert 16 2 [(1, 10), (14, 5), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_10_143 = true := rfl

private def c2_10_154 : Cert :=
  decode [66469857330228, 66452744324144, 66487103259692, 66487104062500, 66487104062496, 66487104062492, 66487104062488, 66487102997520, 66453751202828, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_154 : checkCert 16 2 [(1, 11), (14, 4), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_10_154 = true := rfl

private def c2_10_165 : Cert :=
  decode [66486768763904]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_165 : checkCert 16 2 [(1, 12), (14, 3), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_10_165 = true := rfl

private def c2_10_166 : Cert :=
  decode [61832097956864]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10_166 : checkCert 16 2 [(1, 14), (14, 1), (10, 0), (5, 15), (0, 2), (15, 13)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_10_166 = true := rfl

private def c2_10 : Cert :=
  .C 1 (.cons 1 c2_10_1 (.cons 3 c2_10_2 (.cons 4 c2_10_13 (.cons 5 c2_10_32 (.cons 6 c2_10_59 (.cons 7 c2_10_86 (.cons 8 c2_10_105 (.cons 9 c2_10_124 (.cons 10 c2_10_143 (.cons 11
  c2_10_154 (.cons 12 c2_10_165 (.cons 14 c2_10_166 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_10 : checkCert 16 2 [(10, 0), (5, 15), (0, 2), (15, 13)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_10_1 (checkedCCons h2_10_2 (checkedCCons h2_10_13 (checkedCCons h2_10_32 (checkedCCons h2_10_59 (checkedCCons h2_10_86 (checkedCCons h2_10_105 (checkedCCons
  h2_10_124 (checkedCCons h2_10_143 (checkedCCons h2_10_154 (checkedCCons h2_10_165 (checkedCCons h2_10_166 (by rfl)))))))))))))

private def c2_11_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_1 : checkCert 16 2 [(1, 1), (14, 14), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_11_1 = true := rfl

private def c2_11_2 : Cert :=
  decode [66230414230580, 66230412657712, 66230412657704, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412657684, 66230412657676, 66230349726728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_2 : checkCert 16 2 [(1, 3), (14, 12), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_11_2 = true := rfl

private def c2_11_13 : Cert :=
  decode [66504221000756, 48585693203504, 66504221000744, 66504221000740, 66504221000736, 66504221000732, 66504221000728, 66504221000724, 66504086782988, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_13 : checkCert 16 2 [(1, 4), (14, 11), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_11_13 = true := rfl

private def c2_11_24 : Cert :=
  decode [66504218395700, 66504218395696, 66504221000744, 66211485854756, 66504221000736, 66504221000732, 66504221000728, 66504221000724, 66504086799372, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_24 : checkCert 16 2 [(1, 5), (14, 10), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_11_24 = true := rfl

private def c2_11_35 : Cert :=
  decode [66488110416948, 48585693203504, 66211485592616, 39845355065380, 35447308554272, 48637151027228, 66211487231000, 67311735410708, 66453754610700, 66470863717384, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_35 : checkCert 16 2 [(1, 6), (14, 9), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_11_35 = true := rfl

private def c2_11_46 : Cert :=
  decode [66504221000756, 66504221000752, 66504221000744, 66504221000740, 66504221000736, 66504214201392, 66504214201388, 66504216544296, 66504215249956, 66504216560664,
  66504214201364, 66504153891856, 66504153891852, 8349, 66504221000728, 61835652108308, 66453818065932, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_46 : checkCert 16 2 [(1, 7), (14, 8), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_11_46 = true := rfl

private def c2_11_65 : Cert :=
  decode [66504149697588, 66487040607280, 44222010626088, 39823964114980, 66504216822832, 66504216822828, 66504216822824, 66504216822820, 66504216822808, 66504216822804,
  66470930826256, 66504153891852, 8353, 61693937586204, 61835050749976, 61835653484564, 66177878985740, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_65 : checkCert 16 2 [(1, 8), (14, 7), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_11_65 = true := rfl

private def c2_11_84 : Cert :=
  decode [66504149697588, 48585693203504, 44222010626088, 66040359627812, 61711117455392, 61693937586204, 61835050749976, 61835652108308, 61835654008844, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_84 : checkCert 16 2 [(1, 9), (14, 6), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_11_84 = true := rfl

private def c2_11_95 : Cert :=
  decode [66469924193332, 48585613560880, 66504216822824, 61728297324580, 66504216822816, 66504216822812, 61835050749976, 66504216822804, 66453818065932, 66470997935112, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_95 : checkCert 16 2 [(1, 10), (14, 5), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_11_95 = true := rfl

private def c2_11_106 : Cert :=
  decode [66469856281652, 66486901933104, 66486835872808, 66486835872804, 66486835872800, 66486835872796, 66486835872792, 66486835872788, 66453750154252, 66470930023432, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_106 : checkCert 16 2 [(1, 11), (14, 4), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_11_106 = true := rfl

private def c2_11_117 : Cert :=
  decode [57416130529332, 66486902981680, 66486835872808, 66486835872804, 66486835872800, 66486835872796, 66486835872792, 66486835872788, 66486907175948, 66470930023432, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_117 : checkCert 16 2 [(1, 12), (14, 3), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_11_117 = true := rfl

private def c2_11_128 : Cert :=
  decode [61832299283504, 61832299283500, 61832299283496, 61832299283492, 61832432976928, 61832430634012, 61832432976920, 61832430634004, 61832432993296, 61832303477772, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11_128 : checkCert 16 2 [(1, 14), (14, 1), (11, 0), (4, 15), (0, 2), (15, 13)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_11_128 = true := rfl

private def c2_11 : Cert :=
  .C 1 (.cons 1 c2_11_1 (.cons 3 c2_11_2 (.cons 4 c2_11_13 (.cons 5 c2_11_24 (.cons 6 c2_11_35 (.cons 7 c2_11_46 (.cons 8 c2_11_65 (.cons 9 c2_11_84 (.cons 10 c2_11_95 (.cons 11
  c2_11_106 (.cons 12 c2_11_117 (.cons 14 c2_11_128 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_11 : checkCert 16 2 [(11, 0), (4, 15), (0, 2), (15, 13)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_11 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_11_1 (checkedCCons h2_11_2 (checkedCCons h2_11_13 (checkedCCons h2_11_24 (checkedCCons h2_11_35 (checkedCCons h2_11_46 (checkedCCons h2_11_65 (checkedCCons
  h2_11_84 (checkedCCons h2_11_95 (checkedCCons h2_11_106 (checkedCCons h2_11_117 (checkedCCons h2_11_128 (by rfl)))))))))))))

private def c2_12_1 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_1 : checkCert 16 2 [(1, 1), (14, 14), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_12_1 = true := rfl

private def c2_12_2 : Cert :=
  decode [66230412657664]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_2 : checkCert 16 2 [(1, 3), (14, 12), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_12_2 = true := rfl

private def c2_12_3 : Cert :=
  decode [66488107811892, 66488107811884, 52949379976232, 66488107811876, 66488107811872, 66488107811868, 66488107811864, 66488109646868, 66488109892624, 66470863717384, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_3 : checkCert 16 2 [(1, 4), (14, 11), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_12_3 = true := rfl

private def c2_12_14 : Cert :=
  decode [66504218133556, 52966559845420, 52949379976232, 52932200107044, 66504220476448, 66504220476444, 53037883984920, 66504219968532, 53034527542288, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_14 : checkCert 16 2 [(1, 5), (14, 10), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_12_14 = true := rfl

private def c2_12_25 : Cert :=
  decode [66504221000756, 52966559583276, 52949379714088, 52932200107044, 53038017940512, 53038420855836, 53038420855832, 66503952581652, 53018083986448, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_25 : checkCert 16 2 [(1, 6), (14, 9), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_12_25 = true := rfl

private def c2_12_36 : Cert :=
  decode [66504221000756, 66504221000748, 66504221000744, 66504221000740, 66504221000736, 66504221000732, 53038420855832, 66503952581652, 53018083986448, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_36 : checkCert 16 2 [(1, 7), (14, 8), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_12_36 = true := rfl

private def c2_12_47 : Cert :=
  decode [66504149697588, 66452677215276, 52949379714088, 52932199844900, 53038420855840, 53038418758684, 53038418496536, 53038420855828, 53018083986448, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_47 : checkCert 16 2 [(1, 8), (14, 7), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c2_12_47 = true := rfl

private def c2_12_58 : Cert :=
  decode [66504149173300, 52966480202796, 52949300333608, 53018099452964, 53018097617952, 53018097355804, 53018097093656, 53018099452948, 53018085870608, 66470997394440, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_58 : checkCert 16 2 [(1, 9), (14, 6), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c2_12_58 = true := rfl

private def c2_12_69 : Cert :=
  decode [66469723112500, 52966480202796, 53018099452968, 53017684266020, 53018097617952, 53018097355804, 53018097093656, 53018099452948, 53018083986448, 66470796854280, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_69 : checkCert 16 2 [(1, 10), (14, 5), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c2_12_69 = true := rfl

private def c2_12_80 : Cert :=
  decode [66469722850356, 66452677461036, 66452744324136, 66452677461028, 66452677461024, 66452677461020, 66452677461016, 66452677461012, 66487104062480, 66470796592136, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_80 : checkCert 16 2 [(1, 11), (14, 4), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c2_12_80 = true := rfl

private def c2_12_91 : Cert :=
  decode [66452677460992]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_91 : checkCert 16 2 [(1, 12), (14, 3), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c2_12_91 = true := rfl

private def c2_12_92 : Cert :=
  decode [61779685934128, 61779685934124, 61779685934120, 61779685934116, 61779819627552, 61779817022492, 61779819627544, 61779817022484, 61779819643920, 61779690128396, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12_92 : checkCert 16 2 [(1, 14), (14, 1), (12, 0), (3, 15), (0, 2), (15, 13)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] c2_12_92 = true := rfl

private def c2_12 : Cert :=
  .C 1 (.cons 1 c2_12_1 (.cons 3 c2_12_2 (.cons 4 c2_12_3 (.cons 5 c2_12_14 (.cons 6 c2_12_25 (.cons 7 c2_12_36 (.cons 8 c2_12_47 (.cons 9 c2_12_58 (.cons 10 c2_12_69 (.cons 11
  c2_12_80 (.cons 12 c2_12_91 (.cons 14 c2_12_92 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_12 : checkCert 16 2 [(12, 0), (3, 15), (0, 2), (15, 13)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_12 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h2_12_1 (checkedCCons h2_12_2 (checkedCCons h2_12_3 (checkedCCons h2_12_14 (checkedCCons h2_12_25 (checkedCCons h2_12_36 (checkedCCons h2_12_47 (checkedCCons h2_12_58
  (checkedCCons h2_12_69 (checkedCCons h2_12_80 (checkedCCons h2_12_91 (checkedCCons h2_12_92 (by rfl)))))))))))))

private def c2_13 : Cert :=
  decode [57416141768760, 57416141768752, 57416141768748, 66469924193328, 66469923390508, 66469924193320, 57416140195876, 66469924193312, 66469924193308, 57416139409432,
  66469924193300, 66469924193296, 66469727306764, 10346, 57381781768240, 66469924176940, 66469924176936, 66469924176932, 66469924176928, 66469924176924, 66469924176920,
  57435393624084, 66469924176912, 66453818049548, 10342, 66469857084464, 66504149697580, 66504149697576, 66504149697572, 66504149697568, 66504149697564, 66504149697560,
  66504149697556, 66504149697552, 66453683848204, 10338, 66504149713968, 66504221000748, 66504149713960, 66504149713956, 66504149713952, 66504149713948, 66504149713944,
  66504149697556, 66504221000720, 66453817787404, 10334, 66504221000752, 57364601899052, 66504221000744, 66504221000740, 66504221000736, 66504221000732, 66504221000728,
  57435393624084, 57435393624080, 66504086799372, 10330, 57381782030384, 57364602161196, 57347422292008, 57435058079780, 57313053908000, 57434923862044, 57434856753176,
  57435460503572, 66504220214288, 66504086799372, 10326, 66212097176592, 66212097176588, 66212230349828, 12353]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h2_13 : checkCert 16 2 [(13, 0), (2, 15), (0, 2), (15, 13)] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14] c2_13 = true := rfl

private def c3_3_1 : Cert :=
  decode [61831158187008]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_1 : checkCert 16 3 [(1, 1), (14, 14), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_3_1 = true := rfl

private def c3_3_2 : Cert :=
  decode [66212025091072]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_2 : checkCert 16 3 [(1, 2), (14, 13), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_3_2 = true := rfl

private def c3_3_3 : Cert :=
  decode [66230282617908, 66230282617900, 66230282617896, 66230282617892, 66230282617888, 66230282617884, 66230282617880, 66177798853652, 66230282617872, 66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_3 : checkCert 16 3 [(1, 4), (14, 11), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_3_3 = true := rfl

private def c3_3_14 : Cert :=
  decode [66504086258740, 66504086258732, 66504086258728, 66504086258724, 66504086258720, 66504086258716, 66504086258712, 66504086258708, 66504086258704, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_14 : checkCert 16 3 [(1, 5), (14, 10), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_3_14 = true := rfl

private def c3_3_25 : Cert :=
  decode [57435267794996, 53862869429484, 66453817525288, 66453817525284, 66453817525280, 66453817525276, 66453817525272, 66453817525268, 66177597509648, 66177732184072, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_25 : checkCert 16 3 [(1, 6), (14, 9), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_3_25 = true := rfl

private def c3_3_36 : Cert :=
  decode [57435267532852, 66453817525292, 66453818049576, 66453817525284, 66453817525280, 66453817525276, 66453817525272, 66453818049556, 66453817525264, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_36 : checkCert 16 3 [(1, 7), (14, 8), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_3_36 = true := rfl

private def c3_3_47 : Cert :=
  decode [57435392870452, 66453817525292, 66453818049576, 66453818049572, 66453818049568, 66453818049564, 66453818049560, 66453818049556, 66453818049552, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_47 : checkCert 16 3 [(1, 8), (14, 7), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_3_47 = true := rfl

private def c3_3_58 : Cert :=
  decode [57416141015092, 48620039639084, 66453817787444, 66729769437228, 66729769699368, 66453817787424, 66453817803804, 66453817803796, 66453817803792, 66453688288264, 8361,
  66453817525284, 66091900259360, 66109080128540, 66453817525272, 66143439866900, 66177597509648, 66177732478984, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_58 : checkCert 16 3 [(1, 9), (14, 6), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_3_58 = true := rfl

private def c3_3_77 : Cert :=
  decode [66453684094004, 53862869429484, 66453818065960, 66453684094004, 66729702852652, 66453816738852, 66453816738848, 66453816738844, 66453817803800, 66453817803792,
  66453688288264, 8357, 53862952198368, 53862948003036, 66177463752728, 66453818065940, 66177597968400, 66177732478984, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_77 : checkCert 16 3 [(1, 10), (14, 5), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_3_77 = true := rfl

private def c3_3_96 : Cert :=
  decode [66469727044660, 66453751202860, 66453751202856, 66453751202852, 66453751202848, 66453751202844, 66453751202840, 53813742228692, 66453751202832, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_96 : checkCert 16 3 [(1, 11), (14, 4), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_3_96 = true := rfl

private def c3_3_107 : Cert :=
  decode [61832236368896]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_107 : checkCert 16 3 [(1, 13), (14, 2), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_3_107 = true := rfl

private def c3_3_108 : Cert :=
  decode [61832236368896]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3_108 : checkCert 16 3 [(1, 14), (14, 1), (3, 0), (12, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_3_108 = true := rfl

private def c3_3 : Cert :=
  .C 1 (.cons 1 c3_3_1 (.cons 2 c3_3_2 (.cons 4 c3_3_3 (.cons 5 c3_3_14 (.cons 6 c3_3_25 (.cons 7 c3_3_36 (.cons 8 c3_3_47 (.cons 9 c3_3_58 (.cons 10 c3_3_77 (.cons 11 c3_3_96 (.cons
  13 c3_3_107 (.cons 14 c3_3_108 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_3 : checkCert 16 3 [(3, 0), (12, 15), (0, 3), (15, 12)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_3 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_3_1 (checkedCCons h3_3_2 (checkedCCons h3_3_3 (checkedCCons h3_3_14 (checkedCCons h3_3_25 (checkedCCons h3_3_36 (checkedCCons h3_3_47 (checkedCCons h3_3_58
  (checkedCCons h3_3_77 (checkedCCons h3_3_96 (checkedCCons h3_3_107 (checkedCCons h3_3_108 (by rfl)))))))))))))

private def c3_4_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_1 : checkCert 16 3 [(1, 1), (14, 14), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_4_1 = true := rfl

private def c3_4_2 : Cert :=
  decode [66212229563444, 66212229563440, 66212229563432, 66212229563428, 66212229563424, 66212229563420, 66212229563416, 66212229563412, 66212025091084, 66212091151368, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_2 : checkCert 16 3 [(1, 2), (14, 13), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_4_2 = true := rfl

private def c3_4_13 : Cert :=
  decode [66230411854900, 66230412657712, 44050194902056, 66160617328676, 66160617590816, 66436573712476, 66160618115096, 66230411592724, 66230412657676, 66194978374664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_13 : checkCert 16 3 [(1, 4), (14, 11), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_4_13 = true := rfl

private def c3_4_24 : Cert :=
  decode [66487040885812, 53035279060016, 66436571087924, 66778901514284, 66160617066532, 66160617066528, 66487040885788, 66487040885784, 66487040885776, 66470863701000, 8361,
  66160617328676, 66160618704928, 66160617852956, 66160618115096, 66436574233652, 66778901514284, 66778901776420, 66160619163680, 66160618378268, 66231293446168, 66488047502352,
  66470863717384, 8341, 66452677215244, 66194778130440, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_24 : checkCert 16 3 [(1, 5), (14, 10), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_4_24 = true := rfl

private def c3_4_51 : Cert :=
  decode [57435459717172, 53035279060016, 66504019690548, 66778901514284, 66778901809192, 66778901809184, 66504220754972, 66712321394708, 66504153908240, 66504153629704, 8361,
  66504019690548, 66778901514284, 66778901776424, 66778901776416, 66504149451804, 66712321394708, 66504153629712, 66504153629704, 8357, 66160617590816, 66160617852956,
  66504019690548, 66778901514284, 66778901776424, 66778901776416, 66504149451804, 66712522459156, 66504153629712, 66504153629704, 8345, 66160350990356, 66160485518348,
  66194777835528, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_51 : checkCert 16 3 [(1, 6), (14, 9), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_4_51 = true := rfl

private def c3_4_86 : Cert :=
  decode [57435393624116, 53018086919216, 44221255658536, 66160617328676, 66160617590816, 66504019674164, 66504216544300, 66160618704936, 66778901776420, 66504216560664,
  66504216560660, 66504153891856, 66470863701000, 8349, 66160283881496, 66160350990356, 66160485207052, 66194778130440, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_86 : checkCert 16 3 [(1, 7), (14, 8), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_4_86 = true := rfl

private def c3_4_105 : Cert :=
  decode [66504149697588, 53018086919216, 44221255658536, 66160617328676, 66436638180404, 66504216822828, 66504216544296, 66778900203556, 66504216560664, 66504216560660,
  66504153891856, 66470997918728, 8353, 66160216772636, 66160283881496, 66160350990356, 66160485207052, 66194778130440, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_105 : checkCert 16 3 [(1, 8), (14, 7), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_4_105 = true := rfl

private def c3_4_124 : Cert :=
  decode [57416141768756, 53018086919216, 61830620599336, 66436637918260, 66778901776428, 66778901776424, 66160619163680, 61728277665820, 66712321394708, 66504153629712,
  66194785994760, 8357, 66160149663776, 66160216772636, 66160283881496, 66436637918260, 66778901514284, 66778901776424, 66778901776416, 66160350729244, 66160350728212,
  66231284303888, 66470996886536, 8341, 66160485518348, 66194778130440, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_124 : checkCert 16 3 [(1, 9), (14, 6), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_4_124 = true := rfl

private def c3_4_151 : Cert :=
  decode [66469924176948, 66504082588720, 66436504224820, 66504216544300, 66778901776420, 66778901776416, 66504216560668, 66504216560664, 66504216560656, 66470997918728, 8361,
  61727542357028, 66160148942880, 66160216051740, 61642378849304, 66436504224820, 66778901514284, 66778901776420, 66778901776416, 66160350729244, 66231293446168, 66231284303888,
  66470996886536, 8341, 66160485518348, 66194778130440, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_151 : checkCert 16 3 [(1, 10), (14, 5), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_4_151 = true := rfl

private def c3_4_178 : Cert :=
  decode [66469857330228, 53018083986480, 66487102997544, 66160082554916, 66160149663776, 61693182618652, 66160283881496, 66160350990356, 66160484469772, 66194778130440, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_178 : checkCert 16 3 [(1, 11), (14, 4), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_4_178 = true := rfl

private def c3_4_189 : Cert :=
  decode [61797003183156, 61779823313968, 61832169260072, 61832169260068, 61832169260064, 61832169260060, 61832169260056, 61832169260052, 61832168489996, 66194778130440, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_189 : checkCert 16 3 [(1, 13), (14, 2), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_4_189 = true := rfl

private def c3_4_200 : Cert :=
  decode [61832430617600]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4_200 : checkCert 16 3 [(1, 14), (14, 1), (4, 0), (11, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_4_200 = true := rfl

private def c3_4 : Cert :=
  .C 1 (.cons 1 c3_4_1 (.cons 2 c3_4_2 (.cons 4 c3_4_13 (.cons 5 c3_4_24 (.cons 6 c3_4_51 (.cons 7 c3_4_86 (.cons 8 c3_4_105 (.cons 9 c3_4_124 (.cons 10 c3_4_151 (.cons 11 c3_4_178
  (.cons 13 c3_4_189 (.cons 14 c3_4_200 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_4 : checkCert 16 3 [(4, 0), (11, 15), (0, 3), (15, 12)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_4 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_4_1 (checkedCCons h3_4_2 (checkedCCons h3_4_13 (checkedCCons h3_4_24 (checkedCCons h3_4_51 (checkedCCons h3_4_86 (checkedCCons h3_4_105 (checkedCCons h3_4_124
  (checkedCCons h3_4_151 (checkedCCons h3_4_178 (checkedCCons h3_4_189 (checkedCCons h3_4_200 (by rfl)))))))))))))

private def c3_5_1 : Cert :=
  decode [61831023969280]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_1 : checkCert 16 3 [(1, 1), (14, 14), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_5_1 = true := rfl

private def c3_5_2 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212230349840, 66212025091084, 66212092199944, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_2 : checkCert 16 3 [(1, 2), (14, 13), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_5_2 = true := rfl

private def c3_5_13 : Cert :=
  decode [66230412657716, 66230412657716, 66230412657704, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412657684, 66230411592712, 8369, 66143436936236,
  66143437460516, 66143437722656, 66230412657716, 66230412657704, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412657684, 66230411592712, 8349,
  66143438246936, 66230412657716, 66230412657704, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412657684, 66230411871240, 8337, 66177798294540,
  66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_13 : checkCert 16 3 [(1, 4), (14, 11), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_5_13 = true := rfl

private def c3_5_48 : Cert :=
  decode [66143439336500, 66503952581680, 66143436936236, 66503951516708, 66503952565300, 66145587071020, 66487644869732, 66487644869728, 66503952303132, 66503952319512,
  66503952319504, 66503952565256, 8353, 66503951516700, 66503951516696, 66143238230032, 66503952581644, 66194710726664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_48 : checkCert 16 3 [(1, 5), (14, 10), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_5_48 = true := rfl

private def c3_5_67 : Cert :=
  decode [66143439336500, 66503952581684, 53000907050028, 66177799030824, 53035278797856, 53035278060572, 66503952319508, 66503952303120, 66503952303112, 8369, 66143436936236,
  66503952581684, 39945284114540, 66503951516712, 66503951516704, 66503951516700, 66503952319508, 66503952319504, 66503952303112, 8357, 66143437722656, 66143437984796,
  66503952581684, 66695015732396, 66503951516712, 66503951516704, 66503951516700, 66503952319508, 66503952319504, 66503952303112, 8345, 66143238230032, 66177530858508,
  66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_67 : checkCert 16 3 [(1, 6), (14, 9), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_5_67 = true := rfl

private def c3_5_102 : Cert :=
  decode [66143439336500, 66419391218736, 66143436936236, 66143437460516, 66419391218720, 66419391218716, 66419391218712, 66143238230032, 66419391218700, 66470930826248, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_102 : checkCert 16 3 [(1, 7), (14, 8), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_5_102 = true := rfl

private def c3_5_113 : Cert :=
  decode [66143380845620, 66503952565296, 66504149713972, 48602793381932, 48620037738536, 48619906142244, 66503952319512, 66503952319508, 48620037738512, 66503952303112, 8365,
  66143437460516, 66503952565280, 66503952565276, 66503952565272, 66143238231056, 66503952565260, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_113 : checkCert 16 3 [(1, 8), (14, 7), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_5_113 = true := rfl

private def c3_5_132 : Cert :=
  decode [57416133150772, 53018086919216, 48620039114796, 66503952303156, 66503952303148, 66143439295528, 66503952319520, 66143372448796, 66503952319508, 66503952319504,
  66194920441864, 8357, 66142969795616, 66143036904476, 66143104013336, 66143237246992, 66177531169804, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_132 : checkCert 16 3 [(1, 9), (14, 6), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_5_132 = true := rfl

private def c3_5_151 : Cert :=
  decode [66143380845620, 53018086919216, 66469924176948, 66503952565292, 66503952565284, 66503952565280, 66503952565276, 66503952565272, 66503952565264, 66503952565256, 8365,
  66469923144756, 61796597377068, 66142903030820, 66503952319520, 66143370351644, 66142903030808, 66503952319504, 66503952565256, 8357, 66469923144756, 61796530265132,
  61986384930916, 66503952303136, 66142969533468, 66503952319512, 66503952319504, 66503952565256, 8353, 66469923144756, 61831030507564, 66143036906532, 66503952303136,
  66143036642332, 66503952319512, 66503952319504, 66503952565256, 8349, 66469923144756, 61831030245420, 66143104357412, 66503952319520, 66143103751196, 66143104357400,
  66503952319504, 66503952565256, 8345, 66143238230032, 66177531169804, 66194710497288, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_151 : checkCert 16 3 [(1, 10), (14, 5), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_5_151 = true := rfl

private def c3_5_202 : Cert :=
  decode [66469857330228, 53018085608496, 66487103259700, 66487103013928, 66487103013924, 66487103013920, 66487103013916, 66487103013912, 66487103013908, 66487103013896, 8365,
  66142902686756, 66142969795616, 66143036904476, 66487102751796, 66487103013928, 66487103013924, 66487103013920, 66487103013916, 66487103013912, 66487103013908, 66487103013896,
  8345, 66143238231056, 66177529859084, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_202 : checkCert 16 3 [(1, 11), (14, 4), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_5_202 = true := rfl

private def c3_5_229 : Cert :=
  decode [61797004215348, 61779824346160, 61832165065772, 66142902686756, 61832431666220, 61832299283496, 61832432206884, 61832432206880, 61832432206876, 61832432206872,
  61832432206868, 61832432206864, 8353, 66143036904476, 66143104013336, 61832432469008, 61832236368908, 61832303477768, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_229 : checkCert 16 3 [(1, 13), (14, 2), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_5_229 = true := rfl

private def c3_5_248 : Cert :=
  decode [61797004215348, 61832299283500, 66143439295528, 61832299283492, 61832432206880, 61832432206876, 61832432206872, 61832432206868, 61832432206864, 61832432206856, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5_248 : checkCert 16 3 [(1, 14), (14, 1), (5, 0), (10, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_5_248 = true := rfl

private def c3_5 : Cert :=
  .C 1 (.cons 1 c3_5_1 (.cons 2 c3_5_2 (.cons 4 c3_5_13 (.cons 5 c3_5_48 (.cons 6 c3_5_67 (.cons 7 c3_5_102 (.cons 8 c3_5_113 (.cons 9 c3_5_132 (.cons 10 c3_5_151 (.cons 11 c3_5_202
  (.cons 13 c3_5_229 (.cons 14 c3_5_248 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_5 : checkCert 16 3 [(5, 0), (10, 15), (0, 3), (15, 12)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_5 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_5_1 (checkedCCons h3_5_2 (checkedCCons h3_5_13 (checkedCCons h3_5_48 (checkedCCons h3_5_67 (checkedCCons h3_5_102 (checkedCCons h3_5_113 (checkedCCons h3_5_132
  (checkedCCons h3_5_151 (checkedCCons h3_5_202 (checkedCCons h3_5_229 (checkedCCons h3_5_248 (by rfl)))))))))))))

private def c3_6_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_1 : checkCert 16 3 [(1, 1), (14, 14), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_6_1 = true := rfl

private def c3_6_2 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349864, 66212230349856, 66212230349852, 66212230349844, 66212230349840, 66212025091084, 66212092199944, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_2 : checkCert 16 3 [(1, 2), (14, 13), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_6_2 = true := rfl

private def c3_6_13 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657708, 66230412657704, 66230412657696, 66230412657692, 66230412657684, 66230412657680, 66230412657676, 66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_13 : checkCert 16 3 [(1, 4), (14, 11), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_6_13 = true := rfl

private def c3_6_24 : Cert :=
  decode [57434856753204, 52880647654448, 48482601144364, 66504216822836, 66504219706412, 66504219690020, 66504219690016, 66504219690012, 66504219690008, 66504220754960,
  66504153629704, 8361, 66504216822836, 66504219706412, 66504219690020, 66504219690016, 66504219690012, 66504219690008, 66504220754960, 66504153629704, 8353, 66504216822836,
  66504219706412, 66504219690020, 66504219690016, 66504219690012, 66504219690008, 66504220754960, 66504153629704, 8349, 66504219968564, 66504219706412, 66504219952164,
  66504219952160, 66504219952156, 66504219952152, 66504220754960, 66504153629704, 8341, 66504015217716, 66779094747180, 57278694173732, 66160618180640, 66160618180636,
  66231486416920, 66231486416912, 66504153629704, 8337, 66504216822836, 66504086799404, 66504086799396, 66504086799392, 66504086799388, 66504086799384, 66504086799376,
  66504149697544, 8333, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_24 : checkCert 16 3 [(1, 5), (14, 10), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_6_24 = true := rfl

private def c3_6_83 : Cert :=
  decode [66126259467316, 66126259318832, 66504219690036, 66778891290668, 66779094452264, 48637151612960, 48637151612956, 66231486122004, 66504148386832, 66504153908232, 8365,
  66402213189736, 57435460470836, 66779027638316, 66778767591464, 66211689011232, 66211689011228, 66231485106196, 66231419308048, 66504153908232, 8353, 66402213976156,
  66401947113556, 66160283881488, 66177463749644, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_83 : checkCert 16 3 [(1, 6), (14, 9), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_6_83 = true := rfl

private def c3_6_110 : Cert :=
  decode [57435393624116, 66402211349556, 66486902457388, 53018085346344, 66486902473764, 53018085346328, 66486902457364, 66194977851408, 66470599459848, 8369, 66504216822828,
  57435125188660, 66779026556972, 66779093665832, 44204746871844, 66231486416920, 66231150872596, 66231419275280, 66504153629704, 8361, 57435458373684, 66779026032684,
  57312987061288, 66126257856548, 66212090091544, 66231157917716, 66231419275280, 66504153629704, 8353, 66504216822836, 66503885456428, 66126258117672, 66126258117668,
  66504216560664, 66504216560660, 66504153891856, 66504153629704, 8349, 66503952565300, 66503885456428, 66779094747176, 66125991253028, 66231486416920, 66231217981460,
  66504153891856, 66504153629704, 8341, 66504216822800, 66177463749644, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_110 : checkCert 16 3 [(1, 7), (14, 8), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_6_110 = true := rfl

private def c3_6_161 : Cert :=
  decode [66504149697588, 53017482890288, 48619436380204, 57435124926516, 66779026556972, 66778826311720, 44221857272868, 44221389870104, 66231485073428, 66231419308048,
  66195054430216, 8361, 57435393624116, 66779026032684, 57415661263912, 61796396047396, 61710496701464, 66231157917716, 66126192582672, 66470997656584, 8353, 66504149697588,
  66503885456428, 66125857037352, 66125857037348, 66504216560664, 66504216560660, 66504153891856, 66470997918728, 8349, 66504148665396, 66503885456428, 66125991253032,
  66125991253028, 66231486416920, 66231485335572, 66504153891856, 66470996886536, 8341, 66160283881488, 66503885194292, 66453818049580, 66453818049576, 66453818049572,
  66453818049560, 66453818049556, 66453818049552, 66503885456392, 8333, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_161 : checkCert 16 3 [(1, 8), (14, 7), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_6_161 = true := rfl

private def c3_6_212 : Cert :=
  decode [57416139409460, 53017482890288, 48619436380204, 57435392313396, 66779026556972, 66779093665832, 44221389870112, 44221389870108, 44221389870100, 66231419275280,
  66195054430216, 8361, 57435393624116, 66779026032684, 66779093436456, 66091899688992, 66091832842268, 66231157917716, 66194509404176, 66195054430216, 8353, 57435393624116,
  57415529406508, 66779093436456, 66109079558176, 66109012711452, 66231485106196, 66231417702416, 66195054430216, 8349, 57435393624116, 66779025508396, 66125991597096,
  66125991597088, 66125990990876, 66231485335572, 66231419275280, 66195053611016, 8341, 57435393624116, 66160619788332, 66779094452264, 66160282636320, 66160282636316,
  66231486122004, 66160283619344, 66194778130440, 8337, 66177462488076, 66194643912712, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_212 : checkCert 16 3 [(1, 9), (14, 6), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_6_212 = true := rfl

private def c3_6_263 : Cert :=
  decode [57416139409460, 53017482890288, 48619436380204, 66469924176948, 66503883359276, 61745323840548, 66503948125216, 66503948125212, 61744856437784, 66504151794704,
  66470997918728, 8361, 66469924176948, 66761981691948, 66761586116644, 61710496701472, 61710496701468, 61710496701464, 66231417997328, 66470997918728, 8353, 66469924176948,
  66761981691948, 66125857037348, 66125857037344, 66125856775196, 66231485106200, 66231419275280, 66470997918728, 8349, 66469923144756, 66503883359276, 66125991597092,
  66125991597088, 66125990990876, 66125990990872, 66504151794704, 66470996886536, 8341, 66160283881488, 66177463749644, 66194643912712, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_263 : checkCert 16 3 [(1, 10), (14, 5), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_6_263 = true := rfl

private def c3_6_306 : Cert :=
  decode [66469857330228, 53017482890288, 61762036305964, 66487102997544, 66487102751776, 66487102751772, 66469857330228, 66487102751784, 66487102751780, 66487102751776,
  66487102751772, 66487102751768, 66487102751764, 66486974284808, 8341, 66469857330228, 66487101948968, 66487103783972, 66160282636320, 66487103800348, 66160283619352,
  66487103800340, 66486974284808, 8337, 66487102751796, 66486907175976, 66486907175972, 66486907175968, 66486907175964, 66486907175960, 66486907175956, 66487102751752, 8333,
  66194643912712, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_306 : checkCert 16 3 [(1, 11), (14, 4), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_6_306 = true := rfl

private def c3_6_341 : Cert :=
  decode [61797004215348, 61779824346160, 61832165065772, 61832097956904, 61832299283500, 61832299283496, 61832432976932, 61832432976928, 61832431141916, 61832432993304,
  61832431141908, 61832432993296, 8353, 61832299283500, 61832299283496, 61832432976932, 61832432976928, 61832431141916, 66231486122008, 61832431141908, 61832432993296, 8349,
  66143439919124, 61676739914768, 61832236368908, 61832303477768, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_341 : checkCert 16 3 [(1, 13), (14, 2), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_6_341 = true := rfl

private def c3_6_368 : Cert :=
  decode [61831829521408]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6_368 : checkCert 16 3 [(1, 14), (14, 1), (6, 0), (9, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_6_368 = true := rfl

private def c3_6 : Cert :=
  .C 1 (.cons 1 c3_6_1 (.cons 2 c3_6_2 (.cons 4 c3_6_13 (.cons 5 c3_6_24 (.cons 6 c3_6_83 (.cons 7 c3_6_110 (.cons 8 c3_6_161 (.cons 9 c3_6_212 (.cons 10 c3_6_263 (.cons 11 c3_6_306
  (.cons 13 c3_6_341 (.cons 14 c3_6_368 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_6 : checkCert 16 3 [(6, 0), (9, 15), (0, 3), (15, 12)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_6 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_6_1 (checkedCCons h3_6_2 (checkedCCons h3_6_13 (checkedCCons h3_6_24 (checkedCCons h3_6_83 (checkedCCons h3_6_110 (checkedCCons h3_6_161 (checkedCCons h3_6_212
  (checkedCCons h3_6_263 (checkedCCons h3_6_306 (checkedCCons h3_6_341 (checkedCCons h3_6_368 (by rfl)))))))))))))

private def c3_7_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_1 : checkCert 16 3 [(1, 1), (14, 14), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_7_1 = true := rfl

private def c3_7_2 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349864, 66212230349860, 66212230349848, 66212230349844, 66212230349840, 66212025091084, 66212092199944, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_2 : checkCert 16 3 [(1, 2), (14, 13), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_7_2 = true := rfl

private def c3_7_13 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657708, 66230412657704, 66230412657700, 66230412657688, 66230412657684, 66230412657680, 66230412657676, 66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_13 : checkCert 16 3 [(1, 4), (14, 11), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_7_13 = true := rfl

private def c3_7_24 : Cert :=
  decode [57435460470836, 53035277536304, 66211753761836, 66504216822836, 44204277112876, 66504220754980, 44239039239200, 66504220754972, 44239104857112, 66504220738576,
  66504153629704, 8361, 66211754286116, 66211755071512, 66504219968564, 66211889026092, 66504220754980, 66211889026080, 66504220754972, 66211889026072, 66231486122000,
  66504153629704, 8341, 66160617852944, 66504082605068, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_24 : checkCert 16 3 [(1, 5), (14, 10), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_7_24 = true := rfl

private def c3_7_51 : Cert :=
  decode [57434923862068, 52897827834928, 66109077199916, 66385033321576, 57435055982644, 57329697167404, 66504219444264, 39703687731232, 39703687731228, 66504220754964,
  66194576514064, 66504153629704, 8357, 66384700136536, 66143036906516, 66160216775696, 66177799605260, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_51 : checkCert 16 3 [(1, 6), (14, 9), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_7_51 = true := rfl

private def c3_7_70 : Cert :=
  decode [66504149697588, 52897760676912, 48499714166828, 44101667659816, 39703621146660, 66108744275992, 66143036906516, 66160216772624, 66177396640780, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_70 : checkCert 16 3 [(1, 7), (14, 8), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_7_70 = true := rfl

private def c3_7_81 : Cert :=
  decode [66504149697588, 53018086919216, 48499714170924, 44101667659816, 66109077724196, 66108744275992, 66143036906516, 66160216772624, 66177396640780, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_81 : checkCert 16 3 [(1, 8), (14, 7), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_7_81 = true := rfl

private def c3_7_92 : Cert :=
  decode [57416139671604, 53017549999152, 48619503489068, 44221456982056, 61727743678500, 66108744277016, 66143036906516, 66160216775696, 66177396952076, 66194576803848, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_92 : checkCert 16 3 [(1, 9), (14, 6), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_7_92 = true := rfl

private def c3_7_103 : Cert :=
  decode [57416139671604, 53017549999152, 48619503489068, 66469924176948, 66504147862572, 61744923022372, 61744923546656, 61744923546652, 61744923546648, 66231419275280,
  66470997918728, 8361, 61727743678500, 66108744275992, 66469923144756, 66143036904492, 66143036904484, 66143036904480, 66143036642332, 66143036642328, 66231419275280,
  66470996886536, 8341, 67264038690064, 66177396952076, 66194576803848, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_103 : checkCert 16 3 [(1, 10), (14, 5), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_7_103 = true := rfl

private def c3_7_130 : Cert :=
  decode [57416139671604, 53017549999152, 61762103414828, 61744923549736, 61727743678500, 66108744277016, 66143036906516, 66469856298036, 66486839542824, 66486839559204,
  66160216772640, 66160216772636, 66160216510488, 66486839559188, 66486973252616, 8337, 66177396644876, 66194576803848, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_130 : checkCert 16 3 [(1, 11), (14, 4), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_7_130 = true := rfl

private def c3_7_149 : Cert :=
  decode [61797002118196, 61779283282992, 66108408732716, 61744923546664, 61727743678500, 61693918453784, 66143036906516, 66160216775696, 66177396165644, 61832301380616, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_149 : checkCert 16 3 [(1, 13), (14, 2), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_7_149 = true := rfl

private def c3_7_160 : Cert :=
  decode [61831896630272]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7_160 : checkCert 16 3 [(1, 14), (14, 1), (7, 0), (8, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_7_160 = true := rfl

private def c3_7 : Cert :=
  .C 1 (.cons 1 c3_7_1 (.cons 2 c3_7_2 (.cons 4 c3_7_13 (.cons 5 c3_7_24 (.cons 6 c3_7_51 (.cons 7 c3_7_70 (.cons 8 c3_7_81 (.cons 9 c3_7_92 (.cons 10 c3_7_103 (.cons 11 c3_7_130
  (.cons 13 c3_7_149 (.cons 14 c3_7_160 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_7 : checkCert 16 3 [(7, 0), (8, 15), (0, 3), (15, 12)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_7_1 (checkedCCons h3_7_2 (checkedCCons h3_7_13 (checkedCCons h3_7_24 (checkedCCons h3_7_51 (checkedCCons h3_7_70 (checkedCCons h3_7_81 (checkedCCons h3_7_92
  (checkedCCons h3_7_103 (checkedCCons h3_7_130 (checkedCCons h3_7_149 (checkedCCons h3_7_160 (by rfl)))))))))))))

private def c3_8_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_1 : checkCert 16 3 [(1, 1), (14, 14), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_8_1 = true := rfl

private def c3_8_2 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349864, 66212230349860, 66212230349848, 66212230349844, 66212230349840, 66212025091084, 66212092199944, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_2 : checkCert 16 3 [(1, 2), (14, 13), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_8_2 = true := rfl

private def c3_8_13 : Cert :=
  decode [66230412657716, 66230412657712, 66230412657708, 66230412657704, 66230412657700, 66230412657688, 66230412657684, 66230412657680, 66230412657676, 66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_13 : checkCert 16 3 [(1, 4), (14, 11), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_8_13 = true := rfl

private def c3_8_24 : Cert :=
  decode [57313062553652, 52915007704112, 66504216544308, 66504214971436, 66504216560676, 66504216560672, 66504214971420, 48516959113240, 66504216544272, 66504153629704, 8365,
  66504216822836, 66504219165740, 66504220754980, 66779092912160, 66504220754972, 44118914372632, 66504220754960, 66504153629704, 8361, 35340001220644, 66211821658136,
  66504219968564, 66504219165740, 66504220754980, 66211890336800, 66504220754972, 66211890336792, 66504220754960, 66504153629704, 8341, 66160617594896, 66504082605068,
  66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_24 : checkCert 16 3 [(1, 5), (14, 10), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_8_24 = true := rfl

private def c3_8_59 : Cert :=
  decode [66504219182132, 52915007704112, 48516959113260, 66367853453416, 57434989398068, 57312651515948, 35339867266088, 35340000958496, 35340000958492, 66211689013268,
  66504153908240, 66504153629704, 8357, 66211821656088, 66143437725716, 66160617590800, 66177797458956, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_59 : checkCert 16 3 [(1, 6), (14, 9), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_8_59 = true := rfl

private def c3_8_78 : Cert :=
  decode [66504149697588, 52914940546096, 48516894036012, 44118847527976, 35339934373924, 35425898470424, 66142969798676, 35425897946128, 66177799605260, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_78 : checkCert 16 3 [(1, 7), (14, 8), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_8_78 = true := rfl

private def c3_8_89 : Cert :=
  decode [66504149697588, 52914940546096, 48516894036012, 44118847527976, 35339934373924, 66125789927448, 66142969798676, 66160149663760, 66177329531916, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_89 : checkCert 16 3 [(1, 8), (14, 7), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_8_89 = true := rfl

private def c3_8_100 : Cert :=
  decode [66504147878964, 53018086919216, 48620038328364, 44118847527976, 66504147878964, 57415730731052, 35425766612008, 61728280025120, 35425900305436, 66091832844308,
  66194509406224, 66470996100104, 8357, 35425898470424, 66142969798676, 66160147894288, 66177329843212, 66470996100104, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_100 : checkCert 16 3 [(1, 9), (14, 6), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_8_100 = true := rfl

private def c3_8_119 : Cert :=
  decode [57415663650868, 53017617108016, 48619570597932, 66469924176948, 61796530263084, 61744990131236, 61744990655520, 61744990655516, 61744990655512, 66231419275280,
  66470997918728, 8361, 61710698027044, 66125789927448, 66469923144756, 66142969795628, 66142969795620, 66779092912160, 66142969533468, 66142969533464, 66231419275280,
  66470996886536, 8341, 66160149663760, 66177329843212, 66195052824584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_119 : checkCert 16 3 [(1, 10), (14, 5), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_8_119 = true := rfl

private def c3_8_146 : Cert :=
  decode [57415663650868, 53017617108016, 61762170523692, 61744990657576, 61710698027044, 61711098321944, 66142969798676, 61711097797648, 66486632465460, 66486906651688,
  66486906651684, 66177329843232, 66486906668060, 66177329269784, 66177730381844, 66486632465416, 8333, 66195052824584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_146 : checkCert 16 3 [(1, 11), (14, 4), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_8_146 = true := rfl

private def c3_8_165 : Cert :=
  decode [61797002380340, 61779350391856, 61762170526764, 61744990655528, 61710698027044, 61711098321944, 61832297448492, 61832298775592, 61831961658404, 61831963214880,
  66142969536540, 61831963231256, 61831963214868, 61832302183440, 8341, 61711097797648, 66177329056780, 61832301642760, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_165 : checkCert 16 3 [(1, 13), (14, 2), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_8_165 = true := rfl

private def c3_8_184 : Cert :=
  decode [61831963739136]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8_184 : checkCert 16 3 [(1, 14), (14, 1), (8, 0), (7, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_8_184 = true := rfl

private def c3_8 : Cert :=
  .C 1 (.cons 1 c3_8_1 (.cons 2 c3_8_2 (.cons 4 c3_8_13 (.cons 5 c3_8_24 (.cons 6 c3_8_59 (.cons 7 c3_8_78 (.cons 8 c3_8_89 (.cons 9 c3_8_100 (.cons 10 c3_8_119 (.cons 11 c3_8_146
  (.cons 13 c3_8_165 (.cons 14 c3_8_184 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_8 : checkCert 16 3 [(8, 0), (7, 15), (0, 3), (15, 12)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_8_1 (checkedCCons h3_8_2 (checkedCCons h3_8_13 (checkedCCons h3_8_24 (checkedCCons h3_8_59 (checkedCCons h3_8_78 (checkedCCons h3_8_89 (checkedCCons h3_8_100
  (checkedCCons h3_8_119 (checkedCCons h3_8_146 (checkedCCons h3_8_165 (checkedCCons h3_8_184 (by rfl)))))))))))))

private def c3_9_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_1 : checkCert 16 3 [(1, 1), (14, 14), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_9_1 = true := rfl

private def c3_9_2 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349864, 66212230349856, 66212230349852, 66212230349844, 66212230349840, 66212025091084, 66212092199944, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_2 : checkCert 16 3 [(1, 2), (14, 13), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_9_2 = true := rfl

private def c3_9_13 : Cert :=
  decode [57330242422836, 66230412657712, 66230412657708, 66230412657704, 66230412657696, 66230412657692, 66230412657684, 66230412657680, 66230412657676, 66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_13 : checkCert 16 3 [(1, 4), (14, 11), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_9_13 = true := rfl

private def c3_9_24 : Cert :=
  decode [57330242422836, 52932187573296, 48534140751916, 66504216544308, 66504218903596, 39755093644324, 66504218919968, 66504220754972, 39755227943960, 66504220754960,
  66504153629704, 8361, 66504216544308, 66779027605548, 66761921660964, 39720867601440, 39720867863580, 66231486416920, 66504220754960, 66504153629704, 8353, 66211620594716,
  66503952303156, 66504218903596, 66504219952164, 66504219952160, 66504219952156, 66504219952152, 66504220754960, 66504153629704, 8341, 66160617328656, 66177797196812,
  66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_24 : checkCert 16 3 [(1, 5), (14, 10), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_9_24 = true := rfl

private def c3_9_59 : Cert :=
  decode [57330242422836, 52932187573296, 66211619546156, 57435125188660, 66779027605548, 66779093665832, 66503683884064, 39755227943964, 39755227943956, 66231417178128,
  66504153629704, 8361, 66211620332576, 66211620594716, 66143437464596, 66160617333776, 66177799605260, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_59 : checkCert 16 3 [(1, 6), (14, 9), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_9_59 = true := rfl

private def c3_9_78 : Cert :=
  decode [57330242160692, 52932187573296, 66504216822828, 57435125188660, 66504214725676, 66504214725672, 66504214725668, 66504214725656, 66504214725652, 66504153891856,
  66504153629704, 8361, 66074718250016, 57435458406452, 66211754286124, 66211754286120, 66211754286116, 66212089830424, 66194977594388, 66231419275280, 66504153629704, 8349,
  66142902690836, 66504216822800, 66177797196812, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_78 : checkCert 16 3 [(1, 7), (14, 8), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_9_78 = true := rfl

private def c3_9_105 : Cert :=
  decode [66504149697588, 52932120415280, 48534073905196, 66504149697588, 66504214725676, 66504214725672, 66504214725668, 66504214725656, 66504214725652, 66504153891856,
  66470997918728, 8361, 66504149697588, 66779026032684, 39806698527784, 39823813123108, 39823477578776, 66504216560660, 66504153891856, 66470997918728, 8353, 66074317431836,
  66142902690836, 66160082560016, 66177799605260, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_105 : checkCert 16 3 [(1, 8), (14, 7), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_9_105 = true := rfl

private def c3_9_132 : Cert :=
  decode [57330166958132, 52932120415280, 48534073905196, 57435392313396, 66779026556972, 39755160228904, 66779092650016, 39755160753180, 39755160753172, 66231419275280,
  66195054430216, 8361, 66074250322976, 66074317431836, 66142902690836, 66160082560016, 66177262734348, 66195054430216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_132 : checkCert 16 3 [(1, 9), (14, 6), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_9_132 = true := rfl

private def c3_9_151 : Cert :=
  decode [57416141768756, 66504081278000, 66469923390516, 66761981986860, 48619906142244, 48620038066208, 66074650354716, 66231486416920, 66231484286992, 66470997132296, 8365,
  66469924176948, 66761981691948, 61745326199844, 66503946290208, 66503948125212, 61745460499480, 66231419275280, 66470997918728, 8361, 66469924176948, 66761981691948,
  66074250321956, 61711100156960, 66074652975132, 66194440462360, 66231419275280, 66470997918728, 8353, 66469924176948, 66761981691948, 66108542950436, 66108542950432,
  66108542688284, 66194442296344, 66194442296336, 66470997918728, 8349, 66469923144756, 66761981691948, 66142902686756, 66503879181344, 66503881016348, 66143370351640,
  66194442294288, 66470996886536, 8341, 66160082554896, 66177262734348, 66195054430216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_151 : checkCert 16 3 [(1, 10), (14, 5), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_9_151 = true := rfl

private def c3_9_202 : Cert :=
  decode [57415730759732, 53017684216880, 61762237632556, 66487102997544, 61727810788384, 66074317431836, 66142902690836, 66160082560016, 66177262429196, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_202 : checkCert 16 3 [(1, 11), (14, 4), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_9_202 = true := rfl

private def c3_9_213 : Cert :=
  decode [61797002642484, 61779824346160, 61832163492908, 61832029537320, 61832030848032, 61832030848028, 61832030848020, 61832030848016, 61832236368908, 61832301904904, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_213 : checkCert 16 3 [(1, 13), (14, 2), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_9_213 = true := rfl

private def c3_9_224 : Cert :=
  decode [61797004215348, 61832299283500, 61832299283496, 61832299283492, 61832432976928, 61832432993308, 66074652976152, 66194442298388, 61832432993296, 61832303477768, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9_224 : checkCert 16 3 [(1, 14), (14, 1), (9, 0), (6, 15), (0, 3), (15, 12)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_9_224 = true := rfl

private def c3_9 : Cert :=
  .C 1 (.cons 1 c3_9_1 (.cons 2 c3_9_2 (.cons 4 c3_9_13 (.cons 5 c3_9_24 (.cons 6 c3_9_59 (.cons 7 c3_9_78 (.cons 8 c3_9_105 (.cons 9 c3_9_132 (.cons 10 c3_9_151 (.cons 11 c3_9_202
  (.cons 13 c3_9_213 (.cons 14 c3_9_224 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_9 : checkCert 16 3 [(9, 0), (6, 15), (0, 3), (15, 12)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_9_1 (checkedCCons h3_9_2 (checkedCCons h3_9_13 (checkedCCons h3_9_24 (checkedCCons h3_9_59 (checkedCCons h3_9_78 (checkedCCons h3_9_105 (checkedCCons h3_9_132
  (checkedCCons h3_9_151 (checkedCCons h3_9_202 (checkedCCons h3_9_213 (checkedCCons h3_9_224 (by rfl)))))))))))))

private def c3_10_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_1 : checkCert 16 3 [(1, 1), (14, 14), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_10_1 = true := rfl

private def c3_10_2 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212230349840, 66212025091084, 66212092199944, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_2 : checkCert 16 3 [(1, 2), (14, 13), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_10_2 = true := rfl

private def c3_10_13 : Cert :=
  decode [66230412657716, 52949367133232, 44170453980204, 66230412379188, 66230412657704, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412657684,
  66230412395528, 8357, 66487509084256, 44101734503452, 44238569477144, 66436572932176, 66453752801356, 66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_13 : checkCert 16 3 [(1, 4), (14, 11), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_10_13 = true := rfl

private def c3_10_32 : Cert :=
  decode [57347413641268, 52949367442480, 44170453979180, 66504216822836, 44204411327532, 66212166371364, 44136093979680, 44136094585884, 44136094585880, 66212165322768,
  66504153629704, 8357, 66504216822836, 44204344218668, 44204813720612, 44118914110496, 44118914374684, 66212167157784, 66212165584912, 66504153629704, 8353, 66504216822836,
  66212165584940, 44204813721636, 66487510657120, 66211756124188, 66212167157784, 44239106088976, 66504153629704, 8349, 66504216822836, 44204811621420, 44238569821220,
  44239037142048, 44238569821212, 44238569821208, 44238569296912, 66504153629704, 8345, 66504018887732, 66160617066540, 66160617066532, 66160617066528, 66160617066524,
  66504019428376, 66504019411984, 66504153629704, 8337, 66504082605068, 66194978932744, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_32 : checkCert 16 3 [(1, 5), (14, 10), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_10_32 = true := rfl

private def c3_10_83 : Cert :=
  decode [57347411314740, 52949367442480, 66504220738612, 66160619456556, 66143439292456, 44170453979168, 44170453979164, 66504220754964, 66504220738576, 66504153908232, 8365,
  57347412330548, 44204411327532, 66143439292456, 44136093979680, 44136094585884, 44136093979668, 66504153629712, 66504153629704, 8357, 57347413641268, 66212165847084,
  66143439292456, 66212166371360, 66211689015324, 66212091955220, 66504153629712, 66504153629704, 8353, 66504219427892, 44204277109804, 66212091955240, 66212166371360,
  66211756124188, 66504152318996, 66504153629712, 66504153629704, 8349, 57347413641268, 66217535879212, 44204814062632, 44239039583264, 66217259350044, 44239039583252,
  66504153629712, 66504153629704, 8345, 66504019690548, 66504019690540, 66504019690536, 66504019690528, 66504019690524, 66504019690516, 66504019690512, 66504153121800, 8337,
  66177799605260, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_83 : checkCert 16 3 [(1, 6), (14, 9), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_10_83 = true := rfl

private def c3_10_142 : Cert :=
  decode [57347346794548, 52949300284464, 44170387133484, 44136027395108, 44118847525920, 66487038788660, 66487040869420, 66487040082984, 66211756121124, 66487040885784,
  66487040885780, 66470930826256, 66470863701000, 8349, 44221991490584, 44221990966288, 66487040607244, 66470930826248, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_142 : checkCert 16 3 [(1, 7), (14, 8), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_10_142 = true := rfl

private def c3_10_161 : Cert :=
  decode [57347346794548, 66504216282160, 44170387132460, 44136027395108, 66504214463540, 66504215757868, 66504216544296, 66504215757860, 66504216560664, 66504216560660,
  66504153891856, 66470997918728, 8353, 44221456978972, 44221991490584, 66504019412020, 66160617066540, 66211890333736, 66160617066532, 66504019428376, 66504019428372,
  66160552316944, 66470997148680, 8337, 66177799605260, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_161 : checkCert 16 3 [(1, 8), (14, 7), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_10_161 = true := rfl

private def c3_10_188 : Cert :=
  decode [57347413674036, 52949300284464, 44170387132460, 57347346794548, 44204746871852, 44221859632168, 66503948125216, 66503946028060, 66504152843284, 66504153367600,
  66504152843308, 66504152843296, 66504152843292, 66504153121808, 66504086537228, 6290, 66194918082568, 8357, 44221524087840, 44221456978972, 44221991490584, 44221990966288,
  66504148649012, 66453817787436, 66453817803816, 66177878510624, 66177878723612, 66453817803796, 66177732496400, 66194844715016, 8333, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_188 : checkCert 16 3 [(1, 9), (14, 6), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_10_188 = true := rfl

private def c3_10_221 : Cert :=
  decode [57347346794548, 52949300284464, 44170387132460, 44221591196708, 44221524087840, 44221456978972, 44221991490584, 44221990966288, 66177878985740, 66194920441864, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_221 : checkCert 16 3 [(1, 10), (14, 5), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_10_221 = true := rfl

private def c3_10_232 : Cert :=
  decode [66469857330228, 52949300286512, 66487103259700, 66487103259688, 66487103259684, 66487103259680, 66487103259676, 66487103259672, 66487103259668, 66486974284808, 8365,
  44221591196708, 44221524087840, 44221456978972, 44221991490584, 44221990966288, 66487102997556, 66486907175976, 66486907175972, 66486907175968, 66486907175964, 66486907175960,
  66486907175956, 66487102997512, 8333, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_232 : checkCert 16 3 [(1, 11), (14, 4), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_10_232 = true := rfl

private def c3_10_259 : Cert :=
  decode [61797002904628, 61779823035440, 61832096908332, 61832097956900, 61832097956896, 61832097956892, 61832097956888, 61832097956880, 61832097186828, 61832097448968, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_259 : checkCert 16 3 [(1, 13), (14, 2), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_10_259 = true := rfl

private def c3_10_270 : Cert :=
  decode [61796664476724, 61745326195756, 61745326199848, 61745326195748, 61745459905568, 61745457808412, 61745459889176, 61745459893268, 66213165758480, 61745330390024, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10_270 : checkCert 16 3 [(1, 14), (14, 1), (10, 0), (5, 15), (0, 3), (15, 12)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_10_270 = true := rfl

private def c3_10 : Cert :=
  .C 1 (.cons 1 c3_10_1 (.cons 2 c3_10_2 (.cons 4 c3_10_13 (.cons 5 c3_10_32 (.cons 6 c3_10_83 (.cons 7 c3_10_142 (.cons 8 c3_10_161 (.cons 9 c3_10_188 (.cons 10 c3_10_221 (.cons 11
  c3_10_232 (.cons 13 c3_10_259 (.cons 14 c3_10_270 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_10 : checkCert 16 3 [(10, 0), (5, 15), (0, 3), (15, 12)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_10_1 (checkedCCons h3_10_2 (checkedCCons h3_10_13 (checkedCCons h3_10_32 (checkedCCons h3_10_83 (checkedCCons h3_10_142 (checkedCCons h3_10_161 (checkedCCons
  h3_10_188 (checkedCCons h3_10_221 (checkedCCons h3_10_232 (checkedCCons h3_10_259 (checkedCCons h3_10_270 (by rfl)))))))))))))

private def c3_11_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_1 : checkCert 16 3 [(1, 1), (14, 14), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_11_1 = true := rfl

private def c3_11_2 : Cert :=
  decode [57364601931828, 66212230349872, 66212230349864, 66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212230349844, 66212025091084, 66212092199944, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_2 : checkCert 16 3 [(1, 2), (14, 13), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_11_2 = true := rfl

private def c3_11_13 : Cert :=
  decode [57364602161204, 66230412657712, 48551320621096, 48534140751908, 66211686657056, 48499781013532, 48636615987224, 66230411592724, 66230412657676, 66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_13 : checkCert 16 3 [(1, 4), (14, 11), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_11_13 = true := rfl

private def c3_11_24 : Cert :=
  decode [57364602161204, 48585680669744, 66487040869428, 66710442084396, 48551186665508, 48551320621088, 66487040885788, 66487040885784, 66487040885776, 66470863701000, 8361,
  66211485854756, 66211487231008, 48636683100188, 66211820874776, 66487846175796, 66710442084396, 66211887977508, 66211887977504, 66211890336796, 66211887977496, 66488047502352,
  66470863717384, 8341, 66452677215244, 66470863701000, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_24 : checkCert 16 3 [(1, 5), (14, 10), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_11_24 = true := rfl

private def c3_11_51 : Cert :=
  decode [57364602161204, 48585680669744, 66211486967848, 66504218395700, 66710442084396, 66779094452264, 48534140491808, 66504149451804, 48534140489748, 66504153629712,
  66504153629704, 8357, 66211686657056, 66211753765916, 66504218395700, 66504148911148, 66778893387816, 66211820869664, 66504149451804, 66212089305108, 66504153629712,
  66504153629704, 8345, 66143436942356, 66177799605260, 66194979457032, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_51 : checkCert 16 3 [(1, 6), (14, 9), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_11_51 = true := rfl

private def c3_11_78 : Cert :=
  decode [57364601899060, 48585613511728, 48551253774376, 48534073905188, 48516894036000, 48602793381940, 66504216544300, 48602793381928, 48602793381924, 66504216560664,
  66504216560660, 66504153891856, 66504153891848, 8349, 48620038000664, 66143436942356, 66177799605260, 66470997656584, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_78 : checkCert 16 3 [(1, 7), (14, 8), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_11_78 = true := rfl

private def c3_11_97 : Cert :=
  decode [57364601899060, 48585613511728, 48551253774376, 48534073905188, 66504149697588, 66504216822828, 66504216544296, 48619906142244, 66504216560664, 66504216560660,
  66504153891856, 66470997918728, 8353, 48619503489052, 48620038000664, 66143436942356, 66177799605260, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_97 : checkCert 16 3 [(1, 8), (14, 7), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_11_97 = true := rfl

private def c3_11_116 : Cert :=
  decode [57364526696500, 48585680669744, 48551253774376, 66504148911156, 66710442084396, 66779094452264, 48619637708832, 48620039835676, 48620039835668, 66504153629712,
  66470997132296, 8357, 48619570597920, 48619503489052, 48620038000664, 48620039120916, 66177878985740, 66195054430216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_116 : checkCert 16 3 [(1, 9), (14, 6), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_11_116 = true := rfl

private def c3_11_135 : Cert :=
  decode [57433245631540, 66504082588720, 66469924176948, 66504216544300, 48619906142244, 48619704816672, 66504216560668, 66504216560664, 66504216560656, 66470997918728, 8361,
  48619637706788, 48619570597920, 48619503489052, 48620038000664, 66469923144756, 66710375499820, 48619906142244, 66143439295520, 48620039835676, 48620039120920, 48620039049232,
  66470996886536, 8341, 66177878985740, 66470997918728, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_135 : checkCert 16 3 [(1, 10), (14, 5), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_11_135 = true := rfl

private def c3_11_162 : Cert :=
  decode [57415864943668, 48585613511728, 66487102997544, 48619637706788, 48619570597920, 48619503489052, 48620038000664, 66142768475156, 66177127730188, 66470930023432, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_162 : checkCert 16 3 [(1, 11), (14, 4), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_11_162 = true := rfl

private def c3_11_173 : Cert :=
  decode [61796731619380, 61779824346160, 61832097956904, 61762237632548, 61762170523680, 61762103414812, 61762637926424, 66142767705108, 61832236368908, 61832303477768, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_173 : checkCert 16 3 [(1, 13), (14, 2), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_11_173 = true := rfl

private def c3_11_184 : Cert :=
  decode [61762644476928]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11_184 : checkCert 16 3 [(1, 14), (14, 1), (11, 0), (4, 15), (0, 3), (15, 12)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_11_184 = true := rfl

private def c3_11 : Cert :=
  .C 1 (.cons 1 c3_11_1 (.cons 2 c3_11_2 (.cons 4 c3_11_13 (.cons 5 c3_11_24 (.cons 6 c3_11_51 (.cons 7 c3_11_78 (.cons 8 c3_11_97 (.cons 9 c3_11_116 (.cons 10 c3_11_135 (.cons 11
  c3_11_162 (.cons 13 c3_11_173 (.cons 14 c3_11_184 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_11 : checkCert 16 3 [(11, 0), (4, 15), (0, 3), (15, 12)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_11 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_11_1 (checkedCCons h3_11_2 (checkedCCons h3_11_13 (checkedCCons h3_11_24 (checkedCCons h3_11_51 (checkedCCons h3_11_78 (checkedCCons h3_11_97 (checkedCCons
  h3_11_116 (checkedCCons h3_11_135 (checkedCCons h3_11_162 (checkedCCons h3_11_173 (checkedCCons h3_11_184 (by rfl)))))))))))))

private def c3_12_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_1 : checkCert 16 3 [(1, 1), (14, 14), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_12_1 = true := rfl

private def c3_12_2 : Cert :=
  decode [66212230349824]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_2 : checkCert 16 3 [(1, 2), (14, 13), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_12_2 = true := rfl

private def c3_12_3 : Cert :=
  decode [53000915388468, 66230412657708, 52949367131176, 52932187261988, 66211686395936, 66487709364316, 53034662497304, 66211887722516, 66230412657680, 66230345286664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_3 : checkCert 16 3 [(1, 4), (14, 11), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_12_3 = true := rfl

private def c3_12_14 : Cert :=
  decode [53000915388468, 52966547001388, 66504220476456, 52932187573284, 52915007704096, 66211753504796, 53034662808600, 66504220476436, 66160616550416, 66504153629704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_14 : checkCert 16 3 [(1, 5), (14, 10), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_12_14 = true := rfl

private def c3_12_25 : Cert :=
  decode [53000915388468, 66211418222636, 52949367442472, 66504220476452, 52915007704096, 52897827834908, 66211420368920, 66143436681236, 66160616550416, 66194979457032, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_25 : checkCert 16 3 [(1, 6), (14, 9), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_12_25 = true := rfl

private def c3_12_36 : Cert :=
  decode [53000915126324, 66504216282156, 66504216282152, 52932120415268, 66504216822816, 66504216822812, 53018084510744, 66504216282132, 53018083986448, 66195054659592, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_36 : checkCert 16 3 [(1, 7), (14, 8), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_12_36 = true := rfl

private def c3_12_47 : Cert :=
  decode [53000915126324, 66504082588716, 52949300284456, 66504082588708, 66504082588704, 66504082588700, 66504082588696, 53018086919188, 53018085878800, 66195054430216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_47 : checkCert 16 3 [(1, 8), (14, 7), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c3_12_47 = true := rfl

private def c3_12_58 : Cert :=
  decode [53000839923764, 52966480153644, 52949300284456, 53018086919204, 53017617108000, 53017549999132, 53018084510744, 53018086919188, 53018083986448, 66195054430216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_58 : checkCert 16 3 [(1, 9), (14, 6), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c3_12_58 = true := rfl

private def c3_12_69 : Cert :=
  decode [66469723112500, 52966480153644, 66452744324136, 53017684216868, 53017617108000, 53017549999132, 53018084510744, 66452744324116, 53018083986448, 66470796854280, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_69 : checkCert 16 3 [(1, 10), (14, 5), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c3_12_69 = true := rfl

private def c3_12_80 : Cert :=
  decode [66469722850356, 66452677461036, 53017751325736, 66452677461028, 66452677461024, 66452677461020, 66452677461016, 66452677461012, 66452677461008, 66470931072008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_80 : checkCert 16 3 [(1, 11), (14, 4), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c3_12_80 = true := rfl

private def c3_12_91 : Cert :=
  decode [61779824346112]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_91 : checkCert 16 3 [(1, 13), (14, 2), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [1, 4, 5, 6, 7, 8, 9, 10, 11, 14] c3_12_91 = true := rfl

private def c3_12_92 : Cert :=
  decode [61779824346112]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12_92 : checkCert 16 3 [(1, 14), (14, 1), (12, 0), (3, 15), (0, 3), (15, 12)] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] [2, 4, 5, 6, 7, 8, 9, 10, 11, 13] c3_12_92 = true := rfl

private def c3_12 : Cert :=
  .C 1 (.cons 1 c3_12_1 (.cons 2 c3_12_2 (.cons 4 c3_12_3 (.cons 5 c3_12_14 (.cons 6 c3_12_25 (.cons 7 c3_12_36 (.cons 8 c3_12_47 (.cons 9 c3_12_58 (.cons 10 c3_12_69 (.cons 11
  c3_12_80 (.cons 13 c3_12_91 (.cons 14 c3_12_92 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h3_12 : checkCert 16 3 [(12, 0), (3, 15), (0, 3), (15, 12)] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14] c3_12 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h3_12_1 (checkedCCons h3_12_2 (checkedCCons h3_12_3 (checkedCCons h3_12_14 (checkedCCons h3_12_25 (checkedCCons h3_12_36 (checkedCCons h3_12_47 (checkedCCons h3_12_58
  (checkedCCons h3_12_69 (checkedCCons h3_12_80 (checkedCCons h3_12_91 (checkedCCons h3_12_92 (by rfl)))))))))))))

private def c4_4_1 : Cert :=
  decode [61831091078144]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_1 : checkCert 16 4 [(1, 1), (14, 14), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_4_1 = true := rfl

private def c4_4_2 : Cert :=
  decode [61831296861236, 62038595145840, 61831296861224, 61831296861220, 61831296861216, 61831296861212, 61831296861208, 61831296861204, 61831158449164, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_2 : checkCert 16 4 [(1, 2), (14, 13), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_4_2 = true := rfl

private def c4_4_13 : Cert :=
  decode [66211957982260, 66211957982256, 66211957982248, 66211957982244, 66211957982240, 66211957982236, 66211957982232, 66211957982228, 66212025091084, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_13 : checkCert 16 4 [(1, 3), (14, 12), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_4_13 = true := rfl

private def c4_4_24 : Cert :=
  decode [57433321375796, 66230215525428, 53035272013872, 66231351412772, 53035132259360, 53035199114268, 66160619171864, 66230215246860, 66230345286664, 8369, 48913106358376,
  66230215525428, 66230215246896, 39806767213604, 66230215246880, 66160619168796, 66230215263256, 66230215246860, 66230345286664, 8357, 66160617594912, 48913107144796,
  48913107406936, 66160618378260, 66160485207052, 57433044846600, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_24 : checkCert 16 4 [(1, 5), (14, 10), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_4_24 = true := rfl

private def c4_4_51 : Cert :=
  decode [57433318754356, 66486835627060, 53000904117296, 66177874036776, 53035129637920, 66231293446172, 66231485630484, 66160619718668, 66470863701000, 8369, 66230411854900,
  57433321375792, 44204811097128, 44239036617760, 44238434997276, 66160619169812, 66230349726732, 66470863701000, 8361, 66230411854900, 57433321408560, 66231486122024,
  66231486416928, 66230416573468, 66231486122004, 66230349743116, 66470863701000, 8357, 66160617594912, 66230411854900, 57295874042928, 66160619166760, 66211756118048,
  66160619166748, 66212090351636, 66160552314892, 66470863701000, 8349, 66230411854900, 57433321408560, 66231486122024, 66231486416928, 66230416573468, 66231486122004,
  66230349743116, 66470863701000, 8345, 66160350991380, 49413547167948, 57433044551688, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_51 : checkCert 16 4 [(1, 6), (14, 9), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_4_51 = true := rfl

private def c4_4_102 : Cert :=
  decode [57433246173236, 66504019412020, 53000906738736, 66177874036776, 66231351412772, 66160619171864, 66160694167572, 66504019428364, 66504153121800, 8369, 66504019690548,
  57432977737776, 44204813718568, 66211554791460, 66212089565208, 66504019428372, 66504019428364, 66504153121800, 8361, 66504019674164, 66504019674160, 66504019674152,
  66504019674148, 66504019674136, 66504019674132, 66504019428364, 66504153121800, 8357, 66160617594912, 66504019674164, 66504019674160, 66504019674152, 66504019674148,
  66504019674136, 66504019674132, 66504019428364, 66504153121800, 8349, 66504216544308, 66160283883568, 66504216544296, 66160283883556, 66504216544280, 66126192578580,
  66504153891852, 66504153629704, 8345, 66160350991380, 66160485207052, 66504149697544, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_102 : checkCert 16 4 [(1, 7), (14, 8), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_4_102 = true := rfl

private def c4_4_153 : Cert :=
  decode [66504149697588, 53018083986480, 44221990966312, 66504019674164, 66504019674160, 66504019674152, 66504019674148, 66504019674136, 66504019674132, 66504019428364,
  66504153121800, 8357, 66504216822816, 66504216822812, 48912773173336, 48912840282196, 66160485207052, 57433044551688, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_153 : checkCert 16 4 [(1, 8), (14, 7), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_4_153 = true := rfl

private def c4_4_172 : Cert :=
  decode [57416133412916, 53018083986480, 44221990966312, 66504019412020, 66504019690544, 66504019690536, 66504019690528, 66504019690524, 66504019690516, 66504019428364,
  66504153121800, 8357, 66504019412020, 57416133412912, 66504019412008, 66504018101280, 66504018101276, 66160694921236, 66504019428364, 66504153121800, 8353, 66504019412020,
  57416133412912, 66504019412008, 66109079556128, 66160619166748, 66160694921236, 66504019428364, 66504153121800, 8349, 66504149697588, 66504220214320, 66231486122024,
  66126259425312, 66160283621404, 66231486122004, 66504153908236, 66504153891848, 8345, 66504019412020, 66504019674160, 66504019674152, 66504019674144, 66504019674140,
  66504019428372, 66504019428364, 66504153121800, 8341, 49413547167948, 57433044846600, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_172 : checkCert 16 4 [(1, 9), (14, 6), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_4_172 = true := rfl

private def c4_4_223 : Cert :=
  decode [57416133412916, 53018083986480, 61745457533992, 62003498216548, 66160149667872, 66469923406900, 66504019412016, 61796463160356, 66109079556128, 61693920291868,
  66109012709400, 66504019428364, 66504153121800, 8349, 66469923390516, 57416133412912, 66160283883556, 66160283883552, 66160283621404, 66160283883544, 66504153629708,
  66504153105416, 8345, 66160350991380, 66160485207052, 57433044846600, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_223 : checkCert 16 4 [(1, 10), (14, 5), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_4_223 = true := rfl

private def c4_4_250 : Cert :=
  decode [57416133412916, 61779824346160, 61745457533992, 62003498216548, 66160149667872, 61797004215348, 61832432976936, 61831367624740, 61832431682592, 61832431682588,
  61832432976920, 61832432993300, 61832432993288, 8349, 61797004215348, 61832432976936, 61832431141924, 61832432976928, 66160552319004, 61832432993304, 61832432976916,
  61832432993288, 8345, 61797004215348, 61832432976936, 61832432976932, 61832432206880, 61832432206876, 61832432206872, 61832432993300, 61832432993288, 8341, 61832432731148,
  57433044846600, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_250 : checkCert 16 4 [(1, 12), (14, 3), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_4_250 = true := rfl

private def c4_4_285 : Cert :=
  decode [61797004215348, 61779824346160, 61745457533992, 61728277665828, 66160149667872, 61917799197788, 66160283883544, 66160350991380, 66160485207052, 61832303477768, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_285 : checkCert 16 4 [(1, 13), (14, 2), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_4_285 = true := rfl

private def c4_4_296 : Cert :=
  decode [61832430617600]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4_296 : checkCert 16 4 [(1, 14), (14, 1), (4, 0), (11, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_4_296 = true := rfl

private def c4_4 : Cert :=
  .C 1 (.cons 1 c4_4_1 (.cons 2 c4_4_2 (.cons 3 c4_4_13 (.cons 5 c4_4_24 (.cons 6 c4_4_51 (.cons 7 c4_4_102 (.cons 8 c4_4_153 (.cons 9 c4_4_172 (.cons 10 c4_4_223 (.cons 12 c4_4_250
  (.cons 13 c4_4_285 (.cons 14 c4_4_296 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_4 : checkCert 16 4 [(4, 0), (11, 15), (0, 4), (15, 11)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c4_4 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_4_1 (checkedCCons h4_4_2 (checkedCCons h4_4_13 (checkedCCons h4_4_24 (checkedCCons h4_4_51 (checkedCCons h4_4_102 (checkedCCons h4_4_153 (checkedCCons h4_4_172
  (checkedCCons h4_4_223 (checkedCCons h4_4_250 (checkedCCons h4_4_285 (checkedCCons h4_4_296 (by rfl)))))))))))))

private def c4_5_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_1 : checkCert 16 4 [(1, 1), (14, 14), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_5_1 = true := rfl

private def c4_5_2 : Cert :=
  decode [61831024231476, 61831024231472, 61831024231468, 61831024231460, 61831024231456, 61831024231452, 61831024231448, 61831023166480, 61831157122060, 61797000037384, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_2 : checkCert 16 4 [(1, 2), (14, 13), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_5_2 = true := rfl

private def c4_5_13 : Cert :=
  decode [66212230349876, 66212230349876, 66212229284904, 66212229284900, 66212229284896, 66212229284892, 66212229284888, 66212229284884, 66212092199944, 8369, 66211887977516,
  66211888501796, 66211888763936, 66487844885596, 66211889288216, 66212229563408, 66212023766028, 66212230349832, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_13 : checkCert 16 4 [(1, 3), (14, 12), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_5_13 = true := rfl

private def c4_5_32 : Cert :=
  decode [66143436411956, 66230415803444, 53000906738736, 66231485335588, 53035132259360, 53035199679516, 53035199679512, 66211890890764, 66230349743112, 8369, 66143436936236,
  66230415803444, 66143439901744, 66695349179556, 66695349179552, 66230143960092, 66143439299608, 66211888498700, 66230349743112, 8357, 66143437722656, 66143437984796,
  66143438246936, 66143238230032, 66177530858508, 57432977442824, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_32 : checkCert 16 4 [(1, 5), (14, 10), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_5_32 = true := rfl

private def c4_5_59 : Cert :=
  decode [66143436411956, 66486772712500, 53000907050032, 66177874790440, 66231485859872, 66143439295516, 66231486122004, 66143439849484, 66470863701000, 8369, 66143436936236,
  66143437460516, 66143437722656, 66143437984796, 66486772712500, 66487039837232, 66487039837228, 66487039837216, 66487039837212, 66487776986128, 66487040607244, 6322,
  66143439295528, 66143437494304, 66488045421596, 66143439295508, 66143372448780, 66470863701000, 8345, 66143238230032, 66177530858508, 57432977445896, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_59 : checkCert 16 4 [(1, 6), (14, 9), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_5_59 = true := rfl

private def c4_5_92 : Cert :=
  decode [66143436411956, 53035199679536, 66503952303156, 48602793388080, 66143439295528, 48637085749284, 48620039841816, 66143372448788, 66504148648972, 66504153629704, 8365,
  66143437460516, 66143437722656, 66503952565300, 66143439295536, 66143439295528, 66143437986852, 66143439297560, 66504216544276, 66504216544268, 66504152859656, 8349,
  66143104013336, 66143238230032, 66177531169804, 57432977442824, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_92 : checkCert 16 4 [(1, 7), (14, 8), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_5_92 = true := rfl

private def c4_5_119 : Cert :=
  decode [66143436411956, 66504216282160, 66143436936236, 66143437460516, 66503952565300, 66504216544304, 66504216822824, 66504216822820, 66504216822808, 66504216822804,
  66504216822796, 66504152859656, 8353, 66143036904476, 66143104013336, 66143238231056, 66177530858508, 57432977442824, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_119 : checkCert 16 4 [(1, 8), (14, 7), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_5_119 = true := rfl

private def c4_5_138 : Cert :=
  decode [66469923652656, 66469923144748, 66469924193316, 57416133412896, 66469924193308, 66469924193304, 66469924193296, 66469924193292, 8374, 66504149173300, 53018086901808,
  66177874790440, 53018086345760, 66231485335580, 66231486122004, 66143515084812, 66504153367560, 8369, 66143436936236, 66504149697588, 57605518813296, 66143439295528,
  66504216282160, 66504215774252, 66504215774240, 66504215774236, 66504019690512, 66504216822796, 6306, 66504151548956, 66143372448788, 66143372448780, 66504153891848, 8357,
  66142969795616, 66143036904476, 66143104013336, 66419194089552, 66177530860556, 57432977445896, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_138 : checkCert 16 4 [(1, 9), (14, 6), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_5_138 = true := rfl

private def c4_5_179 : Cert :=
  decode [57691418159220, 53293371648112, 48895325137004, 62003565324388, 61986385455200, 61934980065372, 66469923144756, 61830754240560, 66504082605104, 66503952303148,
  66503951270944, 66503951270940, 66504147600400, 66143305337868, 6310, 61831223191584, 66143103751196, 66504082605104, 66503951778860, 66503952319520, 66503952319516,
  66695015467024, 66504220754956, 6298, 66143371138060, 66504152859656, 8345, 66143238230032, 66177530858508, 57432977442824, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_179 : checkCert 16 4 [(1, 10), (14, 5), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_5_179 = true := rfl

private def c4_5_210 : Cert :=
  decode [57691418159220, 61779824346160, 62037924843628, 62003565324388, 61986385455200, 61934980065372, 66419059938392, 61832432469008, 61796998726708, 61831224755240,
  66177530596388, 61831224755232, 66231485859868, 66177530596376, 66177874528276, 61831228441608, 8333, 57948041999432, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_210 : checkCert 16 4 [(1, 12), (14, 3), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_5_210 = true := rfl

private def c4_5_229 : Cert :=
  decode [61797004215348, 61779824346160, 61762644476972, 61832431928356, 66142969798688, 61934980065372, 61797004215344, 61832299283496, 61832432976932, 61832432976928,
  61832432206876, 61832432206872, 61832432206868, 61832430879756, 8345, 61797004215344, 61832299283496, 61832432206884, 61832432976928, 61832432206876, 61832432206872,
  61832432206868, 61832430879756, 8337, 66177530858508, 61832303477768, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_229 : checkCert 16 4 [(1, 13), (14, 2), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_5_229 = true := rfl

private def c4_5_256 : Cert :=
  decode [61797004215348, 61797004215344, 66143439295528, 61832432976932, 61779824346160, 61762644476972, 61832431928356, 61832432976928, 61832432976924, 61832432976920,
  61832432976912, 61831157123084, 8354, 66143372448796, 66143443499032, 66143372448788, 66143372448780, 61832432993288, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5_256 : checkCert 16 4 [(1, 14), (14, 1), (5, 0), (10, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_5_256 = true := rfl

private def c4_5 : Cert :=
  .C 1 (.cons 1 c4_5_1 (.cons 2 c4_5_2 (.cons 3 c4_5_13 (.cons 5 c4_5_32 (.cons 6 c4_5_59 (.cons 7 c4_5_92 (.cons 8 c4_5_119 (.cons 9 c4_5_138 (.cons 10 c4_5_179 (.cons 12 c4_5_210
  (.cons 13 c4_5_229 (.cons 14 c4_5_256 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_5 : checkCert 16 4 [(5, 0), (10, 15), (0, 4), (15, 11)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c4_5 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_5_1 (checkedCCons h4_5_2 (checkedCCons h4_5_13 (checkedCCons h4_5_32 (checkedCCons h4_5_59 (checkedCCons h4_5_92 (checkedCCons h4_5_119 (checkedCCons h4_5_138
  (checkedCCons h4_5_179 (checkedCCons h4_5_210 (checkedCCons h4_5_229 (checkedCCons h4_5_256 (by rfl)))))))))))))

private def c4_6_1 : Cert :=
  decode [61830956860416]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_1 : checkCert 16 4 [(1, 1), (14, 14), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_6_1 = true := rfl

private def c4_6_2 : Cert :=
  decode [61831296861236, 62106912223344, 61831296861228, 61831296861224, 61831296861216, 61831296861212, 61831296861204, 61831091078160, 61831158449164, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_2 : checkCert 16 4 [(1, 2), (14, 13), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_6_2 = true := rfl

private def c4_6_13 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349864, 66212230349856, 66212230349852, 66212230349844, 66212230349840, 66212025091084, 57433244567560, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_13 : checkCert 16 4 [(1, 3), (14, 12), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_6_13 = true := rfl

private def c4_6_24 : Cert :=
  decode [66126256543796, 66402212665456, 66126257068076, 66402213189736, 66126257854496, 66126258116636, 66401947113556, 66160283883536, 66230278439948, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_24 : checkCert 16 4 [(1, 5), (14, 10), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_6_24 = true := rfl

private def c4_6_35 : Cert :=
  decode [66126256543796, 52880647660592, 66126257068076, 44084554638376, 66126257854496, 66126258116636, 66125991253012, 66160283881488, 66177463749644, 57432910333960, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_35 : checkCert 16 4 [(1, 6), (14, 9), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_6_35 = true := rfl

private def c4_6_46 : Cert :=
  decode [66126256543796, 52880580813872, 48482534302764, 44084487791656, 66126257854496, 66504216544308, 66126258117680, 66126258117672, 66126258117668, 66126259427352,
  66126192580628, 66504153891852, 66504153629704, 8349, 66125991253012, 66160283881488, 66177463749644, 57432910628872, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_46 : checkCert 16 4 [(1, 7), (14, 8), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_6_46 = true := rfl

private def c4_6_65 : Cert :=
  decode [57415529433140, 52880580813872, 66126257068076, 44084487791656, 57416133412916, 57433246173232, 57415661263912, 66126257856548, 66126192580632, 66126192580628,
  66195054659596, 66470863717384, 8353, 66125857036316, 66125991253012, 66160283881488, 66177463752716, 57432910333960, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_65 : checkCert 16 4 [(1, 8), (14, 7), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_6_65 = true := rfl

private def c4_6_84 : Cert :=
  decode [57415529433140, 53017482896432, 66126257068076, 44221389874216, 66125789927456, 66125857036316, 66125991254036, 66160283883536, 66504086520884, 66504086783024,
  66504086783016, 66504086783008, 66504086783004, 66504086537236, 66504215495692, 66504153383944, 8333, 57432910628872, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_84 : checkCert 16 4 [(1, 9), (14, 6), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_6_84 = true := rfl

private def c4_6_103 : Cert :=
  decode [57415529433140, 53017482896432, 48619436385324, 66469924176948, 66504216544304, 61745323840548, 61744855913504, 66504216560668, 66126192580632, 66504216560652,
  66504153891848, 8361, 61676271182880, 61676204074012, 66469924176948, 66504216544304, 66125991254052, 66125991254048, 66504216560668, 66125990990872, 66504216560652,
  66504153891848, 8341, 66160283881488, 66177463749644, 57432910628872, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_103 : checkCert 16 4 [(1, 10), (14, 5), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_6_103 = true := rfl

private def c4_6_130 : Cert :=
  decode [57415529433140, 61779824346160, 61762036311084, 61744856441896, 61676271182880, 61676204074012, 61832432206868, 61832432469008, 61832432731148, 57432910628872, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_130 : checkCert 16 4 [(1, 12), (14, 3), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_6_130 = true := rfl

private def c4_6_141 : Cert :=
  decode [61797004215348, 61779824346160, 61762644476972, 61744856441896, 61676271182880, 61676204074012, 66125991253012, 61676738061328, 66177463749644, 61798071403528, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_141 : checkCert 16 4 [(1, 13), (14, 2), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_6_141 = true := rfl

private def c4_6_152 : Cert :=
  decode [61797001856052, 61797001856048, 61797001856040, 61832296924196, 61831828997152, 66126192580636, 66126192580632, 66126192580628, 61831829013516, 61831829013512, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6_152 : checkCert 16 4 [(1, 14), (14, 1), (6, 0), (9, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_6_152 = true := rfl

private def c4_6 : Cert :=
  .C 1 (.cons 1 c4_6_1 (.cons 2 c4_6_2 (.cons 3 c4_6_13 (.cons 5 c4_6_24 (.cons 6 c4_6_35 (.cons 7 c4_6_46 (.cons 8 c4_6_65 (.cons 9 c4_6_84 (.cons 10 c4_6_103 (.cons 12 c4_6_130
  (.cons 13 c4_6_141 (.cons 14 c4_6_152 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_6 : checkCert 16 4 [(6, 0), (9, 15), (0, 4), (15, 11)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c4_6 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_6_1 (checkedCCons h4_6_2 (checkedCCons h4_6_13 (checkedCCons h4_6_24 (checkedCCons h4_6_35 (checkedCCons h4_6_46 (checkedCCons h4_6_65 (checkedCCons h4_6_84
  (checkedCCons h4_6_103 (checkedCCons h4_6_130 (checkedCCons h4_6_141 (checkedCCons h4_6_152 (by rfl)))))))))))))

private def c4_7_1 : Cert :=
  decode [61831295009792]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_1 : checkCert 16 4 [(1, 1), (14, 14), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_7_1 = true := rfl

private def c4_7_2 : Cert :=
  decode [61831296861236, 52897827523632, 61831296861228, 61831296861224, 61831296861220, 61831296861208, 61831296861204, 61831091078160, 61831158449164, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_2 : checkCert 16 4 [(1, 2), (14, 13), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_7_2 = true := rfl

private def c4_7_13 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349864, 66212230349860, 66212230349848, 66212230349844, 66212230349840, 66212025091084, 66212230349832, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_13 : checkCert 16 4 [(1, 3), (14, 12), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_7_13 = true := rfl

private def c4_7_24 : Cert :=
  decode [57295874328628, 66230412657716, 66230416311344, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412379148, 66230345286664, 8369, 48499781013548,
  44101734503464, 66230412657716, 66230412657712, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412379148, 66230345286664, 8357, 66211755072536,
  66211889026068, 66160617852944, 66177797721100, 66195050480648, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_24 : checkCert 16 4 [(1, 5), (14, 10), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_7_24 = true := rfl

private def c4_7_51 : Cert :=
  decode [57295874328628, 57381773674548, 53000370129968, 66487040607272, 66487040607264, 66487040607260, 66231419308052, 66487040607244, 66470863717384, 8369, 66109077199916,
  57347413936180, 57346877035568, 44204277109800, 44101734241312, 44101734241308, 66109079559188, 66230349726732, 66194977589256, 8361, 66109077724196, 66230411084852,
  57435391526960, 57433246277672, 66211823228960, 66211823228956, 66109079559188, 66230349726732, 66470863717384, 8345, 66143036906516, 66160216775696, 66177396644876,
  66230345532424, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_51 : checkCert 16 4 [(1, 6), (14, 9), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_7_51 = true := rfl

private def c4_7_86 : Cert :=
  decode [66504149697588, 52897827523632, 48499781013548, 44101734503464, 66109077724196, 66108744277016, 66143036904468, 66160216772624, 66177396640780, 66504149697544, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_86 : checkCert 16 4 [(1, 7), (14, 8), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_7_86 = true := rfl

private def c4_7_97 : Cert :=
  decode [66504149697588, 66504216282164, 66504216544304, 66109079559208, 53018086345764, 66504216560664, 66231486122004, 66194576514060, 66504153891848, 8369, 66109077199916,
  66504216822836, 57416141539376, 44204746871848, 44221993325604, 66109012712472, 66109012712468, 66504153891852, 66504153891848, 8361, 66109077724196, 66108744277016,
  66143036904468, 66160216772624, 66177396640780, 57432843520008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_97 : checkCert 16 4 [(1, 8), (14, 7), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_7_97 = true := rfl

private def c4_7_124 : Cert :=
  decode [66469924176948, 53017549999152, 48619503489068, 44221456978984, 66504149697588, 57416139671600, 61796463155240, 61727743678496, 61727743678492, 61727743678484,
  66504153891852, 66504153908232, 8357, 66108744277016, 66143036906516, 66160216775696, 66177396644876, 57432843520008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_124 : checkCert 16 4 [(1, 9), (14, 6), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_7_124 = true := rfl

private def c4_7_143 : Cert :=
  decode [57415596509236, 53017549999152, 48619503489068, 61744923546664, 61969474019428, 57416133412916, 66486967993392, 66108744276004, 66108744276000, 66108744013852,
  66108744013848, 66486972187660, 66194575198216, 8345, 66143036904468, 57416132364340, 57415596518448, 66160216513572, 66160216510496, 66160216513564, 66160216510488,
  66160550747148, 66194776262664, 8337, 66177396640780, 57432843520008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_143 : checkCert 16 4 [(1, 10), (14, 5), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_7_143 = true := rfl

private def c4_7_170 : Cert :=
  decode [57415596509236, 61779283282992, 61762103414828, 61744923546664, 61969474019428, 61797002118196, 66108744277032, 61832297186340, 61831895073824, 61831895073820,
  61831895073816, 66231149561876, 66194575198216, 8345, 61797002118196, 61832297989160, 61693920290852, 61832101643296, 66143036642332, 61832101643288, 66143037248532,
  61832301380616, 8341, 66160216772624, 61797002118196, 61833372239912, 61831367362596, 66177396378656, 66177396378652, 66177396378648, 66177874528276, 61832301380616, 8333,
  57432843520008, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_170 : checkCert 16 4 [(1, 12), (14, 3), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_7_170 = true := rfl

private def c4_7_205 : Cert :=
  decode [61797004215348, 61779824346160, 61762644476972, 61832431404072, 61832431928356, 61832431404056, 61832431404052, 49740572122384, 61832431404044, 61832303477768, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_205 : checkCert 16 4 [(1, 13), (14, 2), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_7_205 = true := rfl

private def c4_7_216 : Cert :=
  decode [61969874935872]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7_216 : checkCert 16 4 [(1, 14), (14, 1), (7, 0), (8, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_7_216 = true := rfl

private def c4_7 : Cert :=
  .C 1 (.cons 1 c4_7_1 (.cons 2 c4_7_2 (.cons 3 c4_7_13 (.cons 5 c4_7_24 (.cons 6 c4_7_51 (.cons 7 c4_7_86 (.cons 8 c4_7_97 (.cons 9 c4_7_124 (.cons 10 c4_7_143 (.cons 12 c4_7_170
  (.cons 13 c4_7_205 (.cons 14 c4_7_216 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_7 : checkCert 16 4 [(7, 0), (8, 15), (0, 4), (15, 11)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c4_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_7_1 (checkedCCons h4_7_2 (checkedCCons h4_7_13 (checkedCCons h4_7_24 (checkedCCons h4_7_51 (checkedCCons h4_7_86 (checkedCCons h4_7_97 (checkedCCons h4_7_124
  (checkedCCons h4_7_143 (checkedCCons h4_7_170 (checkedCCons h4_7_205 (checkedCCons h4_7_216 (by rfl)))))))))))))

private def c4_8_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_1 : checkCert 16 4 [(1, 1), (14, 14), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_8_1 = true := rfl

private def c4_8_2 : Cert :=
  decode [61831296861236, 61831361856560, 61831296861228, 61831296861224, 61831296861220, 61831296861208, 61831296861204, 61831091078160, 61831158449164, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_2 : checkCert 16 4 [(1, 2), (14, 13), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_8_2 = true := rfl

private def c4_8_13 : Cert :=
  decode [66212230349876, 66212230349872, 66212230349868, 66212230349864, 66212230349860, 66212230349848, 66212230349844, 66212230349840, 66212025091084, 66212230349832, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_13 : checkCert 16 4 [(1, 3), (14, 12), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_8_13 = true := rfl

private def c4_8_24 : Cert :=
  decode [57313054197812, 52915007392816, 66230412379188, 66230412657712, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412657676, 66230345286664, 8365,
  44118914372648, 57313052592180, 66230412657712, 66230412657700, 66230412657696, 66230412657692, 66230412657688, 66230412379148, 66230345286664, 8357, 66487643824216,
  66211888763924, 66160617590800, 66177797458956, 66195050480648, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_24 : checkCert 16 4 [(1, 5), (14, 10), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_8_24 = true := rfl

private def c4_8_51 : Cert :=
  decode [57313054197812, 52915007396912, 48516960885804, 44118914374696, 35340001221668, 57313054197812, 57434990708784, 66211821656104, 66211821656096, 66231484287004,
  66212090091540, 66230349726732, 66470863701000, 8345, 66143437722644, 66160617590800, 66177797458956, 66230345532424, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_51 : checkCert 16 4 [(1, 6), (14, 9), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_8_51 = true := rfl

private def c4_8_70 : Cert :=
  decode [66504149697588, 52915007392816, 48516960882732, 44118914372648, 35339934374948, 35425898470424, 57313053902900, 57434989692976, 35408653851688, 35408653851684,
  66143439295512, 66143372448788, 66504153891852, 66504153629704, 8341, 66504216544308, 57312987061296, 66504019674152, 66504019674148, 66504019674136, 66504019674132,
  66194776000524, 66194777835528, 8337, 66453285391436, 66504149697544, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_70 : checkCert 16 4 [(1, 7), (14, 8), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_8_70 = true := rfl

private def c4_8_97 : Cert :=
  decode [66504149697588, 52914940546096, 48516894036012, 44118847525928, 35339934374948, 35425898470424, 66142969795604, 66160149663760, 66177329531916, 57432776116232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_97 : checkCert 16 4 [(1, 8), (14, 7), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_8_97 = true := rfl

private def c4_8_108 : Cert :=
  decode [66469924176948, 52914940550192, 48516894039084, 44118847527976, 57415663618100, 57416139933744, 35425766612008, 61728280025120, 61728280025116, 66194979561492,
  66504153891852, 66504153891848, 8357, 35425898470424, 57415663618100, 57416139933744, 66142969795624, 66142969795616, 66142969795612, 66143370613780, 66504153891852,
  66504153891848, 8341, 35425897946128, 53862595682508, 57432776411144, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_108 : checkCert 16 4 [(1, 9), (14, 6), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_8_108 = true := rfl

private def c4_8_135 : Cert :=
  decode [57415663618100, 53017617108016, 48619570597932, 61744990655528, 61710698028068, 61711098321944, 66142969795604, 66160149663760, 57415663618100, 66453683307568,
  66231360030756, 66231485892640, 66177329269788, 66177329269784, 66177874298892, 66470800524296, 8333, 57432776411144, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_135 : checkCert 16 4 [(1, 10), (14, 5), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_8_135 = true := rfl

private def c4_8_154 : Cert :=
  decode [57415663618100, 61779350391856, 61762170523692, 61744990655528, 61710698028068, 61711098321944, 61797002380340, 61832297448488, 61831963214884, 61831962444832,
  61831962444828, 61831962444824, 61831962444820, 61832302183432, 8341, 66160149663760, 61797003445300, 61832235844648, 61832235844644, 61832235844640, 66177329269788,
  61832235861016, 66177874528276, 61832302707720, 8333, 57432776411144, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_154 : checkCert 16 4 [(1, 12), (14, 3), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_8_154 = true := rfl

private def c4_8_181 : Cert :=
  decode [61797002380340, 61779824346160, 61762644476972, 61744990655528, 61832431928356, 61711098321944, 66142969795604, 61711097797648, 66177329531916, 61832301642760, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_181 : checkCert 16 4 [(1, 13), (14, 2), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_8_181 = true := rfl

private def c4_8_192 : Cert :=
  decode [62096576470080]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8_192 : checkCert 16 4 [(1, 14), (14, 1), (8, 0), (7, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_8_192 = true := rfl

private def c4_8 : Cert :=
  .C 1 (.cons 1 c4_8_1 (.cons 2 c4_8_2 (.cons 3 c4_8_13 (.cons 5 c4_8_24 (.cons 6 c4_8_51 (.cons 7 c4_8_70 (.cons 8 c4_8_97 (.cons 9 c4_8_108 (.cons 10 c4_8_135 (.cons 12 c4_8_154
  (.cons 13 c4_8_181 (.cons 14 c4_8_192 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_8 : checkCert 16 4 [(8, 0), (7, 15), (0, 4), (15, 11)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c4_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_8_1 (checkedCCons h4_8_2 (checkedCCons h4_8_13 (checkedCCons h4_8_24 (checkedCCons h4_8_51 (checkedCCons h4_8_70 (checkedCCons h4_8_97 (checkedCCons h4_8_108
  (checkedCCons h4_8_135 (checkedCCons h4_8_154 (checkedCCons h4_8_181 (checkedCCons h4_8_192 (by rfl)))))))))))))

private def c4_9_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_1 : checkCert 16 4 [(1, 1), (14, 14), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_9_1 = true := rfl

private def c4_9_2 : Cert :=
  decode [61831294485556, 61831361594416, 61831361594408, 61831361594404, 61831361594400, 61831363429404, 61831363429400, 61831363429396, 61831225558028, 8369, 61831296861228,
  61831296861224, 61831296861216, 61831296861212, 61831296861204, 61831091078160, 61831158449164, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_2 : checkCert 16 4 [(1, 2), (14, 13), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_9_2 = true := rfl

private def c4_9_21 : Cert :=
  decode [66212161127472, 66212162962476, 66212162962472, 57330242193440, 66212162962460, 66212162176020, 66212162438160, 66212024828940, 8374, 66212230349872, 66212230349868,
  66212230349864, 66212230349856, 66212230349852, 66212230349844, 66212230349840, 66212025091084, 66212230349832, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_21 : checkCert 16 4 [(1, 3), (14, 12), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_9_21 = true := rfl

private def c4_9_40 : Cert :=
  decode [57330242160692, 66211619284016, 66211619546156, 66230412657716, 57432977737776, 39755093645348, 39755227338784, 66230412395548, 39755227600920, 66230412379148,
  66230345286664, 8361, 66211620332576, 66211620594716, 66230412657716, 66211890943024, 39806767208484, 39840992729120, 66230412395548, 66211890336792, 66230412379148,
  66230345286664, 8341, 66160617333776, 66177797202956, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_40 : checkCert 16 4 [(1, 5), (14, 10), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_9_40 = true := rfl

private def c4_9_67 : Cert :=
  decode [57330233776180, 57381773379636, 53034864117808, 66177874790440, 52932187002912, 66231485859868, 66212089832468, 66194977072140, 66470863701000, 8369, 48534140753964,
  39755227600936, 39720867862560, 39703687993372, 66143437460500, 66160617328656, 66177797196812, 57433243781128, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_67 : checkCert 16 4 [(1, 6), (14, 9), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_9_67 = true := rfl

private def c4_9_86 : Cert :=
  decode [57330166958132, 52932120418352, 48534073907244, 39755160754216, 39720801015840, 57330233772084, 57433319311408, 39806700361768, 39806700361764, 66212089830424,
  66194977594388, 66194979457036, 66504153629704, 8349, 66143437460500, 66160617328656, 66177797196812, 66504149697544, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_86 : checkCert 16 4 [(1, 7), (14, 8), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_9_86 = true := rfl

private def c4_9_105 : Cert :=
  decode [57330166929460, 52932120418352, 48534073907244, 39755160754216, 57330166925364, 57433246173232, 39806700361768, 39823813122084, 66194977333272, 66194977333268,
  66195054659596, 66470930547720, 8353, 39823410468892, 66142902690836, 39823944456208, 66177262429196, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_105 : checkCert 16 4 [(1, 8), (14, 7), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_9_105 = true := rfl

private def c4_9_124 : Cert :=
  decode [57330166958132, 52932120418352, 48534073907244, 39755160754216, 39823477577760, 39823410468892, 66142902690836, 39823944456208, 66177262429196, 57432709302280, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_124 : checkCert 16 4 [(1, 9), (14, 6), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_9_124 = true := rfl

private def c4_9_135 : Cert :=
  decode [57330166929460, 52932120418352, 48534073907244, 66469924176948, 66504216544304, 39823813122084, 39823946815520, 66504216560668, 66074652976152, 66504216560652,
  66504153891848, 8361, 39823477577760, 39823410468892, 66142902686740, 66160082554896, 66177262423052, 57432709302280, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_135 : checkCert 16 4 [(1, 10), (14, 5), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_9_135 = true := rfl

private def c4_9_154 : Cert :=
  decode [57415730759732, 61779824346160, 61762237634604, 61727945005096, 61727810787360, 61727743678492, 61832432206868, 61728277665808, 61832431928332, 57432709302280, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_154 : checkCert 16 4 [(1, 12), (14, 3), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_9_154 = true := rfl

private def c4_9_165 : Cert :=
  decode [61796597367860, 61779824346160, 61762237645868, 61728284738600, 61728284738592, 61728284738588, 61728284738580, 61728284738576, 66177262423052, 61728284230664, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_165 : checkCert 16 4 [(1, 13), (14, 2), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_9_165 = true := rfl

private def c4_9_176 : Cert :=
  decode [61796597384244, 61796597384240, 61728146342952, 61728284214308, 61728284214304, 61728280025116, 66074652976152, 66194442298388, 61728284230668, 61728284230664, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9_176 : checkCert 16 4 [(1, 14), (14, 1), (9, 0), (6, 15), (0, 4), (15, 11)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_9_176 = true := rfl

private def c4_9 : Cert :=
  .C 1 (.cons 1 c4_9_1 (.cons 2 c4_9_2 (.cons 3 c4_9_21 (.cons 5 c4_9_40 (.cons 6 c4_9_67 (.cons 7 c4_9_86 (.cons 8 c4_9_105 (.cons 9 c4_9_124 (.cons 10 c4_9_135 (.cons 12 c4_9_154
  (.cons 13 c4_9_165 (.cons 14 c4_9_176 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_9 : checkCert 16 4 [(9, 0), (6, 15), (0, 4), (15, 11)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c4_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_9_1 (checkedCCons h4_9_2 (checkedCCons h4_9_21 (checkedCCons h4_9_40 (checkedCCons h4_9_67 (checkedCCons h4_9_86 (checkedCCons h4_9_105 (checkedCCons h4_9_124
  (checkedCCons h4_9_135 (checkedCCons h4_9_154 (checkedCCons h4_9_165 (checkedCCons h4_9_176 (by rfl)))))))))))))

private def c4_10_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_1 : checkCert 16 4 [(1, 1), (14, 14), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_10_1 = true := rfl

private def c4_10_2 : Cert :=
  decode [61831361332276, 52949367131184, 44170453980204, 61831361332272, 61831361332264, 61831361332260, 61831363429408, 61831363429404, 61831363429400, 61831363429396,
  61831225558028, 8357, 62106642442336, 44238636589084, 61831362380824, 61831091340304, 61831158449164, 61797000037384, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_2 : checkCert 16 4 [(1, 2), (14, 13), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_10_2 = true := rfl

private def c4_10_21 : Cert :=
  decode [66212230349876, 66212089562164, 66212160357416, 66212162978852, 66212162700320, 66212162962460, 66212162700312, 66212162962452, 66212091937800, 8369, 44170453979180,
  57347412330548, 66212230349864, 66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212230349844, 66212092199944, 8357, 66487509084256, 66487709886556,
  66212229022772, 66212230349864, 66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212230349844, 66212092199944, 8345, 66212229563408, 66212025091084,
  66212230349832, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_21 : checkCert 16 4 [(1, 3), (14, 12), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_10_21 = true := rfl

private def c4_10_56 : Cert :=
  decode [57347413641268, 52949367131184, 44170453979180, 66230412657716, 44204411327536, 44136094241828, 44136093979680, 66230412395548, 44136094241816, 66230412395532,
  66230345286664, 8357, 66230412379188, 44204344218672, 44118914372644, 44118914110496, 66230412379164, 44118914372632, 66230412395532, 66230345286664, 8353, 66487709886556,
  66487776995416, 66436572932176, 66230277915700, 66230277915696, 66230277915684, 66230277915680, 66230277915676, 66230277915672, 66230278161420, 66230345286664, 8333,
  66230349726768, 57433246173228, 57433246173220, 57433246173216, 66230348153884, 57433246173208, 66230348940304, 66230412117004, 8330, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_56 : checkCert 16 4 [(1, 5), (14, 10), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_10_56 = true := rfl

private def c4_10_99 : Cert :=
  decode [57347413644340, 52949367133232, 57347145467956, 44170453977136, 66143439292456, 44170453718048, 44170453717020, 44170453718036, 44170453799948, 66470930826248, 8365,
  44136094241828, 44118914372640, 44101734503452, 57347413936180, 44204813718576, 44204813718568, 44239039239200, 66487040869424, 66488043324460, 66487040869408, 66487039837212,
  66487040869392, 66487040607244, 6302, 44239106085908, 66470933709836, 66470863701000, 8345, 44239103726608, 66452677215284, 66177799605296, 66231486122024, 66231485335584,
  66177799031836, 66177874790420, 66177799587852, 66470863176712, 8333, 44239103202312, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_99 : checkCert 16 4 [(1, 6), (14, 9), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_10_99 = true := rfl

private def c4_10_140 : Cert :=
  decode [57347413641268, 52949367131184, 44170387133484, 44136027395108, 44118847525920, 66504216544308, 66504214463536, 44204746871848, 66211754023972, 66212089568280,
  66504216544276, 66504153891852, 66504153629704, 8349, 44221991490584, 57347412887604, 44204746871856, 44204746871848, 66160619163684, 66160619163672, 66504019428372,
  66160552323084, 66194777835528, 8337, 66504216282124, 44221990441992, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_140 : checkCert 16 4 [(1, 7), (14, 8), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_10_140 = true := rfl

private def c4_10_167 : Cert :=
  decode [57347346794548, 52949367442480, 44170387132460, 44136027395108, 66504216822836, 66504216544304, 66504216822824, 66504216822820, 66504216822808, 66504216822804,
  66504153891852, 66504153891848, 8353, 44221456978972, 44221991490584, 44221990966288, 66177799605260, 44221990441992, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_167 : checkCert 16 4 [(1, 8), (14, 7), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_10_167 = true := rfl

private def c4_10_186 : Cert :=
  decode [57347346797620, 52949300284464, 44170387132460, 66504149697588, 44204746871856, 44221859632168, 44221993325600, 44221992638492, 44221993325588, 66470328952908,
  66504153891848, 8357, 44221524087840, 44221456978972, 44221991490584, 44221990966288, 66453151173708, 57708597758024, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_186 : checkCert 16 4 [(1, 9), (14, 6), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_10_186 = true := rfl

private def c4_10_205 : Cert :=
  decode [57347346794548, 52949300284464, 44170387132460, 44221591196708, 44221524087840, 44221456978972, 44221991490584, 44221990966288, 66504086799412, 66504086520880,
  66177195314212, 66177195314208, 66177195052060, 66177729825816, 66177732185100, 66504153383944, 8333, 44221990441992, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_205 : checkCert 16 4 [(1, 10), (14, 5), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_10_205 = true := rfl

private def c4_10_224 : Cert :=
  decode [57415797835828, 61779484609584, 61745191981100, 61745057764388, 61744990655520, 61744923546652, 61745458058264, 61832432469008, 61832432731148, 61745459917832, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_224 : checkCert 16 4 [(1, 12), (14, 3), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_10_224 = true := rfl

private def c4_10_235 : Cert :=
  decode [61796664493108, 61779484607536, 61745191994412, 61745464607780, 61745464607776, 61745464607772, 61745464607768, 61745464607760, 61745464607756, 61832303477768, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_235 : checkCert 16 4 [(1, 13), (14, 2), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_10_235 = true := rfl

private def c4_10_246 : Cert :=
  decode [61745464607744]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10_246 : checkCert 16 4 [(1, 14), (14, 1), (10, 0), (5, 15), (0, 4), (15, 11)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_10_246 = true := rfl

private def c4_10 : Cert :=
  .C 1 (.cons 1 c4_10_1 (.cons 2 c4_10_2 (.cons 3 c4_10_21 (.cons 5 c4_10_56 (.cons 6 c4_10_99 (.cons 7 c4_10_140 (.cons 8 c4_10_167 (.cons 9 c4_10_186 (.cons 10 c4_10_205 (.cons 12
  c4_10_224 (.cons 13 c4_10_235 (.cons 14 c4_10_246 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_10 : checkCert 16 4 [(10, 0), (5, 15), (0, 4), (15, 11)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c4_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_10_1 (checkedCCons h4_10_2 (checkedCCons h4_10_21 (checkedCCons h4_10_56 (checkedCCons h4_10_99 (checkedCCons h4_10_140 (checkedCCons h4_10_167 (checkedCCons
  h4_10_186 (checkedCCons h4_10_205 (checkedCCons h4_10_224 (checkedCCons h4_10_235 (checkedCCons h4_10_246 (by rfl)))))))))))))

private def c4_11_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_1 : checkCert 16 4 [(1, 1), (14, 14), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_11_1 = true := rfl

private def c4_11_2 : Cert :=
  decode [61831296861236, 48585680358448, 61831296861224, 61831296861220, 61831296861216, 61831296861212, 61831296861208, 61831296861204, 61831158449164, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_2 : checkCert 16 4 [(1, 2), (14, 13), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_11_2 = true := rfl

private def c4_11_13 : Cert :=
  decode [57364593805364, 66212230349872, 48551320622120, 66211485854756, 66211686657056, 48636683100188, 66211820874776, 66211887977492, 66212025091084, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_13 : checkCert 16 4 [(1, 3), (14, 12), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_11_13 = true := rfl

private def c4_11_24 : Cert :=
  decode [57364593805364, 48585680358448, 48551320622120, 66230416049204, 48602860521520, 48534006796324, 48534140491808, 48534140489756, 48534140753944, 66230345286668,
  66230345286664, 8357, 66211686657056, 48636683100188, 66211820874776, 66211887977492, 66177796672524, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_24 : checkCert 16 4 [(1, 5), (14, 10), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_11_24 = true := rfl

private def c4_11_43 : Cert :=
  decode [57364593805364, 48585680359472, 57347413936180, 48602860521520, 48551186665512, 66231485335584, 48551320358940, 66212089309204, 66230349726732, 66470863701000, 8361,
  48534140751908, 48516960882720, 48499781013532, 66487040869428, 66230416049200, 66231486122024, 66231486416928, 66230416573468, 66231486122004, 66230349743116, 66470863701000,
  8345, 66143436936212, 66177796672524, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_43 : checkCert 16 4 [(1, 6), (14, 9), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_11_43 = true := rfl

private def c4_11_70 : Cert :=
  decode [57364593510452, 48585680358448, 48551253774376, 48534073905188, 48516894036000, 48637151027228, 48620038000664, 66143436942356, 66177796680716, 66504149697544, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_70 : checkCert 16 4 [(1, 7), (14, 8), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_11_70 = true := rfl

private def c4_11_81 : Cert :=
  decode [66504149697588, 48585613511728, 48551253774376, 48534073905188, 66504216822816, 66504216822812, 48620038000664, 66143436936212, 66177796672524, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_81 : checkCert 16 4 [(1, 8), (14, 7), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c4_11_81 = true := rfl

private def c4_11_92 : Cert :=
  decode [57364526663732, 48585613512752, 48551253774376, 66504149697588, 48602793379888, 66231486122024, 48619637708832, 48620039835676, 66231486122004, 66504153908236,
  66504153891848, 8357, 48619570597920, 48619503489052, 48620038000664, 66142768475156, 66177128213516, 57433318754312, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_92 : checkCert 16 4 [(1, 9), (14, 6), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c4_11_92 = true := rfl

private def c4_11_111 : Cert :=
  decode [57364593805364, 48585613511728, 48619704816680, 48619637706788, 48619570597920, 48619503489052, 48620038000664, 66469924176948, 66504216544304, 66231485368356,
  66231485368352, 66231225288732, 48620037738520, 66504216560652, 66504153891848, 8341, 53862867201228, 57433321375752, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_111 : checkCert 16 4 [(1, 10), (14, 5), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c4_11_111 = true := rfl

private def c4_11_130 : Cert :=
  decode [57416133412916, 61779824346160, 61762644476968, 61762644476964, 61762644476960, 61762644476956, 61762644476952, 61762644476948, 61762644476940, 61762644476936, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_130 : checkCert 16 4 [(1, 12), (14, 3), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 2, 5, 6, 7, 8, 9, 10, 13, 14] c4_11_130 = true := rfl

private def c4_11_141 : Cert :=
  decode [61797004215348, 61779824346160, 61762304741416, 61762237632548, 61762170523680, 61762103414812, 61762637926424, 62038340292692, 62038340292684, 61832303477768, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_141 : checkCert 16 4 [(1, 13), (14, 2), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [1, 3, 5, 6, 7, 8, 9, 10, 12, 14] c4_11_141 = true := rfl

private def c4_11_152 : Cert :=
  decode [61762644476928]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11_152 : checkCert 16 4 [(1, 14), (14, 1), (11, 0), (4, 15), (0, 4), (15, 11)] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] [2, 3, 5, 6, 7, 8, 9, 10, 12, 13] c4_11_152 = true := rfl

private def c4_11 : Cert :=
  .C 1 (.cons 1 c4_11_1 (.cons 2 c4_11_2 (.cons 3 c4_11_13 (.cons 5 c4_11_24 (.cons 6 c4_11_43 (.cons 7 c4_11_70 (.cons 8 c4_11_81 (.cons 9 c4_11_92 (.cons 10 c4_11_111 (.cons 12
  c4_11_130 (.cons 13 c4_11_141 (.cons 14 c4_11_152 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h4_11 : checkCert 16 4 [(11, 0), (4, 15), (0, 4), (15, 11)] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] [1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14] c4_11 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h4_11_1 (checkedCCons h4_11_2 (checkedCCons h4_11_13 (checkedCCons h4_11_24 (checkedCCons h4_11_43 (checkedCCons h4_11_70 (checkedCCons h4_11_81 (checkedCCons
  h4_11_92 (checkedCCons h4_11_111 (checkedCCons h4_11_130 (checkedCCons h4_11_141 (checkedCCons h4_11_152 (by rfl)))))))))))))

private def c5_5_1 : Cert :=
  decode [57433254266932, 62107184297072, 61831023690800, 61831024231468, 61831022920740, 61831022920736, 61831022380060, 61831022642200, 61831023166480, 61831023428620, 8366,
  61831023690788, 61831301072928, 61831301072924, 61831023690776, 61831023690768, 61831023690764, 61796998710280, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_1 : checkCert 16 5 [(1, 1), (14, 14), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_5_1 = true := rfl

private def c5_5_20 : Cert :=
  decode [61831023969332, 61831023969328, 61831023969324, 61831023969316, 61831023969312, 61831023969308, 61831023969304, 61831023166480, 61831157122060, 61796998710280, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_20 : checkCert 16 5 [(1, 2), (14, 13), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_5_20 = true := rfl

private def c5_5_31 : Cert :=
  decode [62021412869236, 61831363707952, 61831024231476, 48602859180076, 61831022920740, 61831022920736, 61831023690780, 61831023690776, 61831023690768, 61831225558024, 8365,
  61831024231476, 66231493756972, 61831022920740, 61831022920736, 61831023690780, 61831022920728, 61831023690768, 61831225558024, 8357, 62021414179936, 61831024231476,
  66212234561580, 61831022920740, 61831022920736, 61831023690780, 61831022920728, 61831023690768, 61831225558024, 8349, 62021414704216, 61831023169552, 61831158449164,
  57416132069384, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_31 : checkCert 16 5 [(1, 3), (14, 12), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_5_31 = true := rfl

private def c5_5_66 : Cert :=
  decode [44791017854132, 66212230349876, 53035199662128, 53035129900068, 44515061945440, 53139423389788, 66212230071320, 66212092199948, 66212230087688, 8369, 44515059586156,
  66212230349876, 66211888510000, 44515060110436, 44515060110432, 44515060110428, 66212230071320, 66212092199948, 66212230087688, 8357, 66212230349876, 66212234561584,
  35547103651940, 66212230071328, 66211689010204, 66212230071320, 66212092199948, 66212230087688, 8353, 44515060634716, 44515060896856, 66212230349876, 66212230349872,
  66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212092199948, 66212230087688, 8337, 53225322992716, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_66 : checkCert 16 5 [(1, 4), (14, 11), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_5_66 = true := rfl

private def c5_5_109 : Cert :=
  decode [57381773379632, 57364593805356, 57432910628900, 57432843520032, 57433320359964, 57433320359960, 66143438770192, 66230345008140, 8374, 66230412117044, 66143439041584,
  53035132553260, 66212234004512, 66143439302684, 66230344500240, 66143439849484, 66230345286664, 8369, 57364593805364, 66230411609136, 48602860228652, 66143439301664,
  48637152595996, 66230345286672, 66230412395532, 66230349726728, 8365, 66230412657716, 57605518813296, 44514525074540, 66211620934688, 66212089828380, 66212234561552,
  66143439849484, 66230345286664, 8357, 66230412657716, 57432843230256, 57432843230252, 44791016232096, 66211689010204, 66194977330192, 66143439849484, 66230345286664, 8353,
  57433320359988, 66143437986864, 66143437986860, 66143437986848, 66211756119068, 66230343959568, 66230348153868, 66230345286664, 8349, 66230412657716, 44790682522800,
  44514726401132, 66212234561568, 66231492708380, 66212234561552, 66143439849484, 66230345286664, 8345, 66143238230032, 53034930932748, 57432977737736, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_109 : checkCert 16 5 [(1, 6), (14, 9), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_5_109 = true := rfl

private def c5_5_176 : Cert :=
  decode [57433246173236, 66230412379188, 53035199662128, 66230411609132, 66230411609124, 66230411609112, 66230411609104, 66230412379148, 66230349726728, 8369, 66230344746036,
  48637153151024, 48602860228652, 48637085749284, 48637150498840, 66143439849488, 66230345286668, 66230349743112, 8365, 66230344483892, 57433243523120, 57433243523116,
  66211620934692, 66211620934680, 66143439849488, 66230345286668, 66230348678152, 8357, 66230412379188, 66230412657712, 66230412657708, 66230412657700, 66230412657688,
  66230412657680, 66230412379148, 66230349726728, 8353, 66230412379188, 66230412657712, 66230412657708, 66230412657700, 66230412657688, 66230412657680, 66230412379148,
  66230349726728, 8349, 66230412379188, 57433243526192, 57433243526188, 66212232464420, 66230412395544, 66194643620880, 66230412379148, 66230349726728, 8345, 66143238230032,
  66230282617908, 66230412117040, 66230282617900, 66230282617892, 66230282617880, 66230282617872, 66212091675660, 66230349218824, 8333, 57432977442824, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_176 : checkCert 16 5 [(1, 7), (14, 8), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_5_176 = true := rfl

private def c5_5_243 : Cert :=
  decode [57416133412916, 66230345532468, 66212091397168, 66230412117036, 66230412117028, 66230412117016, 66230412117008, 66230412395532, 66230349726728, 8369, 66230345548852,
  66230344500272, 66160619718700, 48620039835684, 48620037738520, 48620037738512, 66230348694540, 66230349464584, 8365, 66230345548852, 66230344483888, 57416130762796,
  66211620934692, 66211620934680, 66194977068048, 66230348678156, 66230349464584, 8357, 66230345532468, 66230412379184, 57416131550252, 61831222926372, 66212234266648,
  66230412379152, 66230412395532, 66230349726728, 8353, 66230412657716, 66230412379184, 66143036906540, 66143036906532, 66212234266648, 66230412379152, 66230412395532,
  66230349726728, 8349, 66230345532468, 66230412379184, 57416130765868, 66143439296548, 66230412395544, 66194643620880, 66230412395532, 66230349726728, 8345, 66230345532468,
  66230412379184, 66230411592748, 66143237967908, 66143237967896, 66230412395536, 66230412395532, 66230349726728, 8337, 53034930932748, 57432977442824, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_243 : checkCert 16 5 [(1, 8), (14, 7), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_5_243 = true := rfl

private def c5_5_310 : Cert :=
  decode [57416133412916, 66230345008180, 53018086901808, 66230344500268, 53018084248608, 53018084248604, 66143372740624, 66143514527756, 66230349726728, 8369, 57364526663732,
  66230411609136, 66230412379180, 48620037738528, 48620037738524, 48620037738512, 66230412395532, 66230349726728, 8365, 66230345532468, 57416130762800, 57416130762796,
  40221173131424, 66194977936412, 66143372452880, 66143372452876, 66230349726728, 8357, 66230345532468, 66230142633008, 66230343959596, 61830887382048, 66091832841244,
  66194509403152, 66230348678156, 66230349726728, 8353, 57416133412916, 66143036906544, 66143036906540, 66143036906528, 66109012710428, 66194576512016, 66230348678156,
  66230349464584, 8349, 66230345532468, 57416130765872, 57416130765868, 66126257345568, 66126192579612, 66194643620880, 66194643620876, 66230349726728, 8345, 57416133412916,
  66230411871280, 66230412379180, 66143238230048, 66143238230044, 66143237967888, 66230412395532, 66230349726728, 8337, 66230345532468, 61831367362608, 66230282355756,
  66230281585696, 66230281585692, 66230281585680, 66177531152396, 66230349726728, 8333, 57432977737736, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_310 : checkCert 16 5 [(1, 9), (14, 6), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_5_310 = true := rfl

private def c5_5_385 : Cert :=
  decode [57416133412916, 57381706532916, 61779685934128, 61779819627556, 66212234004512, 53293371123804, 53018086345752, 61779819643916, 61779819643912, 8369, 61831362659380,
  61797000037424, 61831363429412, 66212233512992, 66212233512988, 61762637664280, 61831363445772, 61831363445768, 8365, 57416133412916, 61797000037424, 61831363429412,
  62003565324384, 66194442294300, 61831363445784, 61831363445772, 61831363445768, 8357, 57416131545140, 61797000037424, 61831363429412, 61830887382048, 66091832841244,
  61830887382040, 61831363445772, 61831363445768, 8353, 57416133412916, 61797000037424, 61831363429412, 61934980065376, 66109012710428, 61830688153624, 61831363445772,
  61831363445768, 8349, 57416133412916, 61797000037424, 61831363429412, 61831158449200, 61831362905132, 61831362659360, 61831362659356, 61831362659344, 61831363183628, 6306,
  61831158449200, 61831362905132, 61831362659360, 61831362659356, 61831362659344, 61831363183628, 6302, 61831363445784, 61831363445772, 61831363445768, 8345, 66143238230032,
  57416133412916, 57433316934704, 66230282355748, 53034930457632, 53034930457628, 53034930670616, 66177531152396, 66230349218824, 8333, 57432977737736, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_385 : checkCert 16 5 [(1, 11), (14, 4), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_5_385 = true := rfl

private def c5_5_464 : Cert :=
  decode [57416133412916, 61779820168240, 61796999775284, 61762506064940, 61762639758372, 61762639758368, 61762638988316, 61762638988312, 61762639774736, 61831229490184, 8365,
  61797000037428, 61831366871084, 62003564800100, 61831224247328, 62003564800092, 62279521183896, 44790948861072, 61831363445768, 8357, 61797000037428, 61796998192172,
  61831367624740, 61831224247328, 61986384930908, 61831027885080, 66212232693776, 61831363445768, 8353, 61797000037428, 61831366051884, 61831367624740, 61831224247328,
  61934979541084, 61831027885080, 66143370877968, 61831363445768, 8349, 61797000037428, 61831366871084, 61779819627568, 61831363429420, 61831363429408, 61831363429404,
  61831362659344, 61831363429388, 6310, 61831224247328, 61779819627568, 61831362659372, 61831362659360, 61831362659356, 61831362659344, 61831363183628, 6302, 44514726401112,
  66212233512976, 61831363445768, 8345, 61797000037428, 61831367133228, 61831224509476, 61831224509472, 66160552317980, 66212233480216, 66212233775120, 61831363445768, 8337,
  61831362659340, 57432977737736, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_464 : checkCert 16 5 [(1, 12), (14, 3), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_5_464 = true := rfl

private def c5_5_535 : Cert :=
  decode [61796997399604, 61779817530416, 61762637661228, 62003564079204, 61986384210016, 66143036906524, 61797000037424, 61830687376428, 61831222920228, 61831366871072,
  66143372449820, 66231226107928, 61830687376400, 61831361332236, 8345, 66143238256656, 53034930932748, 61831227114504, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_535 : checkCert 16 5 [(1, 13), (14, 2), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_5_535 = true := rfl

private def c5_5_554 : Cert :=
  decode [61797000054836, 62364883110000, 61779685934128, 61796731585580, 61796998448164, 61796998186016, 61796998726684, 61796998726680, 61797000037392, 61796998726668, 8366,
  61779819627568, 61762639758380, 61831223968804, 61831224247328, 61831224247324, 61831224247320, 61831224247312, 61831224247308, 8358, 61779819627568, 61762639758380,
  61830956581924, 61831223706656, 61831224247324, 61831224247320, 61831224247312, 61831367362572, 8354, 61779819627568, 61762639758380, 61830956581924, 61830889473056,
  61831224247324, 61831224247320, 66160552317968, 61831224247308, 8350, 61779819627568, 61762639758380, 61830956581924, 61830889473056, 61831224247324, 61831224247320,
  61831224247312, 61831224247308, 8346, 61779818857520, 61762640299052, 61830955811876, 61830888703008, 66194576512028, 61831027885080, 61831362659344, 66143305337868, 8338,
  61779820168240, 61762639774764, 61830956598308, 61710965172256, 61831228441628, 61831228441624, 61831229211664, 61831363445772, 8334, 57432977442824, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5_554 : checkCert 16 5 [(1, 14), (14, 1), (5, 0), (10, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_5_554 = true := rfl

private def c5_5 : Cert :=
  .C 1 (.cons 1 c5_5_1 (.cons 2 c5_5_20 (.cons 3 c5_5_31 (.cons 4 c5_5_66 (.cons 6 c5_5_109 (.cons 7 c5_5_176 (.cons 8 c5_5_243 (.cons 9 c5_5_310 (.cons 11 c5_5_385 (.cons 12
  c5_5_464 (.cons 13 c5_5_535 (.cons 14 c5_5_554 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_5 : checkCert 16 5 [(5, 0), (10, 15), (0, 5), (15, 10)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] c5_5 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_5_1 (checkedCCons h5_5_20 (checkedCCons h5_5_31 (checkedCCons h5_5_66 (checkedCCons h5_5_109 (checkedCCons h5_5_176 (checkedCCons h5_5_243 (checkedCCons h5_5_310
  (checkedCCons h5_5_385 (checkedCCons h5_5_464 (checkedCCons h5_5_535 (checkedCCons h5_5_554 (by rfl)))))))))))))

private def c5_6_1 : Cert :=
  decode [57417676621876, 62106912790640, 62106912790636, 62106912790628, 61830956587040, 61830956587036, 62280120944728, 61830956587024, 61831223973900, 61796999513096, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_1 : checkCert 16 5 [(1, 1), (14, 14), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_6_1 = true := rfl

private def c5_6_12 : Cert :=
  decode [57432709040180, 53034662497328, 61830954227756, 62106910349416, 61830955014176, 62106911135836, 61830955799572, 61831089756176, 61779818581004, 61796999513096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_12 : checkCert 16 5 [(1, 2), (14, 13), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_6_12 = true := rfl

private def c5_6_23 : Cert :=
  decode [57432709040180, 61830957122608, 61830954227756, 62106910349416, 62106910873696, 61830955276316, 61830955799572, 61831089754128, 61831158449164, 57416131807240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_23 : checkCert 16 5 [(1, 3), (14, 12), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_6_23 = true := rfl

private def c5_6_34 : Cert :=
  decode [66211820345396, 66487776467056, 66211820869676, 66487776991336, 66211821656096, 66211821918236, 66211822441492, 66211956396048, 53035198057484, 57433244567560, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_34 : checkCert 16 5 [(1, 4), (14, 11), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_6_34 = true := rfl

private def c5_6_45 : Cert :=
  decode [66230412379184, 57364591413292, 66212090627112, 66212089824288, 66212089824284, 66212091675668, 66126058370064, 66230345008140, 8374, 57432709008436, 53000904641584,
  53000904641580, 53034662497312, 66230076851228, 66212090611728, 53034662497292, 57433246173192, 8369, 57363989825588, 48637227075632, 48602858131500, 48636615987232,
  48636615987228, 48636615987216, 66211823781900, 66230349726728, 8365, 66230411346996, 57347411547184, 66194979194924, 44238569477152, 44238569477148, 66212091955216,
  66211823519756, 66230349726728, 8361, 66126257854496, 66126258116636, 66125991253012, 66160283881488, 53034863823884, 57432910333960, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_45 : checkCert 16 5 [(1, 6), (14, 9), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_6_45 = true := rfl

private def c5_6_88 : Cert :=
  decode [66402212403316, 66486969304116, 53035197270064, 66486902735916, 66486902735908, 66486902735896, 66486974039056, 66486902735884, 66470930826248, 8369, 66126257068076,
  57347413644340, 57347413644336, 66126257330220, 44239039239204, 66126257330200, 66126192580624, 66194643621900, 66470933709832, 8361, 66126257854496, 66126259427380,
  66126258117680, 66126258117676, 66126258117668, 66126259428376, 66126192580624, 66126258407436, 66470930826248, 8349, 66125991253012, 66160283881488, 53034863823884,
  57432910338056, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_88 : checkCert 16 5 [(1, 7), (14, 8), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_6_88 = true := rfl

private def c5_6_123 : Cert :=
  decode [57416131020852, 53018084510768, 48620038000684, 44221991490600, 66230345548852, 57416131550256, 57416131550252, 61831223188516, 61830887644184, 66126192580624,
  66126258407436, 66230349464584, 8353, 66125857036316, 66125991253012, 66160283881488, 53034863826956, 57432910333960, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_123 : checkCert 16 5 [(1, 8), (14, 7), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_6_123 = true := rfl

private def c5_6_142 : Cert :=
  decode [57416131020852, 53018084510768, 48620038000684, 44221991490600, 66125789927456, 66125857036316, 66125991254036, 66160283883536, 66230345532468, 53034863823920,
  66230412133420, 66230412133408, 66230412133404, 66230282372112, 53035130948620, 66230349726728, 8333, 57432910338056, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_142 : checkCert 16 5 [(1, 9), (14, 6), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_6_142 = true := rfl

private def c5_6_161 : Cert :=
  decode [57416131020852, 53018084510768, 61762637926444, 61745458058280, 66125789927456, 66125857036316, 66125991253044, 61797000037424, 61831223191588, 61676604105760,
  66125990991900, 61831363445784, 61831362397196, 61831363429384, 8341, 66160283883536, 53034863823884, 57432910338056, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_161 : checkCert 16 5 [(1, 11), (14, 4), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_6_161 = true := rfl

private def c5_6_180 : Cert :=
  decode [57416131020852, 61779820168240, 61762637926444, 61745458058280, 61797000037428, 61796997661740, 61831223188516, 66125789665312, 66125789665308, 61830887644184,
  66126190745616, 61831363445768, 8353, 61797000037428, 61796997661740, 61831223189540, 66125856774176, 66125856774172, 61830753689624, 66194977884176, 61831363445768, 8349,
  61797000037428, 61796998464556, 61831223191588, 66125990991904, 66125990990876, 66125990990872, 66125990991888, 61831363707912, 8341, 61796999775284, 61831367133228,
  66160283619364, 61831225033760, 66160283621404, 66160283619352, 66212233775120, 61831229490184, 8337, 61797000037428, 61797000037420, 61831363429412, 61831363183648,
  61831363183644, 61831363183640, 61831363183632, 61831363445768, 8333, 61830755283976, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_180 : checkCert 16 5 [(1, 12), (14, 3), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_6_180 = true := rfl

private def c5_6_231 : Cert :=
  decode [61796997662772, 61779817794608, 61796731601968, 61796997664812, 61831223185444, 61830755848224, 61830755848220, 66125585192984, 61762576843792, 61762644231180, 8365,
  61745458058280, 61830887644192, 66125857037340, 66125991253012, 66160283883536, 53034863823884, 57432910333960, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_231 : checkCert 16 5 [(1, 13), (14, 2), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_6_231 = true := rfl

private def c5_6_250 : Cert :=
  decode [61796997661748, 61796997661744, 61796997661740, 61831223182372, 61830755255328, 66126192580636, 61779817792560, 61762637923372, 61745458054184, 61830753944608,
  61830755255324, 61830755255316, 66194979491856, 61830755255308, 8346, 66126192580624, 66194643621900, 61830755271688, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6_250 : checkCert 16 5 [(1, 14), (14, 1), (6, 0), (9, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_6_250 = true := rfl

private def c5_6 : Cert :=
  .C 1 (.cons 1 c5_6_1 (.cons 2 c5_6_12 (.cons 3 c5_6_23 (.cons 4 c5_6_34 (.cons 6 c5_6_45 (.cons 7 c5_6_88 (.cons 8 c5_6_123 (.cons 9 c5_6_142 (.cons 11 c5_6_161 (.cons 12 c5_6_180
  (.cons 13 c5_6_231 (.cons 14 c5_6_250 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_6 : checkCert 16 5 [(6, 0), (9, 15), (0, 5), (15, 10)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] c5_6 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_6_1 (checkedCCons h5_6_12 (checkedCCons h5_6_23 (checkedCCons h5_6_34 (checkedCCons h5_6_45 (checkedCCons h5_6_88 (checkedCCons h5_6_123 (checkedCCons h5_6_142
  (checkedCCons h5_6_161 (checkedCCons h5_6_180 (checkedCCons h5_6_231 (checkedCCons h5_6_250 (by rfl)))))))))))))

private def c5_7_1 : Cert :=
  decode [62106844126272]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_1 : checkCert 16 5 [(1, 1), (14, 14), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_7_1 = true := rfl

private def c5_7_2 : Cert :=
  decode [57295874066484, 52897827523632, 61830887119916, 44101734503464, 61830887644196, 61830888430616, 61831022386196, 61831091078160, 61831158187020, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_2 : checkCert 16 5 [(1, 2), (14, 13), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_7_2 = true := rfl

private def c5_7_13 : Cert :=
  decode [57571834349684, 61831363707952, 61830887119916, 62106843241576, 61830887644196, 61830888430616, 61831022384148, 61831089491984, 61831158187020, 57416131545096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_13 : checkCert 16 5 [(1, 3), (14, 12), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_7_13 = true := rfl

private def c5_7_24 : Cert :=
  decode [57295874033716, 66487709359216, 66211753761836, 66487709883496, 66212230349876, 66212230349872, 66212230349860, 66212230349856, 66212230349852, 66212230349848,
  66212092199948, 66212230087688, 8357, 66211755072536, 66211889026068, 66211956133904, 53035197795340, 57433245893640, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_24 : checkCert 16 5 [(1, 4), (14, 11), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_7_24 = true := rfl

private def c5_7_43 : Cert :=
  decode [57381236770864, 57364056901676, 57295538751528, 57295872722980, 57295874328600, 57295874328596, 57295874328592, 66177797721100, 8374, 66230412117044, 53035199662128,
  66230412117036, 66230412117024, 66230412117020, 66212092217360, 66230412117004, 66230345286664, 8369, 57364056903732, 48636683126832, 48602323619884, 48499781013536,
  48499781013532, 48499781013520, 48499781013516, 57433246173192, 8365, 66230412657716, 57346877035568, 57295874036780, 44101734503456, 44101734503452, 44101734503440,
  44101734503436, 66230345286664, 8361, 66109077724196, 66230412657716, 57295874040880, 57295874040876, 66109079559200, 66109079559196, 66194576514064, 66230412395532,
  66230345286664, 8345, 66143036906516, 66160216775696, 53034796719116, 57432843230216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_43 : checkCert 16 5 [(1, 6), (14, 9), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_7_43 = true := rfl

private def c5_7_94 : Cert :=
  decode [57295874033716, 52897827523632, 48499781013548, 44101734503464, 66109077724196, 66108744277016, 66143036904468, 66160216772624, 53034796715020, 57432843225096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_94 : checkCert 16 5 [(1, 7), (14, 8), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_7_94 = true := rfl

private def c5_7_105 : Cert :=
  decode [57571763046516, 66230345532468, 53000839892016, 53000839892012, 53018086345764, 66212234004504, 53018086919184, 53018086919180, 66230349726728, 8369, 66109077199916,
  66230345532468, 57347346797616, 66109077462060, 44221993325604, 66109077462040, 66194576514064, 66194576514060, 66230349726728, 8361, 66109077724196, 66108744277016,
  66143036904468, 66160216772624, 53034796715020, 57432843230216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_105 : checkCert 16 5 [(1, 8), (14, 7), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_7_105 = true := rfl

private def c5_7_132 : Cert :=
  decode [57415596509236, 53017549999152, 48619503489068, 44221456978984, 57416131807284, 57415596513328, 57415596513324, 61693920286752, 61693920286748, 66194576514064,
  66194576514060, 57433246173192, 8357, 66108744277016, 66143036906516, 66160216775696, 53034796719116, 57708799089736, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_132 : checkCert 16 5 [(1, 9), (14, 6), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_7_132 = true := rfl

private def c5_7_151 : Cert :=
  decode [57415596509236, 53017549999152, 61762103414828, 61744923546664, 66108542950436, 66108744277016, 66143036906516, 61832169014324, 61797003183152, 66160216772644,
  66160216772640, 66160216772636, 66160216510488, 61832302445580, 61832302445576, 8337, 53034796719116, 57432843225096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_151 : checkCert 16 5 [(1, 11), (14, 4), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_7_151 = true := rfl

private def c5_7_170 : Cert :=
  decode [57415596509236, 61779820168240, 61762103414828, 61744923546664, 61797000037428, 61796997923884, 61831223444516, 61830821069856, 61830821069852, 66108542950424,
  61830821069840, 61831363445768, 8357, 61797000037428, 61796997923884, 61831223444516, 61830821069856, 61830821069852, 66108744277016, 66194575203344, 61831363445768, 8345,
  61797000037428, 61796998202412, 61693920290852, 66143036644384, 66143036642332, 66143036642328, 66143370877968, 61831361856520, 8341, 61797000037428, 61796997923884,
  61831223444516, 61830821069856, 61830821069852, 61830822380568, 61830821069840, 61831363445768, 8337, 61796999250996, 61796999250988, 61831224771620, 61831162102816,
  53034796452892, 61831162119192, 61831160808464, 61831228965896, 8333, 57432843230216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_170 : checkCert 16 5 [(1, 12), (14, 3), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_7_170 = true := rfl

private def c5_7_221 : Cert :=
  decode [61796997923892, 61779283282992, 66108408732716, 61744923546664, 62003699538020, 61969874314328, 66143036904468, 66160216775696, 53034796715020, 61831227638792, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_221 : checkCert 16 5 [(1, 13), (14, 2), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_7_221 = true := rfl

private def c5_7_232 : Cert :=
  decode [61796463150132, 61796463150128, 61796463150124, 61693920281636, 61693920281632, 61693920281628, 61969837187160, 61693920298000, 61693920297996, 61693920297992, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7_232 : checkCert 16 5 [(1, 14), (14, 1), (7, 0), (8, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_7_232 = true := rfl

private def c5_7 : Cert :=
  .C 1 (.cons 1 c5_7_1 (.cons 2 c5_7_2 (.cons 3 c5_7_13 (.cons 4 c5_7_24 (.cons 6 c5_7_43 (.cons 7 c5_7_94 (.cons 8 c5_7_105 (.cons 9 c5_7_132 (.cons 11 c5_7_151 (.cons 12 c5_7_170
  (.cons 13 c5_7_221 (.cons 14 c5_7_232 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_7 : checkCert 16 5 [(7, 0), (8, 15), (0, 5), (15, 10)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] c5_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_7_1 (checkedCCons h5_7_2 (checkedCCons h5_7_13 (checkedCCons h5_7_24 (checkedCCons h5_7_43 (checkedCCons h5_7_94 (checkedCCons h5_7_105 (checkedCCons h5_7_132
  (checkedCCons h5_7_151 (checkedCCons h5_7_170 (checkedCCons h5_7_221 (checkedCCons h5_7_232 (by rfl)))))))))))))

private def c5_8_1 : Cert :=
  decode [62106777018432]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_1 : checkCert 16 5 [(1, 1), (14, 14), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_8_1 = true := rfl

private def c5_8_2 : Cert :=
  decode [61831294747700, 35704004201584, 61831296861232, 61831296320556, 61830822374436, 61831296320544, 66212167714844, 61831301072920, 61831296336912, 61831225295884, 8365,
  62106776133736, 61830820536356, 61830955016216, 61831022122004, 61831091078160, 61831158187020, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_2 : checkCert 16 5 [(1, 2), (14, 13), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_8_2 = true := rfl

private def c5_8_21 : Cert :=
  decode [57710340769908, 61831294747700, 53000839923756, 52915007130660, 52915007130656, 61831296320540, 61831296320536, 61831225295888, 61831225295880, 8369, 48516960882732,
  62106776133736, 61830820536356, 61830955016216, 61831022125076, 61831089233936, 61831158449164, 57416131289096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_21 : checkCert 16 5 [(1, 3), (14, 12), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_8_21 = true := rfl

private def c5_8_40 : Cert :=
  decode [57313053902900, 66487642251376, 66212230071348, 66212230349872, 66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212092199948, 66212230087688, 8365,
  66487642775656, 66212230071348, 66212230349872, 66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212092199948, 66212230087688, 8357, 66211821658136,
  66211888763924, 66211955871760, 53035197533196, 57433245893640, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_40 : checkCert 16 5 [(1, 4), (14, 11), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_8_40 = true := rfl

private def c5_8_67 : Cert :=
  decode [57864850889908, 57381771806772, 53035199662128, 53000437238828, 66212232955936, 52915007130652, 66194977333264, 66194977333260, 66194916246536, 8369, 57364591937588,
  48637152888880, 48602390728748, 48516960882720, 48516960882716, 48516960882704, 66230412395532, 66230349726728, 8365, 57347412068404, 57346944144432, 57313053905964,
  44118914372640, 44118914372636, 44118914372624, 44118914372620, 66230345286664, 8361, 66211687178276, 57432843520052, 57313053910064, 57313053910060, 66211689011232,
  66211689011228, 66194977331216, 66230412395532, 66230345286664, 8345, 66143437722644, 66160617590800, 53035197533196, 57433244043272, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_67 : checkCert 16 5 [(1, 6), (14, 9), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_8_67 = true := rfl

private def c5_8_110 : Cert :=
  decode [66367852666996, 52915007392816, 48516960882732, 44118914372648, 66091897856036, 66125789929496, 66142969798676, 66160149667856, 53034729611276, 57432776122376, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_110 : checkCert 16 5 [(1, 7), (14, 8), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_8_110 = true := rfl

private def c5_8_121 : Cert :=
  decode [57312987056180, 52914940546096, 48516894036012, 44118847525928, 66091897856036, 66125789929496, 66142969795604, 66160149663760, 53034729606156, 57432776116232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_121 : checkCert 16 5 [(1, 8), (14, 7), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_8_121 = true := rfl

private def c5_8_132 : Cert :=
  decode [57588942915700, 57381706532916, 53018086901808, 53000839892012, 66212232955936, 53018086345756, 66194979457040, 66194509406220, 57432776116232, 8369, 57364526663732,
  48602390469680, 48602793381932, 48516893514784, 48620039835676, 66194509406224, 66194509406220, 66470930826248, 8365, 57415797835828, 57347346797616, 44204343958572,
  44221993325600, 44118847003676, 66194509406224, 66194509406220, 66470862652424, 8361, 57416131545140, 66091897857072, 66091897857068, 66091899691040, 66091832844316,
  66194509406224, 66194509406220, 66470930547720, 8357, 66125789929496, 66142969798676, 66160149667856, 53034729611276, 57432776122376, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_132 : checkCert 16 5 [(1, 9), (14, 6), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_8_132 = true := rfl

private def c5_8_175 : Cert :=
  decode [57415663618100, 53017617108016, 61762170523692, 61744990655528, 66091363082276, 66125789929496, 66142969798676, 66160149667856, 61832234288180, 61797002134576,
  61832235844644, 53034729606176, 53034729606172, 53034729344024, 53035130424332, 61832302707720, 8333, 57432776116232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_175 : checkCert 16 5 [(1, 11), (14, 4), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_8_175 = true := rfl

private def c5_8_194 : Cert :=
  decode [57415663618100, 61779350391856, 61762170523692, 61744990655528, 61797000037428, 61796530264108, 61711100155940, 61711100155936, 61711100155932, 61710697503768,
  66194507309072, 61831363445768, 8357, 61797000037428, 61796527905836, 66125789929508, 61710964104224, 61710496177180, 61710496177176, 66194641788944, 61831363445768, 8345,
  61797000037428, 66142969798700, 66142969798692, 66142969533472, 66142969533468, 66142969533464, 66143370616848, 61831363707912, 8341, 61797000037428, 61796997940268,
  61711100161060, 61710963579936, 66160149405724, 66160149401624, 66160550481936, 61831363445768, 8337, 61797000037428, 61797000037420, 61831363429412, 61831363183648,
  61831363183644, 61831363183640, 61831363183632, 61831363445768, 8333, 57432776122376, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_194 : checkCert 16 5 [(1, 12), (14, 3), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_8_194 = true := rfl

private def c5_8_245 : Cert :=
  decode [61796998186036, 61779818316848, 61762638447660, 61744990655528, 61986653886564, 61987054183512, 66142969795604, 66160149667856, 53034729606156, 61830889489416, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_245 : checkCert 16 5 [(1, 13), (14, 2), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_8_245 = true := rfl

private def c5_8_256 : Cert :=
  decode [61796530258996, 61796530258992, 61796530258988, 61711100150820, 61711100150816, 61711100150812, 61987012861016, 61711100167184, 61711100167180, 61711100167176, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8_256 : checkCert 16 5 [(1, 14), (14, 1), (8, 0), (7, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_8_256 = true := rfl

private def c5_8 : Cert :=
  .C 1 (.cons 1 c5_8_1 (.cons 2 c5_8_2 (.cons 3 c5_8_21 (.cons 4 c5_8_40 (.cons 6 c5_8_67 (.cons 7 c5_8_110 (.cons 8 c5_8_121 (.cons 9 c5_8_132 (.cons 11 c5_8_175 (.cons 12 c5_8_194
  (.cons 13 c5_8_245 (.cons 14 c5_8_256 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_8 : checkCert 16 5 [(8, 0), (7, 15), (0, 5), (15, 10)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] c5_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_8_1 (checkedCCons h5_8_2 (checkedCCons h5_8_21 (checkedCCons h5_8_40 (checkedCCons h5_8_67 (checkedCCons h5_8_110 (checkedCCons h5_8_121 (checkedCCons h5_8_132
  (checkedCCons h5_8_175 (checkedCCons h5_8_194 (checkedCCons h5_8_245 (checkedCCons h5_8_256 (by rfl)))))))))))))

private def c5_9_1 : Cert :=
  decode [57418213787700, 62078192219248, 61830755255344, 61830755255340, 61830755255336, 61830755255328, 61830753944604, 61831021855764, 61831088964624, 61831156073484, 8366,
  61830755255344, 61830755263532, 61830755255336, 61830755255328, 61830753944604, 61831021855764, 61831088964624, 61831156073484, 8358, 61830755263520, 61830755255324,
  61831223182360, 61831223182352, 61831223182348, 61796997661704, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_1 : checkCert 16 5 [(1, 1), (14, 14), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_9_1 = true := rfl

private def c5_9_28 : Cert :=
  decode [61831294485556, 61831293699120, 61830752904236, 39755227599912, 39840657185824, 61831295009820, 61831021859860, 61831091078160, 61831158187020, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_28 : checkCert 16 5 [(1, 2), (14, 13), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_9_28 = true := rfl

private def c5_9_39 : Cert :=
  decode [57330233804852, 61831361594420, 61831363707948, 61831363707940, 61831363707936, 61831363707932, 61831363707928, 61831225558032, 61831225558024, 8369, 48534140751916,
  61831363429428, 61831363707952, 61831363707948, 61831363707936, 61831363707932, 61831363707920, 61831158187020, 6318, 39755227337764, 39755227337760, 61830755263516,
  61831296336920, 61831225295888, 61831225558024, 8361, 57312987088948, 61831294485548, 61830753689636, 39840656923680, 61830755262492, 61831223189528, 61831225295888,
  61831225558024, 8353, 61830753952796, 61831021859860, 61831088967696, 61831158449164, 57416131020808, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_39 : checkCert 16 5 [(1, 3), (14, 12), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_9_39 = true := rfl

private def c5_9_80 : Cert :=
  decode [66211619021876, 52932187262000, 66211619546156, 66212230349876, 66212228236336, 39755227337764, 66212229039136, 66212229039132, 66212230087704, 66212092199948,
  66212230087688, 8361, 66211620332576, 66211620594716, 66211888505876, 66212230349876, 66212229563440, 66211957444644, 49189062485152, 66211621905436, 66212230071320,
  66212092199948, 66212230087688, 8337, 53035197277196, 57433243788296, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_80 : checkCert 16 5 [(1, 4), (14, 11), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_9_80 = true := rfl

private def c5_9_107 : Cert :=
  decode [57381370988592, 57329965598764, 66212091675688, 57330232199200, 57330234066972, 66212091675668, 57330234066960, 66230412379148, 8374, 66230412395572, 53034863822896,
  53035130947628, 52932187261984, 66230412395548, 66212091398160, 52932187261964, 66230345286664, 8369, 57364191121460, 48636817606704, 48534006796332, 48534006536224,
  66211621905436, 66194977072144, 66194977072140, 57433243781128, 8365, 66230412657716, 66125991282736, 66194979194924, 39755227599904, 39755227599900, 66212091955216,
  39755227599884, 66230345286664, 8361, 66211620332576, 66211620594716, 66143437460500, 66160617328656, 53035197271052, 57433243781128, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_107 : checkCert 16 5 [(1, 6), (14, 9), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_9_107 = true := rfl

private def c5_9_150 : Cert :=
  decode [57330233772084, 66486969304116, 53034863822896, 66486902735916, 66486902735908, 66486902735896, 66486974039056, 66486902735884, 66470930826248, 8369, 48534140751916,
  39755227599912, 66074718250016, 66211754286132, 66211754286128, 66211754286124, 66211754286116, 66212089830424, 66194977594384, 66194977594380, 57433244305416, 8349,
  66143437460500, 66160617328656, 53035197271052, 57433243781128, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_150 : checkCert 16 5 [(1, 7), (14, 8), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_9_150 = true := rfl

private def c5_9_177 : Cert :=
  decode [57606122784884, 52932120415280, 48534073905196, 39755160753192, 66230345532468, 57330166930480, 39806700362796, 39823946816548, 39823945505816, 39823945505808,
  66230412395532, 66230349726728, 8353, 66074317431836, 66142902690836, 66160082560016, 53034662503436, 57432709014536, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_177 : checkCert 16 5 [(1, 8), (14, 7), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_9_177 = true := rfl

private def c5_9_196 : Cert :=
  decode [57330166925364, 52932120415280, 48534073905196, 39755160753192, 66074250322976, 66074317431836, 66142902690836, 66160082560016, 53034662503436, 57432709014536, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_196 : checkCert 16 5 [(1, 9), (14, 6), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_9_196 = true := rfl

private def c5_9_207 : Cert :=
  decode [57415730726964, 53017684216880, 61762237632556, 61727945004072, 66074250322976, 66074317431836, 66142902690836, 66160082560016, 53034662503436, 61831229752368,
  61831228687404, 61831228425256, 61831229211680, 61831229211676, 61831229211668, 61830956581904, 61831229752332, 8330, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_207 : checkCert 16 5 [(1, 11), (14, 4), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_9_207 = true := rfl

private def c5_9_226 : Cert :=
  decode [57415730726964, 61779818578992, 61762237632556, 61727945004072, 61796998448180, 61796998448172, 61728280026148, 61727810263072, 61727810263068, 61728278715416,
  61830956598288, 61830957122568, 8353, 61796998448180, 61796998448172, 61728280027172, 61727743154208, 61727743154204, 61728278454296, 61830956598288, 61830957122568, 8349,
  61796998448180, 61796998448172, 61728280029220, 66142902428704, 66142902424604, 61830956598296, 66143370355728, 61830957122568, 8341, 61796998448180, 61796998448172,
  66160082292772, 61830956581920, 66160082297884, 66160550219800, 66212233775120, 61831363707912, 8337, 61797000037428, 61797000037420, 61831363183652, 61831363183648,
  61831363183644, 61831363183640, 61831363183632, 61831363183624, 8333, 61728280048648, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_226 : checkCert 16 5 [(1, 12), (14, 3), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_9_226 = true := rfl

private def c5_9_277 : Cert :=
  decode [61796597368884, 61779417500720, 66074048996396, 61727945004072, 61797002380336, 61831223969836, 61796530013220, 61728280026144, 61727810263068, 66212234266648,
  61711037236240, 61831963493388, 8353, 61797003969584, 61831223969836, 61831367624740, 61728280027168, 61727743154204, 66212234266648, 61727743154192, 61832303232012, 8349,
  61797003969584, 61831223969836, 61831223216164, 66142902428704, 66142902424604, 66212090873880, 66142901396496, 61832303232012, 8341, 61797003183152, 66074719817772,
  61831367624740, 66074720407584, 66074720407580, 66212234266648, 66194442293264, 61832302445580, 8337, 53034662497292, 57432709007368, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_277 : checkCert 16 5 [(1, 13), (14, 2), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_9_277 = true := rfl

private def c5_9_320 : Cert :=
  decode [61796597367860, 61796597367856, 61728146326572, 61728280020004, 61728280020000, 66074652976156, 61779417498672, 61728012108844, 61727944999976, 61728278709280,
  61728280019996, 61728280019988, 61728280019984, 61728280019980, 8346, 66194442298384, 66194442298380, 61728280036360, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9_320 : checkCert 16 5 [(1, 14), (14, 1), (9, 0), (6, 15), (0, 5), (15, 10)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_9_320 = true := rfl

private def c5_9 : Cert :=
  .C 1 (.cons 1 c5_9_1 (.cons 2 c5_9_28 (.cons 3 c5_9_39 (.cons 4 c5_9_80 (.cons 6 c5_9_107 (.cons 7 c5_9_150 (.cons 8 c5_9_177 (.cons 9 c5_9_196 (.cons 11 c5_9_207 (.cons 12
  c5_9_226 (.cons 13 c5_9_277 (.cons 14 c5_9_320 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_9 : checkCert 16 5 [(9, 0), (6, 15), (0, 5), (15, 10)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] c5_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_9_1 (checkedCCons h5_9_28 (checkedCCons h5_9_39 (checkedCCons h5_9_80 (checkedCCons h5_9_107 (checkedCCons h5_9_150 (checkedCCons h5_9_177 (checkedCCons h5_9_196
  (checkedCCons h5_9_207 (checkedCCons h5_9_226 (checkedCCons h5_9_277 (checkedCCons h5_9_320 (by rfl)))))))))))))

private def c5_10_1 : Cert :=
  decode [57347413674036, 62077250352240, 66214306809904, 61831363429420, 66214239406116, 66214239406112, 61830889473052, 61830956581912, 61831091340304, 61831157908492, 8366,
  66214381488176, 66214380963884, 61831222936612, 66214380963872, 61830889473052, 61830956581912, 61831090799632, 61831157908492, 8358, 61831301072928, 61831301072924,
  61831301072920, 61831301072912, 61831301072908, 61796999513096, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_1 : checkCert 16 5 [(1, 1), (14, 14), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_10_1 = true := rfl

private def c5_10_28 : Cert :=
  decode [61831294223412, 61831294223408, 61831294223404, 61831294223396, 61831294223392, 61831294223388, 61831294223384, 61831091078160, 61831158187020, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_28 : checkCert 16 5 [(1, 2), (14, 13), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_10_28 = true := rfl

private def c5_10_39 : Cert :=
  decode [57347413936180, 61831363707952, 44170453979180, 61831363707956, 66212234561580, 66231493724196, 44239039330336, 61831223191580, 66212234561560, 66212234561552,
  61831225558024, 8357, 62106642442336, 61831363707956, 66212234561580, 66231493724196, 66212234561568, 66231493724188, 66212234561560, 61831225033744, 61831225558024, 8349,
  62106910353496, 62107044565072, 61831158449164, 57416133412872, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_39 : checkCert 16 5 [(1, 3), (14, 12), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_10_39 = true := rfl

private def c5_10_66 : Cert :=
  decode [57347413936180, 66487508035696, 44170453979180, 66212230349876, 44239106639920, 66211554796580, 66487508822112, 66487508822108, 66212230071320, 66212092199948,
  66212230087688, 8357, 66212230071348, 44239106639920, 66212234266660, 66212230071328, 66211689015324, 66212230071320, 66212092199948, 66212230087688, 8353, 66487709886556,
  66487776995416, 66212230349876, 66212230349872, 66212230349860, 66212230349856, 66212230349852, 66212230349848, 66212092199948, 66212230087688, 8337, 53311152868428,
  57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_66 : checkCert 16 5 [(1, 4), (14, 11), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_10_66 = true := rfl

private def c5_10_101 : Cert :=
  decode [57347413936180, 66230412117044, 52949367425072, 53034930669612, 66212234004512, 52949367131164, 66212092217360, 66212234004492, 66230345286664, 8369, 57347145467956,
  44170453977136, 66160619718700, 44170453979168, 66212233480220, 66230345286672, 66230412395532, 66230349726728, 8365, 66230412657716, 44239181875248, 66143439849516,
  66212234561568, 66212234561564, 66212234561552, 66212234561548, 66230345286664, 8357, 57347412068404, 44204343956528, 66143439849516, 44118780154912, 44238703696924,
  44238703696912, 66230348678156, 66230345286664, 8353, 66230412657716, 66230142633008, 44204276847660, 44101600285728, 66211754023964, 66230343959568, 66230348678156,
  66230345286664, 8349, 66230412657716, 44239181875248, 66143439849516, 66231492708384, 66212234561564, 66212234561552, 66212234561548, 66230345286664, 8345, 57347413936180,
  66230411871280, 66143439849516, 66160617066528, 66212233480220, 66230345286672, 66230412395532, 66230349726728, 8337, 66230278423604, 44239181318192, 66143372740652,
  66212234037280, 66231351674908, 66230282355728, 66177799587852, 66230345286664, 8333, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_101 : checkCert 16 5 [(1, 6), (14, 9), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_10_101 = true := rfl

private def c5_10_176 : Cert :=
  decode [57347413641268, 52949367131184, 66230412379188, 44170453977136, 66230411592748, 44170453717028, 44170453717016, 66230412395536, 66230412379148, 66230349726728, 8365,
  66230412379188, 66230411592752, 44204411065388, 44136025904164, 66230412395544, 66194976810000, 66230412379148, 66230349726728, 8357, 66230412379188, 66230412657712,
  66230412657708, 66230412657700, 66230412657688, 66230412657680, 66230412379148, 66230349726728, 8353, 66230412379188, 66230412657712, 66230412657708, 66230412657700,
  66230412657688, 66230412657680, 66230412379148, 66230349726728, 8349, 57347413641268, 44239106639920, 44204744512556, 66211554793508, 66212232464408, 66194976806928,
  66230345286668, 57433244567560, 8345, 57347413641268, 44239106639920, 66160617066540, 66160617066532, 66160619163672, 66160619718672, 66230345286668, 57433044551688, 8337,
  66230282617908, 66230412117040, 66230282617900, 66230282617892, 66230282617880, 66230282617872, 66212091675660, 66230349218824, 8333, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_176 : checkCert 16 5 [(1, 7), (14, 8), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_10_176 = true := rfl

private def c5_10_243 : Cert :=
  decode [57347346794548, 66230345532468, 66212091397168, 66230412117036, 66230412117028, 66230412117016, 66230412117008, 66230412395532, 66230349726728, 8369, 44170387132460,
  66230345532468, 66230412379184, 44204411065388, 44136025904164, 66230412395544, 66194976810000, 66230412395532, 66230349726728, 8357, 66230412657716, 66230412379184,
  66143439849516, 44221993327652, 66212234266648, 66230412379152, 66230412395532, 66230349726728, 8353, 66230345532468, 66230412379184, 66143439849516, 66109077462052,
  66212234266648, 66230412379152, 66230412395532, 66230349726728, 8349, 66230345548852, 44239106639920, 66143439849516, 66211554793508, 66194976806936, 66194976806928,
  66194976806924, 66230349464584, 8345, 66230345548852, 66230344762416, 66143439849516, 66160617066532, 66160552316952, 66160552316944, 66230348956684, 66230349464584, 8337,
  66230345024564, 66230412379184, 66230282617900, 66230282617892, 66230282617880, 66230282617872, 66177799587852, 66230349218824, 8333, 57433246173192, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_243 : checkCert 16 5 [(1, 8), (14, 7), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c5_10_243 = true := rfl

private def c5_10_310 : Cert :=
  decode [57347413936180, 52949300284464, 44170387132460, 66230345532468, 44221993879600, 44204746872876, 44221858141216, 66212096013340, 44412049839184, 44221993350156,
  66230349726728, 8357, 57347346794548, 44221993879600, 66230343959596, 44221523563552, 44221992016924, 44221992016912, 66230348153868, 66230349464584, 8353, 66230345532468,
  44221993879600, 44204744774700, 44221456454688, 66109012715548, 66194576514064, 66194576514060, 66230349726728, 8349, 66230345532468, 44221993879600, 44204744512556,
  66212232464416, 44221387265052, 66194643626000, 66194643625996, 66230349726728, 8345, 66435971305552, 53310551247948, 57708597758024, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_310 : checkCert 16 5 [(1, 9), (14, 6), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c5_10_310 = true := rfl

private def c5_10_353 : Cert :=
  decode [57416133412916, 53225256143984, 61831363707956, 61797000037424, 61831363429412, 66212233480224, 66212233480220, 61762639761432, 61831363445772, 61831363445768, 8365,
  57415797835828, 61797000037424, 61831363429412, 44221590672416, 44497547056220, 61831363445784, 61831363445772, 61831363445768, 8357, 57415797835828, 61797000037424,
  61831363429412, 44221523563552, 66091832846364, 66212234266648, 61831363445772, 61831363445768, 8353, 57415797835828, 61797000037424, 61831363429412, 44221456454688,
  66109012715548, 44497412838488, 61831363445772, 61831363445768, 8349, 44497947354200, 61831362921524, 61797000037424, 61831363429412, 66212233480224, 66212233480220,
  66160549957656, 61831363445772, 61831363445768, 8337, 57415797835828, 61797000037424, 61831363429412, 53034594913312, 53034594913308, 53035129900056, 53035131784204,
  61831363445768, 8333, 44773783934088, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_353 : checkCert 16 5 [(1, 11), (14, 4), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 3, 6, 7, 8, 9, 12, 13, 14] c5_10_353 = true := rfl

private def c5_10_412 : Cert :=
  decode [57415797835828, 61779820168240, 61745191981100, 61797000037428, 61745326195756, 61831366838308, 61745459889184, 62021013099612, 61745459905560, 61831229305872,
  61745460429832, 8357, 61797000037428, 61745326195756, 61831366838308, 61745459889184, 66212233480220, 61745459889176, 61745459905552, 61745460429832, 8353, 61797000037428,
  61745326195756, 61831366838308, 61745459889184, 66212233480220, 61745459889176, 61745459905552, 61745460429832, 8349, 62021413921880, 61797000037428, 61745326195756,
  61745459889188, 61745459889184, 61745459381276, 61745459381272, 61745459905552, 61745460429832, 8337, 61831363167244, 44773783934088, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_412 : checkCert 16 5 [(1, 12), (14, 3), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 2, 4, 6, 7, 8, 9, 11, 13, 14] c5_10_412 = true := rfl

private def c5_10_455 : Cert :=
  decode [61796664476724, 61779484607536, 61745191978028, 62021012378724, 61745458584608, 62020878160988, 62021413921880, 66160621271056, 66177801140236, 61745459905544, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_455 : checkCert 16 5 [(1, 13), (14, 2), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [1, 3, 4, 6, 7, 8, 9, 11, 12, 14] c5_10_455 = true := rfl

private def c5_10_466 : Cert :=
  decode [61796664476724, 61745326195760, 61745326195756, 61745459889188, 61745259086896, 61745191978028, 61745458840612, 61745459889184, 61745459889180, 61745459889176,
  61745459889168, 61745459889164, 8354, 61745259086896, 61745191978028, 61745458840612, 61745458578464, 61745459889180, 61745459889176, 61745459889168, 61745459889164, 8350,
  61745459889176, 61745259086896, 61745191978028, 61745458840612, 61745458578464, 61745459889180, 61745459889176, 61745460429840, 61745459889164, 8338, 62297367398476,
  61745459905544, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10_466 : checkCert 16 5 [(1, 14), (14, 1), (10, 0), (5, 15), (0, 5), (15, 10)] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] [2, 3, 4, 6, 7, 8, 9, 11, 12, 13] c5_10_466 = true := rfl

private def c5_10 : Cert :=
  .C 1 (.cons 1 c5_10_1 (.cons 2 c5_10_28 (.cons 3 c5_10_39 (.cons 4 c5_10_66 (.cons 6 c5_10_101 (.cons 7 c5_10_176 (.cons 8 c5_10_243 (.cons 9 c5_10_310 (.cons 11 c5_10_353 (.cons
  12 c5_10_412 (.cons 13 c5_10_455 (.cons 14 c5_10_466 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h5_10 : checkCert 16 5 [(10, 0), (5, 15), (0, 5), (15, 10)] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] [1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14] c5_10 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h5_10_1 (checkedCCons h5_10_28 (checkedCCons h5_10_39 (checkedCCons h5_10_66 (checkedCCons h5_10_101 (checkedCCons h5_10_176 (checkedCCons h5_10_243 (checkedCCons
  h5_10_310 (checkedCCons h5_10_353 (checkedCCons h5_10_412 (checkedCCons h5_10_455 (checkedCCons h5_10_466 (by rfl)))))))))))))

private def c6_6_1 : Cert :=
  decode [61830956860416]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_1 : checkCert 16 6 [(1, 1), (14, 14), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c6_6_1 = true := rfl

private def c6_6_2 : Cert :=
  decode [61830956860468, 61831296320560, 61831293699116, 61831296320552, 61831296320544, 61831293699100, 61831293699092, 61831293699088, 61831225295884, 8369, 61830957122608,
  61830957122604, 61830957122600, 61830957122592, 61830957122588, 61830957122580, 61831225558032, 61831223968780, 8365, 61830956860456, 61830956860448, 61830956860444,
  61830956860436, 61831089751056, 61779819906060, 61796998448136, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_2 : checkCert 16 6 [(1, 2), (14, 13), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c6_6_2 = true := rfl

private def c6_6_29 : Cert :=
  decode [62004233001076, 61830953971760, 57364591413300, 48602801584172, 61830621042728, 61830957122608, 61830957122600, 61830957122592, 61830957122588, 61830957122580,
  61831156859916, 6306, 61830956581916, 61831222663188, 61831223968784, 61796998448136, 8365, 62004233787496, 61830957122612, 66194985977900, 61830955016232, 61830822369312,
  61830822369308, 61830956581908, 61831223968784, 61796998448136, 8353, 61830955277340, 61830955799572, 61762638712848, 61779818578956, 57416131807240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_29 : checkCert 16 6 [(1, 3), (14, 12), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c6_6_29 = true := rfl

private def c6_6_62 : Cert :=
  decode [57381771282480, 66212229022764, 66212230071336, 66212230071328, 66212230071324, 66212230071316, 66212229547024, 66212024550412, 8374, 62004233263216, 66212229022772,
  57364526434352, 66212091955240, 48637085754400, 61831222663196, 66212091955220, 66212091937804, 66212229022728, 8365, 62004233787496, 62004234311776, 61830955277340,
  61830955799572, 61762638712848, 53018085297164, 57416131807240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_62 : checkCert 16 6 [(1, 4), (14, 11), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c6_6_62 = true := rfl

private def c6_6_89 : Cert :=
  decode [40117012551796, 57381773674548, 53000303070256, 53035132258348, 52880513748000, 66211823223836, 61796597401616, 66212091675660, 66194978915336, 8369, 66212230071348,
  48602860233776, 48602858131500, 48637085754400, 66212230349872, 66212229022760, 66212229022752, 66212229022748, 66212229022740, 66212023501836, 6302, 40117015435344,
  66194977851404, 66194979439624, 8365, 66212230071348, 57347411547184, 44204813722668, 44238569215008, 66212089567260, 66212089567248, 66194977851404, 66194979439624, 8361,
  40117013862496, 40117014124636, 66212230071348, 66211822449712, 66194978146348, 40307139319968, 66211890336796, 66212090873872, 66194977851404, 66194979439624, 8341,
  48810096613456, 53208143124556, 57606189635656, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_89 : checkCert 16 6 [(1, 5), (14, 10), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c6_6_89 = true := rfl

private def c6_6_138 : Cert :=
  decode [40117012551796, 66212091397172, 66212024566832, 66212024550444, 53000906744872, 66212024550420, 57415730759696, 66126259980300, 66212096132104, 8369, 66230412379188,
  48602860233776, 48602860228652, 66211487684648, 66194976544788, 66194976544784, 66194643617804, 66230412395528, 8365, 40117013338216, 40117013862496, 66126258117660,
  66125991253012, 48636817313808, 53034863823884, 26922873021512, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_138 : checkCert 16 6 [(1, 7), (14, 8), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c6_6_138 = true := rfl

private def c6_6_165 : Cert :=
  decode [57433243781172, 57381773379636, 53000837532720, 53035132258348, 53000906744872, 66211823781908, 53017482365968, 66126259980300, 57433246173192, 8369, 48637150761004,
  44239104250920, 66211754286112, 66125857037340, 66125991253012, 48636817313808, 57432709302324, 66230278177840, 66194979457068, 66230278161448, 66177799587860, 66230278161424,
  53034863822860, 66230345286664, 8333, 57432910333960, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_165 : checkCert 16 6 [(1, 8), (14, 7), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c6_6_165 = true := rfl

private def c6_6_192 : Cert :=
  decode [57416131020852, 57433111659572, 66177731937328, 53018086344748, 66177799029792, 66212025108508, 53017482365968, 66177799046156, 66177799046152, 8369, 48620038000684,
  61745458058280, 61830887644192, 66125857037340, 57433246155828, 57416130765872, 61831224264748, 66143439296544, 66125990990876, 66194709710864, 66194642569228, 66212230087688,
  8341, 48636817313808, 53034863823884, 57432910333960, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_192 : checkCert 16 6 [(1, 10), (14, 5), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c6_6_192 = true := rfl

private def c6_6_219 : Cert :=
  decode [57416131020852, 57381706532916, 61779685934128, 61831158466600, 53017482939424, 61779819627548, 53017482939412, 61779819643916, 61779819643912, 8369, 61762637926444,
  61745458058280, 61830887644192, 57416133395508, 61796997668912, 61796997932072, 61830822372384, 66109012711452, 66194576513044, 66194643617804, 61831363445768, 8349,
  57416133395508, 61796997407792, 61830754502696, 61831222928416, 61831158449200, 61831362905132, 61831363429408, 61831363429404, 61831363429392, 61831224771596, 6302,
  66125990990868, 66194642569228, 61831363445768, 8341, 57416133395508, 61796997145648, 48637152598056, 61831222666272, 48637085751324, 48636817051668, 66194776524812,
  61831363445768, 8337, 61831363707956, 61797000037424, 61831363167272, 61831363167264, 61831363429404, 61831363167252, 61831228949516, 61831363445768, 8333, 66177736655920,
  66196123419692, 66196123943976, 66196123943968, 66196123943964, 66230345548820, 66196123943952, 66195985810444, 8330, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_219 : checkCert 16 6 [(1, 11), (14, 4), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c6_6_219 = true := rfl

private def c6_6_285 : Cert :=
  decode [61779687769136, 61762507899948, 61797469537320, 61797469537312, 57432908761116, 61676677497876, 61797469537296, 61797469537292, 8322]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_285 : checkCert 16 6 [(2, 1), (13, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [3, 4, 5, 7, 8, 10, 11, 12] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_285 = true := rfl

private def c6_6_294 : Cert :=
  decode [53034864135168]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_294 : checkCert 16 6 [(3, 1), (12, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 4, 5, 7, 8, 10, 11, 13] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_294 = true := rfl

private def c6_6_295 : Cert :=
  decode [48636817313792]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_295 : checkCert 16 6 [(4, 1), (11, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 5, 7, 8, 10, 12, 13] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_295 = true := rfl

private def c6_6_296 : Cert :=
  decode [61796395795508, 61831223183404, 61779683574832, 61762503705644, 61796395795488, 61796395795484, 61831367919632, 61796395795468, 6314, 61779213829168, 61762036057132,
  66212234561568, 66212233512988, 66212234561552, 61676675679244, 6306, 66125990990876, 61779215647792, 61762036057132, 61676677497888, 61676677514268, 61815118906384,
  61676677497868, 6294, 61779213550640, 61762036057132, 57329898227744, 57329898227740, 61814988342288, 61676675400716, 6290, 61797469537288, 8321]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_296 : checkCert 16 6 [(5, 1), (10, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 7, 8, 11, 12, 13] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_296 = true := rfl

private def c6_6_329 : Cert :=
  decode [61796395795508, 61796393951276, 61796997932072, 61830822372384, 66125856775196, 40116612782164, 66126191008784, 57432843225096, 8321]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_329 : checkCert 16 6 [(7, 1), (8, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 10, 11, 12, 13] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_329 = true := rfl

private def c6_6_338 : Cert :=
  decode [61796998187060, 61831223707692, 61796998194216, 61710496177184, 61830889481244, 40116946753620, 66126190747664, 61797469537288, 8321]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_338 : checkCert 16 6 [(8, 1), (7, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 10, 11, 12, 13] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_338 = true := rfl

private def c6_6_347 : Cert :=
  decode [61796662117428, 61831223183404, 61745326203944, 61744855913504, 61745459897372, 61831023784980, 40116946229328, 61745328030728, 8321]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_347 : checkCert 16 6 [(10, 1), (5, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 7, 8, 11, 12, 13] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_347 = true := rfl

private def c6_6_356 : Cert :=
  decode [61796395795508, 61762503708716, 61762506073128, 61762639766560, 61779551192112, 66212234561576, 61762036057120, 61762036057116, 61762036057108, 61762503705612, 6302,
  61762639766548, 66194643695632, 61797469537288, 8321]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_356 : checkCert 16 6 [(11, 1), (4, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 5, 7, 8, 10, 12, 13] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_356 = true := rfl

private def c6_6_371 : Cert :=
  decode [61779215926272]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_371 : checkCert 16 6 [(12, 1), (3, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 4, 5, 7, 8, 10, 11, 13] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_371 = true := rfl

private def c6_6_372 : Cert :=
  decode [57415929694256, 61762036057132, 57415795476520, 57415527565344, 57415527303196, 57415529433108, 57415529433104, 61676677252108, 8322]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_372 : checkCert 16 6 [(13, 1), (2, 14), (1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [3, 4, 5, 7, 8, 10, 11, 12] [2, 4, 5, 7, 8, 10, 11, 13] c6_6_372 = true := rfl

private def c6_6_284 : Cert :=
  .V 1 (.cons 2 c6_6_285 (.cons 3 c6_6_294 (.cons 4 c6_6_295 (.cons 5 c6_6_296 (.cons 7 c6_6_329 (.cons 8 c6_6_338 (.cons 10 c6_6_347 (.cons 11 c6_6_356 (.cons 12 c6_6_371 (.cons 13
  c6_6_372 .nil))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_284 : checkCert 16 6 [(1, 12), (14, 3), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c6_6_284 = true := by
  apply checkedV (by rfl)
  exact (checkedVCons h6_6_285 (checkedVCons h6_6_294 (checkedVCons h6_6_295 (checkedVCons h6_6_296 (checkedVCons h6_6_329 (checkedVCons h6_6_338 (checkedVCons h6_6_347 (checkedVCons
  h6_6_356 (checkedVCons h6_6_371 (checkedVCons h6_6_372 (by rfl)))))))))))

private def c6_6_381 : Cert :=
  decode [61797000037428, 61779685934128, 61779819628588, 61779819627560, 61831158466592, 66212025108508, 61779819627540, 61779819627536, 61779819906060, 8369, 62037992170604,
  61745458058280, 61830887644192, 66125857037340, 66125991253012, 61797000037424, 61797000037420, 61831225558056, 66126192578592, 48637085751324, 61831363429396, 61831363429392,
  61831229211660, 8337, 53034863823884, 61831229752328, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_381 : checkCert 16 6 [(1, 13), (14, 2), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c6_6_381 = true := rfl

private def c6_6_408 : Cert :=
  decode [61796997661748, 61796997661744, 61796997661740, 62364413872232, 61830755255328, 66126263629852, 66126192605204, 66126192605200, 57432910362636, 61830755795976, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6_408 : checkCert 16 6 [(1, 14), (14, 1), (6, 0), (9, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c6_6_408 = true := rfl

private def c6_6 : Cert :=
  .C 1 (.cons 1 c6_6_1 (.cons 2 c6_6_2 (.cons 3 c6_6_29 (.cons 4 c6_6_62 (.cons 5 c6_6_89 (.cons 7 c6_6_138 (.cons 8 c6_6_165 (.cons 10 c6_6_192 (.cons 11 c6_6_219 (.cons 12 c6_6_284
  (.cons 13 c6_6_381 (.cons 14 c6_6_408 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_6 : checkCert 16 6 [(6, 0), (9, 15), (0, 6), (15, 9)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] c6_6 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_6_1 (checkedCCons h6_6_2 (checkedCCons h6_6_29 (checkedCCons h6_6_62 (checkedCCons h6_6_89 (checkedCCons h6_6_138 (checkedCCons h6_6_165 (checkedCCons h6_6_192
  (checkedCCons h6_6_219 (checkedCCons h6_6_284 (checkedCCons h6_6_381 (checkedCCons h6_6_408 (by rfl)))))))))))))

private def c6_7_1 : Cert :=
  decode [62106844126272]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_1 : checkCert 16 6 [(1, 1), (14, 14), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c6_7_1 = true := rfl

private def c6_7_2 : Cert :=
  decode [61830890013748, 53725240516848, 61830887119916, 62106843241576, 61830887644196, 61830888429592, 61831022384148, 61831089488912, 61779818316812, 61796999513096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_2 : checkCert 16 6 [(1, 2), (14, 13), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c6_7_2 = true := rfl

private def c6_7_13 : Cert :=
  decode [57295874039860, 61830890013748, 53035132258348, 61830886857768, 61830889479200, 61831363429404, 61831225558036, 61831225558032, 61796998185992, 8369, 61830887119916,
  62106843241576, 61830890013748, 61830890013740, 61830890013736, 61830890013728, 61830890013724, 61831223706644, 61831225558032, 61796998185992, 8357, 61830888430616,
  61831022384148, 61762638450704, 61779818318860, 57416131545096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_13 : checkCert 16 6 [(1, 3), (14, 12), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c6_7_13 = true := rfl

private def c6_7_40 : Cert :=
  decode [57432776116276, 62106842717296, 61830887119916, 44101734506536, 61830887644196, 61830888429592, 61831022384148, 61762638450704, 53018085035020, 57433246155784, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_40 : checkCert 16 6 [(1, 4), (14, 11), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c6_7_40 = true := rfl

private def c6_7_51 : Cert :=
  decode [66385032535156, 66212230071348, 66211753499696, 53035132258348, 66211756121120, 66211756121116, 66212090354704, 66212091397132, 66194978915336, 8369, 57364593805364,
  48602323623984, 48602858393644, 48499780755488, 66211756121116, 66212090354704, 57433244310540, 66194978915336, 8365, 66212230071348, 66212230087728, 66211754023980,
  66212227990560, 66212227990556, 66212090354704, 66194977589260, 66194978915336, 8361, 66211754286116, 66211755071512, 66211889026068, 48637151285264, 53035197795340,
  57433244305416, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_51 : checkCert 16 6 [(1, 5), (14, 10), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c6_7_51 = true := rfl

private def c6_7_86 : Cert :=
  decode [57432776116276, 52897827528752, 48636683096108, 44238636586024, 66109077724196, 66108744275992, 66143036904468, 48636750204944, 53034796715020, 66195050464264, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_86 : checkCert 16 6 [(1, 7), (14, 8), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c6_7_86 = true := rfl

private def c6_7_97 : Cert :=
  decode [57295874039860, 52897827528752, 66109077199916, 44101734506536, 66109077724196, 66108744275992, 66143036904468, 48636750204944, 53034796715020, 57432843230216, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_97 : checkCert 16 6 [(1, 8), (14, 7), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c6_7_97 = true := rfl

private def c6_7_108 : Cert :=
  decode [57416131282996, 53017550004272, 48620038262828, 61745458320424, 61727743680548, 66108744275992, 66143036904468, 57416133412916, 48636750208048, 48636750208044,
  48636749942816, 48636749945884, 48637084176400, 48602858658828, 57433042978824, 8337, 53034796715020, 57432843225096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_108 : checkCert 16 6 [(1, 10), (14, 5), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c6_7_108 = true := rfl

private def c6_7_127 : Cert :=
  decode [57416133395508, 53017550004272, 61762638188588, 61745458320424, 66108542950436, 66108744277016, 66143036906516, 57416133395508, 61797000037424, 48636750204968,
  61831362921504, 61831362921500, 48636749942804, 66194777835532, 61831229490184, 8337, 53034796719116, 57432843225096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_127 : checkCert 16 6 [(1, 11), (14, 4), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c6_7_127 = true := rfl

private def c6_7_146 : Cert :=
  decode [57415596515380, 53293505863792, 61762103418924, 61744923549736, 61727743680548, 61693918453784, 61969874051156, 48636750204944, 61796462904372, 61796463157292,
  53034796457000, 53034796456992, 53034796452892, 53034796456980, 53035130686480, 61797876384776, 8333, 61779688031280, 61762508162092, 61797536646184, 61797536646180,
  57432841914392, 57432842176532, 61797536646160, 61798010323980, 8330, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_146 : checkCert 16 6 [(1, 12), (14, 3), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c6_7_146 = true := rfl

private def c6_7_173 : Cert :=
  decode [61796997923892, 61779818054704, 61762103418924, 61745458320424, 61727743680548, 66108744275992, 66143036904468, 48636750208016, 53034796715020, 61830822380552, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_173 : checkCert 16 6 [(1, 13), (14, 2), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c6_7_173 = true := rfl

private def c6_7_184 : Cert :=
  decode [61796997923892, 61796997923888, 61796997923884, 61830822904872, 61830822364192, 61830822904860, 61830822904852, 61830822904848, 57432843230220, 61830822642696, 10369]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7_184 : checkCert 16 6 [(1, 14), (14, 1), (7, 0), (8, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c6_7_184 = true := rfl

private def c6_7 : Cert :=
  .C 1 (.cons 1 c6_7_1 (.cons 2 c6_7_2 (.cons 3 c6_7_13 (.cons 4 c6_7_40 (.cons 5 c6_7_51 (.cons 7 c6_7_86 (.cons 8 c6_7_97 (.cons 10 c6_7_108 (.cons 11 c6_7_127 (.cons 12 c6_7_146
  (.cons 13 c6_7_173 (.cons 14 c6_7_184 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_7 : checkCert 16 6 [(7, 0), (8, 15), (0, 6), (15, 9)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] c6_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_7_1 (checkedCCons h6_7_2 (checkedCCons h6_7_13 (checkedCCons h6_7_40 (checkedCCons h6_7_51 (checkedCCons h6_7_86 (checkedCCons h6_7_97 (checkedCCons h6_7_108
  (checkedCCons h6_7_127 (checkedCCons h6_7_146 (checkedCCons h6_7_173 (checkedCCons h6_7_184 (by rfl)))))))))))))

private def c6_8_1 : Cert :=
  decode [61830822642688]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_1 : checkCert 16 6 [(1, 1), (14, 14), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c6_8_1 = true := rfl

private def c6_8_2 : Cert :=
  decode [57313053902900, 61831296320560, 61831296074796, 61831296320552, 61831296320544, 61831301072924, 61831225295892, 61796941334544, 61831225295884, 8369, 48516960885804,
  44118914372648, 61830820536356, 61830955016216, 61831022125076, 35442342239248, 61779819906060, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_2 : checkCert 16 6 [(1, 2), (14, 13), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c6_8_2 = true := rfl

private def c6_8_21 : Cert :=
  decode [57313053908020, 61830822364212, 53035132258348, 52914873441320, 52915007134752, 61831363429404, 61831225558036, 61831225558032, 61797000037384, 8369, 49620324474156,
  62106776133736, 57432841914420, 57312651516972, 35339867266088, 35340000959520, 35340000959516, 61831225558036, 61831225558032, 61797000037384, 8357, 61830955016216,
  61831022122004, 61762638188560, 61779818056716, 57416131282952, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_21 : checkCert 16 6 [(1, 3), (14, 12), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c6_8_21 = true := rfl

private def c6_8_48 : Cert :=
  decode [57313053902900, 52915007396912, 66212162962484, 66212230087728, 48516960882728, 48516960882720, 48516960882716, 48516960882708, 61796997931020, 66212230087688, 8365,
  44118914374696, 35340001221668, 61830955014168, 61831022122004, 61762638188560, 53018084772876, 57433246155784, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_48 : checkCert 16 6 [(1, 4), (14, 11), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c6_8_48 = true := rfl

private def c6_8_67 : Cert :=
  decode [66487641989236, 57381771806772, 53000437242928, 53035132258348, 52915007134752, 52915007134748, 66212090093584, 57433244049420, 66195050218504, 8369, 57364591937588,
  66212230087728, 48602390728748, 48516960623648, 48516960620572, 48516960885776, 48516960885772, 66194979439624, 8365, 57347412068404, 57346944144432, 66194710726700,
  44118914110496, 44118914374684, 44118914374672, 44118914374668, 66194978915336, 8361, 66211687178276, 66211821656088, 66211888763924, 48637151023120, 53035197533196,
  57433244043272, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_67 : checkCert 16 6 [(1, 5), (14, 10), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c6_8_67 = true := rfl

private def c6_8_102 : Cert :=
  decode [57313053908020, 52915007396912, 48516960882732, 44118914372648, 35340001221668, 35443011230744, 66142969798676, 35443010706448, 53034729611276, 66195050464264, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_102 : checkCert 16 6 [(1, 7), (14, 8), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c6_8_102 = true := rfl

private def c6_8_113 : Cert :=
  decode [57313053902900, 52915007396912, 48516960882732, 44118914372648, 35340001221668, 66125789927448, 66142969795604, 48636683096080, 53034729606156, 57432776116232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_113 : checkCert 16 6 [(1, 8), (14, 7), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c6_8_113 = true := rfl

private def c6_8_124 : Cert :=
  decode [57415663618100, 53017617112112, 48619570597932, 61744990655528, 61710698028068, 66125789927448, 66142969795604, 48636683096080, 57416131545140, 61797003428912,
  61796530265132, 53034729344032, 53034729344028, 53035130424336, 53000904903692, 61832302953480, 8333, 57432776116232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_124 : checkCert 16 6 [(1, 10), (14, 5), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c6_8_124 = true := rfl

private def c6_8_143 : Cert :=
  decode [57416133395508, 53017617112112, 61762170523692, 61744990655528, 61710698028068, 61711098321944, 66142969798676, 61711097797648, 57416131545140, 61797000037424,
  53034729606184, 53034729606176, 53034729606172, 66177799030804, 53000904903692, 61831363445768, 8333, 57432776116232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_143 : checkCert 16 6 [(1, 11), (14, 4), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c6_8_143 = true := rfl

private def c6_8_162 : Cert :=
  decode [57415663623220, 53293572971632, 61762170526764, 61744990657576, 61710698028068, 61711098321944, 61987053919316, 48636683096080, 53725693599948, 57708730419272, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_162 : checkCert 16 6 [(1, 12), (14, 3), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c6_8_162 = true := rfl

private def c6_8_173 : Cert :=
  decode [61796998186036, 61779818316848, 61762638447660, 61744990655528, 61710698028068, 61711098321944, 66142969795604, 48636683100176, 53034729606156, 61831229752328, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_173 : checkCert 16 6 [(1, 13), (14, 2), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c6_8_173 = true := rfl

private def c6_8_184 : Cert :=
  decode [61987054804032]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8_184 : checkCert 16 6 [(1, 14), (14, 1), (8, 0), (7, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c6_8_184 = true := rfl

private def c6_8 : Cert :=
  .C 1 (.cons 1 c6_8_1 (.cons 2 c6_8_2 (.cons 3 c6_8_21 (.cons 4 c6_8_48 (.cons 5 c6_8_67 (.cons 7 c6_8_102 (.cons 8 c6_8_113 (.cons 10 c6_8_124 (.cons 11 c6_8_143 (.cons 12 c6_8_162
  (.cons 13 c6_8_173 (.cons 14 c6_8_184 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_8 : checkCert 16 6 [(8, 0), (7, 15), (0, 6), (15, 9)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] c6_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_8_1 (checkedCCons h6_8_2 (checkedCCons h6_8_21 (checkedCCons h6_8_48 (checkedCCons h6_8_67 (checkedCCons h6_8_102 (checkedCCons h6_8_113 (checkedCCons h6_8_124
  (checkedCCons h6_8_143 (checkedCCons h6_8_162 (checkedCCons h6_8_173 (checkedCCons h6_8_184 (by rfl)))))))))))))

private def c6_9_1 : Cert :=
  decode [61831294485504]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_1 : checkCert 16 6 [(1, 1), (14, 14), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c6_9_1 = true := rfl

private def c6_9_2 : Cert :=
  decode [61831296861236, 61831296861232, 61831296861228, 61831296861224, 61831296861216, 61831296861212, 61831225295892, 61831296861200, 61831225295884, 8369, 48534140753964,
  39755227599912, 39840657185824, 61830887644188, 61831021859860, 61762637931536, 61779819906060, 61796999775240, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_2 : checkCert 16 6 [(1, 2), (14, 13), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c6_9_2 = true := rfl

private def c6_9_21 : Cert :=
  decode [61830755255344, 61831361594412, 61831361594408, 57329764304928, 61831361594396, 61831361594388, 61831091340304, 61831158449164, 8374, 61831361594416, 61830752904236,
  61831361594420, 39755093645356, 39755093645352, 39755227338784, 39755227338780, 61831223190548, 61831223190544, 61797000037384, 8361, 61830753690656, 61830753952796,
  61831021863956, 61762637931536, 61779817792524, 57416131027976, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_21 : checkCert 16 6 [(1, 3), (14, 12), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c6_9_21 = true := rfl

private def c6_9_48 : Cert :=
  decode [57330233776180, 52932187265072, 48534140753964, 66212230071348, 57330166695984, 39755093645352, 39755227338784, 61830755263516, 61831223190548, 66212091955212,
  66212230087688, 8361, 39840657184800, 39840590075932, 61831021859860, 61762637926416, 53018084510732, 57416131020808, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_48 : checkCert 16 6 [(1, 4), (14, 11), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c6_9_48 = true := rfl

private def c6_9_67 : Cert :=
  decode [66487574881396, 66212230071348, 53000504396848, 53035130947628, 52932053355552, 66212230071324, 52932053355536, 66212091675660, 66194979439624, 8369, 57364191119412,
  48602457839664, 48534006796332, 48534140491808, 66211621905436, 66212089832464, 57433243788300, 66195050218504, 8365, 66212230071348, 57329898492976, 66194710726700,
  39755227337760, 39755227600924, 39755227600912, 39755227600908, 66194979439624, 8361, 66211620332576, 66211754286108, 66211888501780, 48637150760976, 53035197271052,
  57433243781128, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_67 : checkCert 16 6 [(1, 5), (14, 10), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c6_9_67 = true := rfl

private def c6_9_102 : Cert :=
  decode [57330233772084, 52932187265072, 48534140751916, 39755227599912, 39840657184800, 66211754286108, 66143437460500, 48637150760976, 53035197271052, 57433243781128, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_102 : checkCert 16 6 [(1, 7), (14, 8), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c6_9_102 = true := rfl

private def c6_9_113 : Cert :=
  decode [57330233776180, 52932187265072, 48534140751916, 39755227599912, 39841058266144, 39841058002972, 66142902690836, 39841057216528, 53034662503436, 57432709014536, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_113 : checkCert 16 6 [(1, 8), (14, 7), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c6_9_113 = true := rfl

private def c6_9_124 : Cert :=
  decode [57330166929460, 52932120418352, 48534073907244, 40031116613736, 39823945504800, 39823945242652, 66142902686740, 48636615987216, 53034662497292, 66212096132144,
  66196122895404, 57432709302312, 57432707172384, 57432707434524, 57432975345684, 66196122895376, 66212096394252, 8330, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_124 : checkCert 16 6 [(1, 10), (14, 5), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 4, 7, 8, 11, 12, 13, 14] c6_9_124 = true := rfl

private def c6_9_143 : Cert :=
  decode [57415730726964, 53017684219952, 61762237632556, 61727945004072, 61728278714400, 61728278452252, 66142902690836, 61728277665808, 53034662503436, 61831157924912,
  61831229752364, 61831229752360, 61831229752352, 61831229752348, 61831363429396, 61831229752336, 61831229752332, 8330, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_143 : checkCert 16 6 [(1, 11), (14, 4), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] c6_9_143 = true := rfl

private def c6_9_162 : Cert :=
  decode [57415730731060, 61779417252912, 61762237634604, 61727945005096, 61728278714400, 61728278452252, 62004233787476, 61728277665808, 53034662808588, 62004233001032, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_162 : checkCert 16 6 [(1, 12), (14, 3), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 2, 4, 5, 7, 8, 10, 11, 13, 14] c6_9_162 = true := rfl

private def c6_9_173 : Cert :=
  decode [61796597367860, 61779417503792, 61762237629484, 61727945004072, 61728278714400, 61728278452252, 61796597367856, 61797000037420, 61728280560680, 61728280560672,
  61728280560668, 61728280560660, 61728280560656, 61728280036364, 8341, 61796597367856, 61797000037420, 61728280560680, 61728280560672, 61728280560668, 61728280560660,
  61728280560656, 61728280036364, 8337, 53034662497292, 61728280036360, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_173 : checkCert 16 6 [(1, 13), (14, 2), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [1, 3, 4, 5, 7, 8, 10, 11, 12, 14] c6_9_173 = true := rfl

private def c6_9_200 : Cert :=
  decode [62004190271552]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9_200 : checkCert 16 6 [(1, 14), (14, 1), (9, 0), (6, 15), (0, 6), (15, 9)] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] [2, 3, 4, 5, 7, 8, 10, 11, 12, 13] c6_9_200 = true := rfl

private def c6_9 : Cert :=
  .C 1 (.cons 1 c6_9_1 (.cons 2 c6_9_2 (.cons 3 c6_9_21 (.cons 4 c6_9_48 (.cons 5 c6_9_67 (.cons 7 c6_9_102 (.cons 8 c6_9_113 (.cons 10 c6_9_124 (.cons 11 c6_9_143 (.cons 12 c6_9_162
  (.cons 13 c6_9_173 (.cons 14 c6_9_200 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h6_9 : checkCert 16 6 [(9, 0), (6, 15), (0, 6), (15, 9)] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14] c6_9 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h6_9_1 (checkedCCons h6_9_2 (checkedCCons h6_9_21 (checkedCCons h6_9_48 (checkedCCons h6_9_67 (checkedCCons h6_9_102 (checkedCCons h6_9_113 (checkedCCons h6_9_124
  (checkedCCons h6_9_143 (checkedCCons h6_9_162 (checkedCCons h6_9_173 (checkedCCons h6_9_200 (by rfl)))))))))))))

private def c7_7_1 : Cert :=
  decode [61830889751552]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_1 : checkCert 16 7 [(1, 1), (14, 14), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] c7_7_1 = true := rfl

private def c7_7_2 : Cert :=
  decode [61830890013748, 61830889751600, 61830890013740, 61830889751592, 61830889751588, 61830889751576, 61830890013716, 61762638447632, 61779818316812, 61796998185992, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_2 : checkCert 16 7 [(1, 2), (14, 13), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c7_7_2 = true := rfl

private def c7_7_13 : Cert :=
  decode [61987053132916, 61711104345140, 53035132258348, 66177732216872, 53034729344036, 61797003969560, 61797003969556, 61797003969552, 61796530275336, 8369, 48636683096108,
  61987053919336, 57329696933940, 57330233778220, 39840992731176, 61830755261476, 61830889481240, 61831223188500, 61831225051152, 61796530013192, 8357, 61710698038324,
  57432709013548, 66194442297384, 61830956588068, 61710966473752, 61796530275348, 61831225051152, 61796528686088, 8345, 61831022384148, 61762638450704, 61779818318860,
  57416131545096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_13 : checkCert 16 7 [(1, 3), (14, 12), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c7_7_13 = true := rfl

private def c7_7_48 : Cert :=
  decode [61831363445808, 61831363445804, 61831363445800, 61831363445796, 61831363445784, 61831363445780, 61831091340304, 61831158449164, 8374, 61987053395056, 61831363429428,
  61831363445808, 48637083914280, 48636682833956, 61830889483288, 61830889483284, 61831225558028, 57416133395464, 8365, 61831363429428, 57432977442864, 44239037404200,
  44238636323876, 44238636586008, 61831225558036, 61831225558028, 57416133395464, 8361, 57432908503092, 57432775886896, 66194509404200, 66125789665316, 66125789927448,
  66125789927444, 66125789927436, 57416132871176, 8357, 61830888429592, 61831022384148, 61762638450704, 53018085035020, 57416133395464, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_48 : checkCert 16 7 [(1, 4), (14, 11), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c7_7_48 = true := rfl

private def c7_7_91 : Cert :=
  decode [57432776116276, 66212230349876, 53000904903728, 53035132258348, 53034729344036, 61830889484312, 61831223717904, 66212092199948, 66194979439624, 8369, 48636683096108,
  44238636586024, 66125789927460, 61830888429592, 61831022384148, 48620038524944, 53018085035020, 57416131545096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_91 : checkCert 16 7 [(1, 5), (14, 10), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c7_7_91 = true := rfl

private def c7_7_110 : Cert :=
  decode [35718966041716, 66212230349876, 66212230087728, 66212229809196, 66212229809192, 66212229809172, 66212230071312, 66212230087692, 66195050480648, 8369, 57364593510452,
  57364591675440, 48602858393644, 48637083914280, 48636683096084, 48636683096080, 48636683096076, 66230349743112, 8365, 35718966828136, 66212091937844, 57433244043312,
  57432908503084, 66194509404200, 66125789927444, 66125789927440, 66125789927436, 66194916262920, 8357, 66212230071348, 57433244043312, 57432776123436, 66194509407272,
  66091897857044, 66194977855504, 57433244571660, 66195050218504, 8345, 44394870234196, 48792916745296, 66177799570484, 66212230087728, 57433243000876, 53035199110184,
  66177799030804, 66212230071312, 66212230087692, 66194845221896, 8333, 57433246155784, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_110 : checkCert 16 7 [(1, 6), (14, 9), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c7_7_110 = true := rfl

private def c7_7_161 : Cert :=
  decode [57433244043316, 53035197533232, 48637151023148, 44239104513064, 66211821656100, 57433244043316, 57433244043312, 66212090349612, 66108744276008, 66109012711444,
  66194575202320, 57432841918476, 57432841914376, 8345, 31303807557716, 48636750204980, 57433244043312, 48636750204972, 48636750204968, 48636749942804, 48637084176400,
  57432843227148, 57364591937544, 8337, 53035199110196, 57416130240560, 57416130240556, 53035199110184, 53035132263444, 53035130686480, 53000905165836, 57381771806728, 8333,
  57589009767496, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_161 : checkCert 16 7 [(1, 9), (14, 6), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c7_7_161 = true := rfl

private def c7_7_196 : Cert :=
  decode [57416131282996, 53018084772912, 48620038262828, 61745458320424, 61830955014180, 66108744275992, 66143036904468, 57433246155828, 57416131292208, 66212092199980,
  48637152599076, 48636749942808, 48637084176400, 48602860231692, 66212230087688, 8337, 53034796715020, 57432843225096, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_196 : checkCert 16 7 [(1, 10), (14, 5), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c7_7_196 = true := rfl

private def c7_7_215 : Cert :=
  decode [57416133395508, 53018084772912, 61762638188588, 61745458320424, 61830955014180, 57416133395508, 61831225558064, 61831223189544, 61831223189540, 66108744013848,
  66126192581652, 57432841918476, 61831363445768, 8345, 61969874051156, 57416133395508, 61831225558064, 61831223454760, 61830822374436, 48636749942808, 48636749942804,
  61830822392844, 61831363445768, 8337, 61969873526860, 57864964136072, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_215 : checkCert 16 7 [(1, 11), (14, 4), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c7_7_215 = true := rfl

private def c7_7_242 : Cert :=
  decode [57416131282996, 61779820168240, 61762638188588, 61745458320424, 61969474019428, 61797000037428, 61831225558060, 61831225558056, 61831225558052, 61831361856536,
  61831361856532, 61831361856528, 57432841914376, 8345, 61797000037428, 61831225558060, 61831225558056, 61830822373412, 66143036642328, 44394869972052, 44394736278608,
  61831361856520, 8341, 48636750204944, 61797000037428, 61831225558060, 61831225558056, 61831225558052, 53034796452888, 66177732216852, 61831363445776, 61831363707912, 8333,
  61969873264712, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_242 : checkCert 16 7 [(1, 12), (14, 3), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c7_7_242 = true := rfl

private def c7_7_277 : Cert :=
  decode [61796997923892, 61779283297328, 61762640299052, 61830822904872, 61830955014180, 61830822904856, 61830822904852, 61797000037424, 61831363707948, 61831225558056,
  61831363707940, 61831363707928, 61831363707924, 61831363707920, 61831363445772, 8337, 53034796715020, 61831363707912, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_277 : checkCert 16 7 [(1, 13), (14, 2), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c7_7_277 = true := rfl

private def c7_7_296 : Cert :=
  decode [61830822904832]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7_296 : checkCert 16 7 [(1, 14), (14, 1), (7, 0), (8, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] c7_7_296 = true := rfl

private def c7_7 : Cert :=
  .C 1 (.cons 1 c7_7_1 (.cons 2 c7_7_2 (.cons 3 c7_7_13 (.cons 4 c7_7_48 (.cons 5 c7_7_91 (.cons 6 c7_7_110 (.cons 9 c7_7_161 (.cons 10 c7_7_196 (.cons 11 c7_7_215 (.cons 12 c7_7_242
  (.cons 13 c7_7_277 (.cons 14 c7_7_296 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_7 : checkCert 16 7 [(7, 0), (8, 15), (0, 7), (15, 8)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] c7_7 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h7_7_1 (checkedCCons h7_7_2 (checkedCCons h7_7_13 (checkedCCons h7_7_48 (checkedCCons h7_7_91 (checkedCCons h7_7_110 (checkedCCons h7_7_161 (checkedCCons h7_7_196
  (checkedCCons h7_7_215 (checkedCCons h7_7_242 (checkedCCons h7_7_277 (checkedCCons h7_7_296 (by rfl)))))))))))))

private def c7_8_1 : Cert :=
  decode [61831296861184]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_1 : checkCert 16 7 [(1, 1), (14, 14), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] c7_8_1 = true := rfl

private def c7_8_2 : Cert :=
  decode [61830822904884, 61830822904880, 48516960885804, 61830822904872, 61830822904868, 61830955014168, 61830822904852, 61762640299024, 61779818054668, 61797000037384, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_2 : checkCert 16 7 [(1, 2), (14, 13), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c7_8_2 = true := rfl

private def c7_8_13 : Cert :=
  decode [61969873264756, 53190963547248, 48636750204972, 61969874051176, 61830820536356, 61830955016216, 61831022122004, 61762638188560, 61779818056716, 57416131282952, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_13 : checkCert 16 7 [(1, 3), (14, 12), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c7_8_13 = true := rfl

private def c7_8_24 : Cert :=
  decode [61830819487796, 61969873526896, 61831363429428, 61831363445808, 48636749942824, 48636749942820, 48636750204952, 61831225558036, 61831225558028, 57416133395464, 8365,
  61831363429428, 57432975870000, 44238703432744, 61831362118692, 61831362118680, 61830822371348, 61831225558028, 57416133395464, 8361, 61830820536356, 61830955014168,
  61831022122004, 61762638188560, 53018084772876, 57416133395464, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_24 : checkCert 16 7 [(1, 4), (14, 11), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c7_8_24 = true := rfl

private def c7_8_51 : Cert :=
  decode [57432843225140, 53034796715056, 66212230349876, 48602390731824, 48602858655788, 48636749942820, 48516960885784, 48516960885776, 48516960885772, 66194979439624, 8365,
  44238703694888, 66108744276004, 61830955014168, 61831022122004, 48620038262800, 53018084772876, 57416131282952, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_51 : checkCert 16 7 [(1, 5), (14, 10), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c7_8_51 = true := rfl

private def c7_8_70 : Cert :=
  decode [31320919531636, 52915007396912, 48516960885804, 44118914374696, 35340001221668, 66211821656088, 66143437722644, 48637151023120, 53035197533196, 57433246155784, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_70 : checkCert 16 7 [(1, 6), (14, 9), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c7_8_70 = true := rfl

private def c7_8_81 : Cert :=
  decode [57312987061300, 52914940550192, 48516894039084, 44118847527976, 35615890234468, 35425898470424, 44238636589076, 35425897946128, 53034729611276, 57432776122376, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_81 : checkCert 16 7 [(1, 9), (14, 6), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 5, 10, 11, 12, 13, 14] c7_8_81 = true := rfl

private def c7_8_92 : Cert :=
  decode [57416131545140, 53018085035056, 48620038524972, 61745458582568, 61830888429604, 66125789927448, 66142969795604, 48636683096080, 57433246155828, 66212092199984,
  66212092199980, 61711097535524, 53034729344024, 53035132258320, 53000904903692, 66212230087688, 8333, 57432776116232, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_92 : checkCert 16 7 [(1, 10), (14, 5), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 4, 6, 9, 11, 12, 13, 14] c7_8_92 = true := rfl

private def c7_8_111 : Cert :=
  decode [57416133395508, 53018085035056, 61762638450732, 61745458582568, 61830888429604, 61711098321944, 44238636589076, 61711097797648, 61987053395020, 61711097273352, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_111 : checkCert 16 7 [(1, 11), (14, 4), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 3, 5, 6, 9, 10, 12, 13, 14] c7_8_111 = true := rfl

private def c7_8_122 : Cert :=
  decode [57416131545140, 61779820168240, 61762638450732, 61745458582568, 61710698028068, 61711098321944, 61796998186036, 61831225558060, 61831223706664, 61830889473060,
  61830890013720, 61830890013716, 61830890013712, 61831363445768, 8341, 48636683096080, 53310683925580, 57432776122376, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_122 : checkCert 16 7 [(1, 12), (14, 3), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 2, 4, 5, 6, 9, 10, 11, 13, 14] c7_8_122 = true := rfl

private def c7_8_141 : Cert :=
  decode [61796998186036, 61779350406192, 61762638447660, 61830890013736, 61830890013732, 61711098321944, 61830890013716, 61830890013712, 53034729606156, 61830890013704, 10306]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_141 : checkCert 16 7 [(1, 13), (14, 2), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [1, 3, 4, 5, 6, 9, 10, 11, 12, 14] c7_8_141 = true := rfl

private def c7_8_152 : Cert :=
  decode [61830890013696]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8_152 : checkCert 16 7 [(1, 14), (14, 1), (8, 0), (7, 15), (0, 7), (15, 8)] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] [2, 3, 4, 5, 6, 9, 10, 11, 12, 13] c7_8_152 = true := rfl

private def c7_8 : Cert :=
  .C 1 (.cons 1 c7_8_1 (.cons 2 c7_8_2 (.cons 3 c7_8_13 (.cons 4 c7_8_24 (.cons 5 c7_8_51 (.cons 6 c7_8_70 (.cons 9 c7_8_81 (.cons 10 c7_8_92 (.cons 11 c7_8_111 (.cons 12 c7_8_122
  (.cons 13 c7_8_141 (.cons 14 c7_8_152 .nil))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem h7_8 : checkCert 16 7 [(8, 0), (7, 15), (0, 7), (15, 8)] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14] c7_8 = true := by
  apply checkedC (by rfl)
  exact (checkedCCons h7_8_1 (checkedCCons h7_8_2 (checkedCCons h7_8_13 (checkedCCons h7_8_24 (checkedCCons h7_8_51 (checkedCCons h7_8_70 (checkedCCons h7_8_81 (checkedCCons h7_8_92
  (checkedCCons h7_8_111 (checkedCCons h7_8_122 (checkedCCons h7_8_141 (checkedCCons h7_8_152 (by rfl)))))))))))))

private lemma solve_v0_inv0 (a z : Nat) (hz : z < 16) (cert : Cert)
    (check : checkCert 16 a [(z, 0), (15-z, 15), (0, a), (15, 15-a)]
      (((List.range 16).filter (fun x => x != 0 && x != 15)).filter (fun x => x != z && x != 15-z))
      (((List.range 16).filter (fun x => x != a && x != 15-a)).filter (fun x => x != 0 && x != 15))
      cert = true)
    (σ : Equiv.Perm (Fin 16)) (hsym : CentralSym 16 σ)
    (h0 : (σ 0).val = a) (hzero : (σ⁻¹ 0).val = z)
    (hd4 : a ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 15-a) : HasGoodSwap 16 σ := by
  have hpre : σ⁻¹ 0 = ⟨z, hz⟩ := Fin.ext hzero
  have hσz : (σ ⟨z,hz⟩).val = 0 := by
    rw [← hpre]
    simp
  exact checkCert_sound 16 a ⟨8,rfl⟩ σ hsym (by omega) hd4 _ _ _ cert
    (matches_step hsym (matches_init (by omega) hsym h0) hz hσz) check

private lemma solve_a1 (σ : Equiv.Perm (Fin 16)) (hsym : CentralSym 16 σ)
    (h0 : (σ 0).val = 1) (hd4 : 1 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 14) : HasGoodSwap 16 σ := by
  have hcases : (σ⁻¹ 0).val = 1 ∨ (σ⁻¹ 0).val = 2 ∨ (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 ∨ (σ⁻¹ 0).val = 14 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 1 1 (by decide) c1_1 h1_1 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 2 (by decide) c1_2 h1_2 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 3 (by decide) c1_3 h1_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 4 (by decide) c1_4 h1_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 5 (by decide) c1_5 h1_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 6 (by decide) c1_6 h1_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 7 (by decide) c1_7 h1_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 8 (by decide) c1_8 h1_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 9 (by decide) c1_9 h1_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 10 (by decide) c1_10 h1_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 11 (by decide) c1_11 h1_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 12 (by decide) c1_12 h1_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 13 (by decide) c1_13 h1_13 σ hsym h0 hz hd4
  · exact solve_v0_inv0 1 14 (by decide) c1_14 h1_14 σ hsym h0 hz hd4

private lemma solve_a2 (σ : Equiv.Perm (Fin 16)) (hsym : CentralSym 16 σ)
    (h0 : (σ 0).val = 2) (hd4 : 2 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 13) : HasGoodSwap 16 σ := by
  have hcases : (σ⁻¹ 0).val = 2 ∨ (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 ∨ (σ⁻¹ 0).val = 13 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 2 2 (by decide) c2_2 h2_2 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 3 (by decide) c2_3 h2_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 4 (by decide) c2_4 h2_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 5 (by decide) c2_5 h2_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 6 (by decide) c2_6 h2_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 7 (by decide) c2_7 h2_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 8 (by decide) c2_8 h2_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 9 (by decide) c2_9 h2_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 10 (by decide) c2_10 h2_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 11 (by decide) c2_11 h2_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 12 (by decide) c2_12 h2_12 σ hsym h0 hz hd4
  · exact solve_v0_inv0 2 13 (by decide) c2_13 h2_13 σ hsym h0 hz hd4

private lemma solve_a3 (σ : Equiv.Perm (Fin 16)) (hsym : CentralSym 16 σ)
    (h0 : (σ 0).val = 3) (hd4 : 3 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 12) : HasGoodSwap 16 σ := by
  have hcases : (σ⁻¹ 0).val = 3 ∨ (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 ∨ (σ⁻¹ 0).val = 12 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 3 3 (by decide) c3_3 h3_3 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 4 (by decide) c3_4 h3_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 5 (by decide) c3_5 h3_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 6 (by decide) c3_6 h3_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 7 (by decide) c3_7 h3_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 8 (by decide) c3_8 h3_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 9 (by decide) c3_9 h3_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 10 (by decide) c3_10 h3_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 11 (by decide) c3_11 h3_11 σ hsym h0 hz hd4
  · exact solve_v0_inv0 3 12 (by decide) c3_12 h3_12 σ hsym h0 hz hd4

private lemma solve_a4 (σ : Equiv.Perm (Fin 16)) (hsym : CentralSym 16 σ)
    (h0 : (σ 0).val = 4) (hd4 : 4 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 11) : HasGoodSwap 16 σ := by
  have hcases : (σ⁻¹ 0).val = 4 ∨ (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 ∨ (σ⁻¹ 0).val = 11 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 4 4 (by decide) c4_4 h4_4 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 5 (by decide) c4_5 h4_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 6 (by decide) c4_6 h4_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 7 (by decide) c4_7 h4_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 8 (by decide) c4_8 h4_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 9 (by decide) c4_9 h4_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 10 (by decide) c4_10 h4_10 σ hsym h0 hz hd4
  · exact solve_v0_inv0 4 11 (by decide) c4_11 h4_11 σ hsym h0 hz hd4

private lemma solve_a5 (σ : Equiv.Perm (Fin 16)) (hsym : CentralSym 16 σ)
    (h0 : (σ 0).val = 5) (hd4 : 5 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 10) : HasGoodSwap 16 σ := by
  have hcases : (σ⁻¹ 0).val = 5 ∨ (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 ∨ (σ⁻¹ 0).val = 10 := by omega
  rcases hcases with hz | hz | hz | hz | hz | hz
  · exact solve_v0_inv0 5 5 (by decide) c5_5 h5_5 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 6 (by decide) c5_6 h5_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 7 (by decide) c5_7 h5_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 8 (by decide) c5_8 h5_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 9 (by decide) c5_9 h5_9 σ hsym h0 hz hd4
  · exact solve_v0_inv0 5 10 (by decide) c5_10 h5_10 σ hsym h0 hz hd4

private lemma solve_a6 (σ : Equiv.Perm (Fin 16)) (hsym : CentralSym 16 σ)
    (h0 : (σ 0).val = 6) (hd4 : 6 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 9) : HasGoodSwap 16 σ := by
  have hcases : (σ⁻¹ 0).val = 6 ∨ (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 ∨ (σ⁻¹ 0).val = 9 := by omega
  rcases hcases with hz | hz | hz | hz
  · exact solve_v0_inv0 6 6 (by decide) c6_6 h6_6 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 7 (by decide) c6_7 h6_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 8 (by decide) c6_8 h6_8 σ hsym h0 hz hd4
  · exact solve_v0_inv0 6 9 (by decide) c6_9 h6_9 σ hsym h0 hz hd4

private lemma solve_a7 (σ : Equiv.Perm (Fin 16)) (hsym : CentralSym 16 σ)
    (h0 : (σ 0).val = 7) (hd4 : 7 ≤ (σ⁻¹ 0).val ∧ (σ⁻¹ 0).val ≤ 8) : HasGoodSwap 16 σ := by
  have hcases : (σ⁻¹ 0).val = 7 ∨ (σ⁻¹ 0).val = 8 := by omega
  rcases hcases with hz | hz
  · exact solve_v0_inv0 7 7 (by decide) c7_7 h7_7 σ hsym h0 hz hd4
  · exact solve_v0_inv0 7 8 (by decide) c7_8 h7_8 σ hsym h0 hz hd4

private lemma solve_16 (σ : Equiv.Perm (Fin 16))
    (hsym : Fin.revPerm * σ * Fin.revPerm = σ) : HasGoodSwap 16 σ := by
  apply wlog_d4 (by omega) ⟨8, rfl⟩ σ hsym
  intro τ ht hlt hd1 hd2
  change (τ 0).val < 8 at hlt
  change (τ 0).val ≤ (τ⁻¹ 0).val at hd1
  change (τ⁻¹ 0).val ≤ 15 - (τ 0).val at hd2
  have hcases : (τ 0).val = 0 ∨ (τ 0).val = 1 ∨ (τ 0).val = 2 ∨ (τ 0).val = 3 ∨ (τ 0).val = 4 ∨ (τ 0).val = 5 ∨ (τ 0).val = 6 ∨ (τ 0).val = 7 := by omega
  rcases hcases with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · exact solve_v0 16 0 ⟨8,rfl⟩ (by omega) c0_0 h0_0 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a1 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a2 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a3 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a4 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a5 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a6 τ ht h0 ⟨by omega, by omega⟩
  · exact solve_a7 τ ht h0 ⟨by omega, by omega⟩

end Swap16

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro n heven h16 h17 σ hsym
  obtain ⟨m, rfl⟩ := heven
  have hm : m = 8 := by omega
  subst m
  exact Swap16.solve_16 σ hsym
