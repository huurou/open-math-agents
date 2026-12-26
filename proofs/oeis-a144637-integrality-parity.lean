import OMAStatements.S_oeis_a144637_integrality_parity
import Mathlib

namespace OMA.OEISA144637INTEGRALITYPARITY

open OMA.S_oeis_a144637_integrality_parity

open OMA.S_oeis_a144637_integrality_parity

open PowerSeries

noncomputable def Phi {R : Type} [CommRing R] (B : PowerSeries R) : PowerSeries R :=
  X ^ 2 - 6 * X * B - 3 * B ^ 2 - 36 * B ^ 3

theorem phi_const {R : Type} [CommRing R] (B : PowerSeries R) (hB : constantCoeff B = 0) :
    constantCoeff (Phi B) = 0 := by
  simp [Phi, hB]

theorem phi_sub {R : Type} [CommRing R] (B B' : PowerSeries R) :
    Phi B - Phi B' = (B - B') * (X * (-6) - 3 * (B + B') - 36 * (B ^ 2 + B * B' + B' ^ 2)) := by
  unfold Phi; ring

theorem phi_dvd {R : Type} [CommRing R] (B B' : PowerSeries R) (hB : constantCoeff B = 0)
    (hB' : constantCoeff B' = 0) (k : ℕ) (h : X ^ k ∣ B - B') : X ^ (k + 1) ∣ Phi B - Phi B' := by
  rw [phi_sub, pow_succ]
  refine mul_dvd_mul h ?_
  rw [X_dvd_iff]
  simp [hB, hB']

noncomputable def itr (R : Type) [CommRing R] : ℕ → PowerSeries R
  | 0 => 0
  | k + 1 => Phi (itr R k)

theorem itr_const (R : Type) [CommRing R] (k : ℕ) : constantCoeff (itr R k) = 0 := by
  induction k with
  | zero => simp [itr]
  | succ k ih => exact phi_const _ ih

theorem itr_step (R : Type) [CommRing R] (k : ℕ) :
    (X : PowerSeries R) ^ k ∣ itr R (k + 1) - itr R k := by
  induction k with
  | zero => simp
  | succ k ih => exact phi_dvd _ _ (itr_const R (k + 1)) (itr_const R k) k ih

theorem itr_far (R : Type) [CommRing R] (k j : ℕ) :
    (X : PowerSeries R) ^ k ∣ itr R (k + j) - itr R k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (X : PowerSeries R) ^ k ∣ itr R (k + j + 1) - itr R (k + j) :=
      dvd_trans (pow_dvd_pow (X : PowerSeries R) (Nat.le_add_right k j)) (itr_step R (k + j))
    have h2 := dvd_add h1 ih
    have e : itr R (k + (j + 1)) - itr R k
        = (itr R (k + j + 1) - itr R (k + j)) + (itr R (k + j) - itr R k) := by
      rw [← Nat.add_assoc]; ring
    rw [e]; exact h2

noncomputable def fx (R : Type) [CommRing R] : PowerSeries R :=
  PowerSeries.mk (fun n => coeff n (itr R (n + 1)))

theorem fx_dvd (R : Type) [CommRing R] (k : ℕ) : (X : PowerSeries R) ^ k ∣ fx R - itr R k := by
  rw [X_pow_dvd_iff]
  intro m hm
  obtain ⟨j, rfl⟩ : ∃ j, k = m + 1 + j := ⟨k - (m + 1), by omega⟩
  have h := (X_pow_dvd_iff.mp (itr_far R (m + 1) j)) m (Nat.lt_succ_self m)
  rw [map_sub] at h
  rw [map_sub, fx, coeff_mk]
  linear_combination -h

theorem fx_const (R : Type) [CommRing R] : constantCoeff (fx R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, fx, coeff_mk, coeff_zero_eq_constantCoeff_apply]
  exact itr_const R 1

theorem zero_of_dvd {R : Type} [CommRing R] (D : PowerSeries R)
    (h : ∀ k : ℕ, (X : PowerSeries R) ^ k ∣ D) : D = 0 := by
  ext m
  have := (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)
  simpa using this

theorem fx_eq (R : Type) [CommRing R] : Phi (fx R) = fx R := by
  apply sub_eq_zero.mp
  apply zero_of_dvd
  intro k
  have h1 : (X : PowerSeries R) ^ k ∣ Phi (fx R) - Phi (itr R k) :=
    dvd_trans (pow_dvd_pow (X : PowerSeries R) (Nat.le_succ k))
      (phi_dvd _ _ (fx_const R) (itr_const R k) k (fx_dvd R k))
  have h2 : (X : PowerSeries R) ^ k ∣ Phi (itr R k) - fx R := by
    have h3 := dvd_trans (pow_dvd_pow (X : PowerSeries R) (Nat.le_succ k)) (fx_dvd R (k + 1))
    have e : Phi (itr R k) - fx R = -(fx R - itr R (k + 1)) := by
      show Phi (itr R k) - fx R = -(fx R - Phi (itr R k))
      ring
    rw [e]; exact (dvd_neg).mpr h3
  have e : Phi (fx R) - fx R = (Phi (fx R) - Phi (itr R k)) + (Phi (itr R k) - fx R) := by ring
  rw [e]; exact dvd_add h1 h2

theorem phi_unique {R : Type} [CommRing R] (B B' : PowerSeries R) (hB : constantCoeff B = 0)
    (hB' : constantCoeff B' = 0) (h : Phi B = B) (h' : Phi B' = B') : B = B' := by
  apply sub_eq_zero.mp
  apply zero_of_dvd
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 := phi_dvd B B' hB hB' k ih
    rwa [h, h'] at h3

theorem phi_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (B : PowerSeries R) :
    PowerSeries.map f (Phi B) = Phi (PowerSeries.map f B) := by
  have h6 : PowerSeries.map f (6 : PowerSeries R) = 6 := map_ofNat _ 6
  have h3 : PowerSeries.map f (3 : PowerSeries R) = 3 := map_ofNat _ 3
  have h36 : PowerSeries.map f (36 : PowerSeries R) = 36 := map_ofNat _ 36
  simp [Phi, h6, h3, h36]

theorem alg1 {S : Type} [CommRing S] (x u c d : S) (hc : c * 18 = 1) (hd : d * 324 = 1)
    (E : 2 * u ^ 3 + 3 * u ^ 2 + 18 * (1 + 6 * x) * u = 9 * (6 * x) ^ 2) :
    x ^ 2 - 6 * x * (c * u) - 3 * (c * u) ^ 2 - 36 * (c * u) ^ 3 = c * u := by
  have hu : u = 18 * (c * u) := by linear_combination (-u) * hc
  obtain ⟨y, hy⟩ : ∃ y, y = c * u := ⟨_, rfl⟩
  rw [← hy] at hu ⊢
  subst hu
  linear_combination (-d) * E + (-(x ^ 2 - 6 * x * y - 3 * y ^ 2 - 36 * y ^ 3 - y)) * hd

theorem alg2 {S : Type} [CommRing S] (x v e : S) (he : e * 6 = 1)
    (E : (e * x) ^ 2 - 6 * (e * x) * v - 3 * v ^ 2 - 36 * v ^ 3 = v) :
    2 * (18 * v) ^ 3 + 3 * (18 * v) ^ 2 + 18 * (1 + x) * (18 * v) = 9 * x ^ 2 := by
  linear_combination (-324) * E + (-324 * x * v + 9 * x ^ 2 * (6 * e + 1)) * he

theorem c18 : (PowerSeries.C (1 / 18 : ℚ)) * 18 = (1 : PowerSeries ℚ) := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) 18, ← map_mul]
  norm_num

theorem c324 : (PowerSeries.C (1 / 324 : ℚ)) * 324 = (1 : PowerSeries ℚ) := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) 324, ← map_mul]
  norm_num

theorem c6 : (PowerSeries.C (1 / 6 : ℚ)) * 6 = (1 : PowerSeries ℚ) := by
  rw [← map_ofNat (PowerSeries.C (R := ℚ)) 6, ← map_mul]
  norm_num

theorem ya_fix (A : PowerSeries ℚ)
    (hA : 2 * A ^ 3 + 3 * A ^ 2 + 18 * (1 + X) * A = 9 * X ^ 2) :
    Phi (PowerSeries.C (1 / 18 : ℚ) * rescale (6 : ℚ) A)
      = PowerSeries.C (1 / 18 : ℚ) * rescale (6 : ℚ) A := by
  have E := congrArg (rescale (6 : ℚ)) hA
  simp only [map_add, map_mul, map_pow, map_ofNat, rescale_X, map_one] at E
  unfold Phi
  exact alg1 X (rescale (6 : ℚ) A) (PowerSeries.C (1 / 18 : ℚ)) (PowerSeries.C (1 / 324 : ℚ))
    c18 c324 E

theorem ya_const (A : PowerSeries ℚ) (h0 : constantCoeff A = 0) :
    constantCoeff (PowerSeries.C (1 / 18 : ℚ) * rescale (6 : ℚ) A) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, coeff_rescale,
    coeff_zero_eq_constantCoeff_apply, h0]
  simp

theorem sq_coeff (V : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (V * V) = if Even n then coeff (n / 2) V else 0 := by
  classical
  rw [coeff_mul]
  have hx : ∀ x : ZMod 2, x + x = 0 := by decide
  have hxx : ∀ x : ZMod 2, x * x = x := by decide
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    have hk : (k + k) / 2 = k := by omega
    rw [hk]
    have hmem : (k, k) ∈ Finset.HasAntidiagonal.antidiagonal (k + k) :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
    rw [← Finset.add_sum_erase _ _ hmem]
    have hz : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + k)).erase (k, k), coeff p.1 V * coeff p.2 V = 0 := by
      refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · intro p _
        show coeff p.1 V * coeff p.2 V + coeff p.2 V * coeff p.1 V = 0
        rw [mul_comm (coeff p.2 V)]; exact hx _
      · intro p hp _ hsw
        have h1 := (Finset.mem_erase.mp hp).1
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
        have h3 : p.2 = p.1 := congrArg Prod.fst hsw
        exact h1 (Prod.ext (by show p.1 = k; omega) (by show p.2 = k; omega))
      · intro p hp
        have h1 := (Finset.mem_erase.mp hp).1
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
        rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal]
        refine ⟨?_, ?_⟩
        · intro hsw
          have h3 : p.2 = k := congrArg Prod.fst hsw
          have h4 : p.1 = k := congrArg Prod.snd hsw
          exact h1 (Prod.ext h4 h3)
        · show p.2 + p.1 = k + k
          omega
      · intro p _; exact Prod.swap_swap p
    rw [hz, add_zero]
    exact hxx _
  · refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      show coeff p.1 V * coeff p.2 V + coeff p.2 V * coeff p.1 V = 0
      rw [mul_comm (coeff p.2 V)]; exact hx _
    · intro p hp _ hsw
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have h3 : p.2 = p.1 := congrArg Prod.fst hsw
      exact he ⟨p.1, by omega⟩
    · intro p hp
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      show p.2 + p.1 = n
      omega
    · intro p _; exact Prod.swap_swap p

theorem w_rec (W : PowerSeries (ZMod 2)) (hW : Phi W = W) (n : ℕ) :
    coeff n W = (if n = 2 then 1 else 0) + (if Even n then coeff (n / 2) W else 0) := by
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    have h : (2 : ZMod 2) = 0 := by decide
    rw [← map_ofNat (PowerSeries.C (R := ZMod 2)) 2, h, map_zero]
  have h3 : Phi W = X ^ 2 + W * W := by
    unfold Phi
    linear_combination (-(3 * X * W) - 2 * W ^ 2 - 18 * W ^ 3) * h2
  have hc := congrArg (coeff n) (h3.symm.trans hW)
  rw [map_add, coeff_X_pow, sq_coeff] at hc
  exact hc.symm

theorem w_par (W : PowerSeries (ZMod 2)) (hW : Phi W = W) (h0 : constantCoeff W = 0) :
    ∀ n : ℕ, coeff n W = 1 ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hr := w_rec W hW n
    by_cases hn0 : n = 0
    · subst hn0
      have c0 : coeff 0 W = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact h0
      rw [c0]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨k, _, hk2⟩
        have := Nat.two_pow_pos k
        omega
    by_cases hn2 : n = 2
    · subst hn2
      have h1 : coeff 1 W = 0 := by
        have := w_rec W hW 1
        simpa using this
      have h2 : coeff 2 W = 1 := by
        have := w_rec W hW 2
        simpa [h1] using this
      rw [h2]
      exact ⟨fun _ => ⟨1, le_refl 1, by norm_num⟩, fun _ => rfl⟩
    rw [if_neg hn2, zero_add] at hr
    by_cases he : Even n
    · rw [if_pos he] at hr
      obtain ⟨m, hm⟩ := he
      have hm2 : n / 2 = m := by omega
      rw [hm2] at hr
      rw [hr, ih m (by omega)]
      constructor
      · rintro ⟨k, hk, hk2⟩
        exact ⟨k + 1, by omega, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk, hk2⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ] at hk2
        refine ⟨j, ?_, by omega⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact absurd (by simpa using hk2) hn2
        · exact hj
    · rw [if_neg he] at hr
      rw [hr]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨k, hk, hk2⟩
        exfalso; apply he
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [pow_succ] at hk2
        exact ⟨2 ^ j, by omega⟩

theorem main' : 
    (∃ A : PowerSeries ℚ, IsEgf A) ∧
      ∀ A : PowerSeries ℚ, IsEgf A →
        ∀ n : ℕ, 1 ≤ n →
          ∃ z : ℤ, (6 : ℚ) ^ n * coeff n A / 18 = z ∧ (Odd z ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k)
    := by
  have hfixZ := fx_eq ℤ
  have hcZ := fx_const ℤ
  have hY : Phi (PowerSeries.map (Int.castRingHom ℚ) (fx ℤ))
      = PowerSeries.map (Int.castRingHom ℚ) (fx ℤ) := by
    rw [← phi_map, hfixZ]
  have hY0 : constantCoeff (PowerSeries.map (Int.castRingHom ℚ) (fx ℤ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hcZ,
      map_zero]
  have hW : Phi (PowerSeries.map (Int.castRingHom (ZMod 2)) (fx ℤ))
      = PowerSeries.map (Int.castRingHom (ZMod 2)) (fx ℤ) := by
    rw [← phi_map, hfixZ]
  have hW0 : constantCoeff (PowerSeries.map (Int.castRingHom (ZMod 2)) (fx ℤ)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hcZ,
      map_zero]
  constructor
  · refine ⟨18 * rescale (1 / 6 : ℚ) (PowerSeries.map (Int.castRingHom ℚ) (fx ℤ)), ?_⟩
    unfold IsEgf
    constructor
    · have h1 : constantCoeff (rescale (1 / 6 : ℚ) (PowerSeries.map (Int.castRingHom ℚ) (fx ℤ)))
          = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
          hY0, mul_zero]
      rw [map_mul, h1, mul_zero]
    · have E := congrArg (rescale (1 / 6 : ℚ)) hY
      unfold Phi at E
      simp only [map_sub, map_mul, map_pow, map_ofNat, rescale_X] at E
      exact alg2 X _ (PowerSeries.C (1 / 6 : ℚ)) c6 E
  · intro A hA n _
    obtain ⟨hA0, hAE⟩ := hA
    have hu := phi_unique _ _ (ya_const A hA0) hY0 (ya_fix A hAE) hY
    have hc := congrArg (coeff n) hu
    rw [coeff_C_mul, coeff_rescale, coeff_map, eq_intCast] at hc
    refine ⟨coeff n (fx ℤ), ?_, ?_⟩
    · rw [← hc]; ring
    · rw [← ZMod.intCast_eq_one_iff_odd]
      have hp := w_par _ hW hW0 n
      rw [coeff_map, eq_intCast] at hp
      exact hp

end OMA.OEISA144637INTEGRALITYPARITY

theorem OMA.solution : type_of% @OMA.S_oeis_a144637_integrality_parity.main := by
  exact OMA.OEISA144637INTEGRALITYPARITY.main'
