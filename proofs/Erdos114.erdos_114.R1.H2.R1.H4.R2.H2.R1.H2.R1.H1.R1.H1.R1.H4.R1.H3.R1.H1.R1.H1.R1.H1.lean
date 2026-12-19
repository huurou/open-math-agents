import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @huurou
-- Based on @bigdegenenergy's quartic interval certificates from:
-- https://github.com/lefttosolve2/open-math-agents/pull/316882 (3d4ca6cc7c2065d2feb9c54d34642bb083d7c88a)
-- https://github.com/lefttosolve2/open-math-agents/pull/316892 (42f37d3b48b82890d0c1dd53937a0515d35a04bd)
-- 共通の証明と2つの区間証明を組み合わせ、全区間の評価を導く。
-- 補助証明の一部をProp値の定義とし、順次 elaboration することでメモリ使用量を抑える。

noncomputable section

-- 解析の一般補題を先に検証し、続いて区間演算と有限の長方形計算を行う。
section
open Polynomial MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace EHP
def cubicSliceTest (E J : ℂ) (c h : ℝ) : ℝ :=
  (h * (E * star J).im + E.im * c) ^ 2 + (4 / 27 : ℝ) * E.im * J.im ^ 3 +
    h ^ 2 * (4 * h * E.re * c - (4 / 3 : ℝ) * J.im ^ 2 +
      4 * h ^ 2 * ((E * star J).re - h ^ 2))
end EHP
end

section
namespace EHP
def interpolation_lower_bound (f f₁ f₂ : ℝ → ℝ) (a b M t : ℝ)
    (hab : a ≤ b) (hM : 0 ≤ M) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hc : ContinuousOn f (Set.Icc a b))
    (h₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f₁ x) x)
    (h₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₁ (f₂ x) x)
    (hbound : ∀ x ∈ Set.Ioo a b, f₂ x ≤ M) :
    (1 - t) * f a + t * f b - M * (b - a) ^ 2 / 8 ≤
      f ((1 - t) * a + t * b) := by
  let g : ℝ → ℝ := fun x => M / 2 * x ^ 2 - f x
  have hgcont : ContinuousOn g (Set.Icc a b) :=
    ((continuous_const.mul (continuous_id.pow 2)).continuousOn).sub hc
  have hg : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hgcont
      (f' := fun x => M * x - f₁ x) (f'' := fun x => M - f₂ x)
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      have hd := (((hasDerivAt_id x).fun_pow 2).const_mul (M / 2)).fun_sub (h₁ x hx')
      have hd' : HasDerivAt g (M * x - f₁ x) x := by
        exact hd.congr_deriv (by simp only [id_eq]; push_cast; ring)
      exact hd'.hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id x).const_mul M).fun_sub (h₂ x hx')).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo a b := by simpa only [interior_Icc] using hx
      exact sub_nonneg.mpr (hbound x hx')
  have hchord := hg.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab⟩)
    (show b ∈ Set.Icc a b from ⟨hab, le_rfl⟩)
    (sub_nonneg.mpr ht.2) ht.1 (by ring : 1 - t + t = (1 : ℝ))
  simp only [smul_eq_mul, g] at hchord
  have herr : 0 ≤ M * (b - a) ^ 2 * (2 * t - 1) ^ 2 :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (sq_nonneg _)
  nlinarith [hchord, herr]
end EHP
end

section
open Polynomial
namespace EHP
def sexticDeficit (a₀ a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 + a₄ * h ^ 4 - 4 * h ^ 6
def sexticDeficitFirst (a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₁ + 2 * a₂ * h + 3 * a₃ * h ^ 2 + 4 * a₄ * h ^ 3 - 24 * h ^ 5
def sexticDeficitSecond (a₂ a₃ a₄ h : ℝ) : ℝ :=
  2 * a₂ + 6 * a₃ * h + 12 * a₄ * h ^ 2 - 120 * h ^ 4
theorem sexticDeficit_hasDerivAt (a₀ a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (sexticDeficit a₀ a₁ a₂ a₃ a₄) (sexticDeficitFirst a₁ a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 - C 4 * X ^ 6
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = sexticDeficit a₀ a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, sexticDeficit]
  rw [he] at H
  have hv : P.derivative.eval h = sexticDeficitFirst a₁ a₂ a₃ a₄ h := by
    simp [P, sexticDeficitFirst, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitFirst_hasDerivAt (a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (sexticDeficitFirst a₁ a₂ a₃ a₄) (sexticDeficitSecond a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₁ + C (2 * a₂) * X + C (3 * a₃) * X ^ 2 + C (4 * a₄) * X ^ 3 - C 24 * X ^ 5
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = sexticDeficitFirst a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, sexticDeficitFirst]
  rw [he] at H
  have hv : P.derivative.eval h = sexticDeficitSecond a₂ a₃ a₄ h := by
    simp [P, sexticDeficitSecond, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
def sexticDeficitSecond_upper_bound (a₂ a₃ a₄ f g r v h : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hlo : v ≤ |h|) (hhi : |h| ≤ r) :
    sexticDeficitSecond a₂ a₃ a₄ h ≤
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) := by
  have hr : 0 ≤ r := (abs_nonneg h).trans hhi
  have hs : h ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hhi]
  have hvs : v ^ 2 ≤ h ^ 2 := by
    have H := mul_self_le_mul_self hv hlo
    simpa only [← sq, sq_abs] using H
  have hv4 : v ^ 4 ≤ h ^ 4 := by nlinarith [sq_nonneg (h ^ 2 - v ^ 2)]
  have h3h : a₃ * h ≤ 4 * g * r := by
    calc
      a₃ * h ≤ |a₃ * h| := le_abs_self _
      _ = |a₃| * |h| := abs_mul _ _
      _ ≤ (4 * g) * r := mul_le_mul h₃ hhi (abs_nonneg _) (by positivity)
  have h4h : a₄ * h ^ 2 ≤ 4 * f * r ^ 2 := by
    calc
      a₄ * h ^ 2 ≤ (4 * f) * h ^ 2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
      _ ≤ (4 * f) * r ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)
  apply le_trans _ (le_max_right _ _)
  dsimp [sexticDeficitSecond]
  nlinarith [h₂, h3h, h4h, hv4]
end EHP
end

section
open Polynomial
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6
def cubicSliceTest_phase_expansion (n α β f g θ h : ℝ) :
    cubicSliceTest
      (Complex.exp (((n * θ + α : ℝ) : ℂ) * Complex.I))
      ((f : ℂ) * Complex.exp ((((n - 2) * θ + α : ℝ) : ℂ) * Complex.I))
      (g * Real.sin ((n - 3) * θ + α + β)) h = cubicPhaseTest n α β f g θ h := by
  let φ₀ := n * θ + α
  let φ₁ := (n - 2) * θ + α
  let E := Complex.exp ((φ₀ : ℂ) * Complex.I)
  let J := (f : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)
  have he : E.re = Real.cos φ₀ := Complex.exp_ofReal_mul_I_re φ₀
  have hi : E.im = Real.sin φ₀ := Complex.exp_ofReal_mul_I_im φ₀
  have hjr : J.re = f * Real.cos φ₁ := by
    simp only [J, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hji : J.im = f * Real.sin φ₁ := by
    simp only [J, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]
  have hphase : φ₀ - φ₁ = 2 * θ := by dsimp [φ₀, φ₁]; ring
  have hzre : (E * star J).re = f * Real.cos (2 * θ) := by
    rw [← hphase, Real.cos_sub]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      he, hi, hjr, hji]
    ring
  have hzim : (E * star J).im = f * Real.sin (2 * θ) := by
    rw [← hphase, Real.sin_sub]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      he, hi, hjr, hji]
    ring
  change cubicSliceTest E J (g * Real.sin ((n - 3) * θ + α + β)) h = _
  simp only [cubicSliceTest, he, hi, hji, hzre, hzim, cubicPhaseTest, φ₀, φ₁]
  ring
theorem cubicPhaseTest_as_sextic (n α β f g θ : ℝ) :
    cubicPhaseTest n α β f g θ =
      sexticDeficit
        (g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
          4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3)
        (2 * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2))
        (4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (4 * f * Real.cos (2 * θ)) := by
  funext h
  dsimp [cubicPhaseTest, sexticDeficit]
  ring
def cubicPhase_height_coeff_bounds (n α β f g θ : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) ≤ f ^ 2 ∧
    |4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β)| ≤ 4 * g ∧
    4 * f * Real.cos (2 * θ) ≤ 4 * f := by
  constructor
  · have hs : Real.sin (2 * θ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ), sq_nonneg (Real.cos (2 * θ))]
    calc
      _ ≤ f ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (Real.sin ((n - 2) * θ + α))]) (sq_nonneg f)
      _ = _ := mul_one _
  constructor
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * g)]
    calc
      4 * g * |Real.cos (n * θ + α)| * |Real.sin ((n - 3) * θ + α + β)| ≤
          (4 * g * 1) * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 4 * g := by ring
  · simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * θ))
      (show 0 ≤ 4 * f by positivity)
end EHP
end

section
open MeasureTheory Polynomial
open scoped ENNReal NNReal
namespace EHP
def sliceRectangleIndicator (a b c d θ h : ℝ) : ℝ≥0∞ := by
  classical
  exact if θ ∈ Set.Ioo a b then if h ∈ Set.Ioo c d then 1 else 0 else 0
theorem sliceRectangleIndicator_measurable (a b c d θ : ℝ) :
    Measurable (sliceRectangleIndicator a b c d θ) := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq]
    exact measurable_const.indicator measurableSet_Ioo
  · have heq : sliceRectangleIndicator a b c d θ = fun _ => 0 := by
      funext h
      simp [sliceRectangleIndicator, ht]
    rw [heq]
    exact measurable_const
theorem lintegral_sliceRectangleIndicator_inner (a b c d θ : ℝ) :
    (∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      (Set.Ioo a b).indicator (fun _ => ENNReal.ofReal (d - c)) θ := by
  classical
  by_cases ht : θ ∈ Set.Ioo a b
  · have heq : sliceRectangleIndicator a b c d θ = (Set.Ioo c d).indicator (fun _ => 1) := by
      funext h
      simp [sliceRectangleIndicator, ht, Set.indicator]
    rw [heq, lintegral_indicator_const measurableSet_Ioo]
    simp [ht, Real.volume_Ioo]
  · simp [sliceRectangleIndicator, ht]
theorem lintegral_sliceRectangleIndicator (a b c d : ℝ) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, sliceRectangleIndicator a b c d θ h) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  simp_rw [lintegral_sliceRectangleIndicator_inner]
  rw [lintegral_indicator_const measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
  have hs : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun _ hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [Set.inter_eq_left.mpr hs, Real.volume_Ioo, mul_comm]
def rectangle_area_le_region {ι : Type*} (I : Finset ι) (a b c d : ι → ℝ)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hangle : ∀ i ∈ I, 0 ≤ a i ∧ b i ≤ Real.pi)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint ((Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)))
        ((Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j))))
    (hF : ∀ i ∈ I, ∀ θ ∈ Set.Ioo (a i) (b i), ∀ h ∈ Set.Ioo (c i) (d i), F θ h) :
    (∑ i ∈ I, ENNReal.ofReal (b i - a i) * ENNReal.ofReal (d i - c i)) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  classical
  have hsum (θ h : ℝ) : (∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) ≤
      if F θ h then (1 : ℝ≥0∞) else 0 := by
    by_cases hex : ∃ i ∈ I, θ ∈ Set.Ioo (a i) (b i) ∧ h ∈ Set.Ioo (c i) (d i)
    · obtain ⟨i, hi, hθ, hh⟩ := hex
      rw [Finset.sum_eq_single i]
      · simp [sliceRectangleIndicator, hθ, hh, hF i hi θ hθ h hh]
      · intro j hj hji
        have hnot : ¬ (θ ∈ Set.Ioo (a j) (b j) ∧ h ∈ Set.Ioo (c j) (d j)) := by
          intro hm
          have hmj : (θ, h) ∈ (Set.Ioo (a j) (b j)) ×ˢ (Set.Ioo (c j) (d j)) := hm
          have hmi : (θ, h) ∈ (Set.Ioo (a i) (b i)) ×ˢ (Set.Ioo (c i) (d i)) := ⟨hθ, hh⟩
          exact Set.disjoint_left.mp (hdis j hj i hi hji) hmj hmi
        by_cases htj : θ ∈ Set.Ioo (a j) (b j)
        · have hhj : h ∉ Set.Ioo (c j) (d j) := fun hhj => hnot ⟨htj, hhj⟩
          simp only [sliceRectangleIndicator, if_pos htj, if_neg hhj]
        · simp [sliceRectangleIndicator, htj]
      · exact fun hni => (hni hi).elim
    · have hz (i : ι) (hi : i ∈ I) : sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h = 0 := by
        by_cases hθ : θ ∈ Set.Ioo (a i) (b i)
        · have hh : h ∉ Set.Ioo (c i) (d i) := fun hh => hex ⟨i, hi, hθ, hh⟩
          simp [sliceRectangleIndicator, hθ, hh]
        · simp [sliceRectangleIndicator, hθ]
      rw [Finset.sum_eq_zero hz]
      exact zero_le
  have hi (θ : ℝ) :
      (∫⁻ h : ℝ, ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) =
      ∑ i ∈ I, ∫⁻ h : ℝ, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h :=
    lintegral_finsetSum I (fun i _ => sliceRectangleIndicator_measurable _ _ _ _ θ)
  have ho (i : ι) : Measurable (fun θ : ℝ => ∫⁻ h : ℝ,
      sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h) := by
    simp_rw [lintegral_sliceRectangleIndicator_inner]
    exact measurable_const.indicator measurableSet_Ioo
  calc
    _ = ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
        ∑ i ∈ I, sliceRectangleIndicator (a i) (b i) (c i) (d i) θ h := by
      simp_rw [hi]
      rw [lintegral_finsetSum I (fun i _ => ho i)]
      apply Finset.sum_congr rfl
      intro i hii
      exact (lintegral_sliceRectangleIndicator _ _ _ _ (hangle i hii).1 (hangle i hii).2).symm
    _ ≤ _ := lintegral_mono (fun θ => lintegral_mono (hsum θ))
end EHP
end

section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def cubicCoordinateTest (n : ℕ) (A B u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  cubicSliceTest (u⁻¹ * v ^ n) (u⁻¹ * A * v ^ (n - 2))
    (u⁻¹ * B * v ^ (n - 3)).im h
theorem polar_rotated_coefficient (k : ℕ) (z u : ℂ) (hu : ‖u‖ = 1) (θ a : ℝ) :
    u⁻¹ * z * Complex.exp ((((θ + a : ℝ) : ℂ)) * Complex.I) ^ k =
      (‖z‖ : ℂ) * Complex.exp
        ((((k : ℝ) * θ + (k : ℝ) * a + z.arg - u.arg : ℝ) : ℂ) * Complex.I) := by
  have hu' : u = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    simpa only [hu, Complex.ofReal_one, one_mul] using (Complex.norm_mul_exp_arg_mul_I u).symm
  conv_lhs => rw [hu', ← Complex.norm_mul_exp_arg_mul_I z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  rw [show Complex.exp (-((u.arg : ℂ) * Complex.I)) *
      ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * (Complex.exp (-((u.arg : ℂ) * Complex.I)) *
        Complex.exp ((z.arg : ℂ) * Complex.I)) from by ring]
  rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring
def cubicCoordinate_phase (n : ℕ) (hn : 3 ≤ n) (A B u : ℂ)
    (hu : ‖u‖ = 1) (θ h : ℝ) :
    cubicCoordinateTest n A B u (θ + A.arg / 2) h =
      cubicPhaseTest n ((n : ℝ) * (A.arg / 2) - u.arg)
        (B.arg - 3 * (A.arg / 2)) ‖A‖ ‖B‖ θ h := by
  let a := A.arg / 2
  let α := (n : ℝ) * a - u.arg
  let β := B.arg - 3 * a
  have hnat₂ : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hnat₃ : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub hn]; norm_num
  have hE := polar_rotated_coefficient n 1 u hu θ a
  have hJ := polar_rotated_coefficient (n - 2) A u hu θ a
  have hB := polar_rotated_coefficient (n - 3) B u hu θ a
  simp only [mul_one, norm_one, Complex.ofReal_one, one_mul, Complex.arg_one, add_zero] at hE
  rw [hnat₂] at hJ
  rw [hnat₃] at hB
  have he : (n : ℝ) * θ + n * a - u.arg = n * θ + α := by dsimp [α]; ring
  have hj : ((n : ℝ) - 2) * θ + (n - 2) * a + A.arg - u.arg = (n - 2) * θ + α := by
    dsimp [a, α]; ring
  have hb : ((n : ℝ) - 3) * θ + (n - 3) * a + B.arg - u.arg = (n - 3) * θ + α + β := by
    dsimp [α, β]; ring
  rw [he] at hE
  rw [hj] at hJ
  rw [hb] at hB
  change cubicSliceTest _ _ _ h = cubicPhaseTest n α β ‖A‖ ‖B‖ θ h
  rw [hE, hJ, hB]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact cubicSliceTest_phase_expansion n α β ‖A‖ ‖B‖ θ h
end EHP
end

section
namespace EHP
theorem cubicCoordinate_product (n : ℕ) (hn : 2 ≤ n) (A u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 := by
  have hu' : u⁻¹ * star (u⁻¹) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_inv, hu]
    norm_num
  have hv' : v ^ (n - 2) * star (v ^ (n - 2)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_pow, hv]
    norm_num
  have hp : v ^ n = v ^ (n - 2) * v ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  calc
    _ = (u⁻¹ * star (u⁻¹)) * (v ^ (n - 2) * star (v ^ (n - 2))) *
        star A * v ^ 2 := by simp only [hp, star_mul]; ring
    _ = _ := by rw [hu', hv', one_mul, one_mul]
end EHP
end

section
open MeasureTheory
open scoped ENNReal
namespace EHP
def gridAngle (k : ℕ) : ℝ := (k : ℝ) * Real.pi / 256
def gridHeight (j : ℕ) : ℝ := -3 + 3 * (j : ℝ) / 128
end EHP
end

section
namespace EHP
def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x| ≤ A ∧ |f₁ x| ≤ B ∧ |f₂ x| ≤ C
theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩
theorem HasSecondBounds.mono {f : ℝ → ℝ} {A B C A' B' C' : ℝ}
    (hf : HasSecondBounds f A B C) (hA : A ≤ A') (hB : B ≤ B') (hC : C ≤ C') :
    HasSecondBounds f A' B' C' := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact ⟨f₁, f₂, h₁, h₂, fun x => ⟨(hb x).1.trans hA, (hb x).2.1.trans hB,
    (hb x).2.2.trans hC⟩⟩
theorem HasSecondBounds.add {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x + g x) (A + D) (B + E) (C + F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x + g₁ x, fun x => f₂ x + g₂ x,
    fun x => (hf₁ x).fun_add (hg₁ x), fun x => (hf₂ x).fun_add (hg₂ x), ?_⟩
  intro x
  exact ⟨(abs_add_le _ _).trans (add_le_add (hfb x).1 (hgb x).1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.1 (hgb x).2.1),
    (abs_add_le _ _).trans (add_le_add (hfb x).2.2 (hgb x).2.2)⟩
theorem HasSecondBounds.const_mul {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (c : ℝ) :
    HasSecondBounds (fun x => c * f x) (|c| * A) (|c| * B) (|c| * C) := by
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  refine ⟨fun x => c * f₁ x, fun x => c * f₂ x,
    fun x => (h₁ x).const_mul c, fun x => (h₂ x).const_mul c, ?_⟩
  intro x
  simp only [abs_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hb x).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.1 (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hb x).2.2 (abs_nonneg _)⟩
def HasSecondBounds.mul {f g : ℝ → ℝ} {A B C D E F : ℝ}
    (hf : HasSecondBounds f A B C) (hg : HasSecondBounds g D E F) :
    HasSecondBounds (fun x => f x * g x) (A * D) (B * D + A * E)
      (C * D + 2 * B * E + A * F) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, hfb⟩ := hf
  obtain ⟨g₁, g₂, hg₁, hg₂, hgb⟩ := hg
  refine ⟨fun x => f₁ x * g x + f x * g₁ x,
    fun x => (f₂ x * g x + f₁ x * g₁ x) + (f₁ x * g₁ x + f x * g₂ x),
    fun x => (hf₁ x).fun_mul (hg₁ x),
    fun x => ((hf₂ x).fun_mul (hg₁ x)).fun_add ((hf₁ x).fun_mul (hg₂ x)), ?_⟩
  intro x
  have hm {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine ⟨hm (hfb x).1 (hgb x).1, ?_, ?_⟩
  · exact (abs_add_le _ _).trans
      (add_le_add (hm (hfb x).2.1 (hgb x).1) (hm (hfb x).1 (hgb x).2.1))
  · calc
      _ ≤ (|f₂ x * g x| + |f₁ x * g₁ x|) + (|f₁ x * g₁ x| + |f x * g₂ x|) :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ (C * D + B * E) + (B * E + A * F) :=
        add_le_add (add_le_add (hm (hfb x).2.2 (hgb x).1) (hm (hfb x).2.1 (hgb x).2.1))
          (add_le_add (hm (hfb x).2.1 (hgb x).2.1) (hm (hfb x).1 (hgb x).2.2))
      _ = _ := by ring
theorem hasSecondBounds_const (c : ℝ) : HasSecondBounds (fun _ : ℝ => c) |c| 0 0 := by
  exact ⟨fun _ => 0, fun _ => 0, fun _ => hasDerivAt_const _ _,
    fun _ => hasDerivAt_const _ _, fun _ => by simp⟩
theorem hasSecondBounds_sin_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.cos (k * x + b), fun x => -k ^ 2 * Real.sin (k * x + b), ?_, ?_, ?_⟩
  · intro x
    refine ((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).const_mul k).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine ⟨Real.abs_sin_le_one _, ?_, ?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (sq_nonneg k)
theorem hasSecondBounds_cos_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.cos (k * x + b)) 1 |k| (k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => -k * Real.sin (k * x + b), fun x => -k ^ 2 * Real.cos (k * x + b), ?_, ?_, ?_⟩
  · intro x
    refine ((Real.hasDerivAt_cos (k * x + b)).comp x (ha x)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).const_mul (-k)).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, neg_mul]; ring) | ring
  · intro x
    refine ⟨Real.abs_cos_le_one _, ?_, ?_⟩
    · rw [abs_mul, abs_neg]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (k * x + b)) (abs_nonneg k)
    · rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg k)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (k * x + b)) (sq_nonneg k)
theorem HasSecondBounds.mul_frequency {f g : ℝ → ℝ} {k l : ℝ}
    (hf : HasSecondBounds f 1 k (k ^ 2)) (hg : HasSecondBounds g 1 l (l ^ 2)) :
    HasSecondBounds (fun x => f x * g x) 1 (k + l) ((k + l) ^ 2) := by
  convert hf.mul hg using 1 <;> ring
def hasSecondBounds_sin_sq_affine (k b : ℝ) :
    HasSecondBounds (fun x : ℝ => Real.sin (k * x + b) ^ 2) 1 |k| (2 * k ^ 2) := by
  have ha (x : ℝ) : HasDerivAt (fun t : ℝ => k * t + b) k x := by
    simpa using ((hasDerivAt_id x).const_mul k).add_const b
  refine ⟨fun x => k * Real.sin (2 * (k * x + b)),
    fun x => 2 * k ^ 2 * Real.cos (2 * (k * x + b)), ?_, ?_, ?_⟩
  · intro x
    refine (((Real.hasDerivAt_sin (k * x + b)).comp x (ha x)).fun_pow 2).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def, Real.sin_two_mul]; ring) | ring
  · intro x
    refine (((Real.hasDerivAt_sin (2 * (k * x + b))).comp x ((ha x).const_mul 2)).const_mul k).congr_deriv ?_
    first | (simp only [Function.comp_apply, Function.comp_def]; ring) | ring
  · intro x
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq (k * x + b), sq_nonneg (Real.cos (k * x + b))]
    · rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * (k * x + b))) (abs_nonneg k)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k ^ 2)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2 * (k * x + b)))
        (show 0 ≤ 2 * k ^ 2 by positivity)
def HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8 ≤ f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)
end EHP
end

section
namespace EHP
def cubicAngularError (n f g r : ℝ) : ℝ :=
  (4 * n - 6) ^ 2 * (g ^ 2 + 4 * f ^ 3 / 27) +
  2 * (2 * n - 1) ^ 2 * f * g * r +
  (8 + 8 / 3 * (n - 2) ^ 2) * f ^ 2 * r ^ 2 +
  (4 * n - 6) ^ 2 * g * r ^ 3 + 16 * f * r ^ 4
theorem cubicAngularError_nonneg (n f g r : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) :
    0 ≤ cubicAngularError n f g r := by unfold cubicAngularError; positivity
def cubicAngularError_mono (n f g r F G R : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) (hF : f ≤ F) (hG : g ≤ G) (hR : r ≤ R) :
    cubicAngularError n f g r ≤ cubicAngularError n F G R := by
  have hF0 : 0 ≤ F := hf.trans hF
  have hG0 : 0 ≤ G := hg.trans hG
  have hR0 : 0 ≤ R := hr.trans hR
  unfold cubicAngularError
  gcongr
def cubicPhase_angular_bounds (n α β f g h : ℝ) (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∃ A B : ℝ, HasSecondBounds (fun θ : ℝ => cubicPhaseTest n α β f g θ h)
      A B (cubicAngularError n f g |h|) := by
  have s₀ : HasSecondBounds (fun θ : ℝ => Real.sin (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n by linarith)] using hasSecondBounds_sin_affine n α
  have s₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α)) 1 (n - 2) ((n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 2 by linarith)] using hasSecondBounds_sin_affine (n - 2) α
  have s₂ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 3) * θ + (α + β))) 1 (n - 3) ((n - 3) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 3 by linarith)] using hasSecondBounds_sin_affine (n - 3) (α + β)
  have s : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_sin_affine 2 0
  have c₀ : HasSecondBounds (fun θ : ℝ => Real.cos (n * θ + α)) 1 n (n ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n by linarith)] using hasSecondBounds_cos_affine n α
  have c : HasSecondBounds (fun θ : ℝ => Real.cos (2 * θ)) 1 2 (2 ^ 2) := by
    simpa using hasSecondBounds_cos_affine 2 0
  have sqs : HasSecondBounds (fun θ : ℝ => Real.sin (2 * θ) ^ 2) 1 2 (2 * 2 ^ 2) := by
    simpa using hasSecondBounds_sin_sq_affine 2 0
  have sqs₁ : HasSecondBounds (fun θ : ℝ => Real.sin ((n - 2) * θ + α) ^ 2)
      1 (n - 2) (2 * (n - 2) ^ 2) := by
    simpa only [abs_of_nonneg (show 0 ≤ n - 2 by linarith)] using
      hasSecondBounds_sin_sq_affine (n - 2) α
  have t₀ := ((s₀.mul_frequency s₀).mul_frequency (s₂.mul_frequency s₂)).const_mul (g ^ 2)
  have t₁ := (s₀.mul_frequency (s₁.mul_frequency (s₁.mul_frequency s₁))).const_mul (4 / 27 * f ^ 3)
  have t₂ := ((s.mul_frequency s₀).mul_frequency s₂).const_mul (2 * h * f * g)
  have t₃ := sqs.const_mul (h ^ 2 * f ^ 2)
  have t₄ := sqs₁.const_mul (-4 / 3 * h ^ 2 * f ^ 2)
  have t₅ := (c₀.mul_frequency s₂).const_mul (4 * h ^ 3 * g)
  have t₆ := c.const_mul (4 * h ^ 4 * f)
  have t₇ := hasSecondBounds_const (-4 * h ^ 6)
  have H := ((((((t₀.add t₁).add t₂).add t₃).add t₄).add t₅).add t₆).add t₇
  have HC : (|g ^ 2| * (n + n + (n - 3 + (n - 3))) ^ 2 +
      |4 / 27 * f ^ 3| * (n + (n - 2 + (n - 2 + (n - 2)))) ^ 2 +
      |2 * h * f * g| * (2 + n + (n - 3)) ^ 2 + |h ^ 2 * f ^ 2| * (2 * 2 ^ 2) +
      |-4 / 3 * h ^ 2 * f ^ 2| * (2 * (n - 2) ^ 2) +
      |4 * h ^ 3 * g| * (n + (n - 3)) ^ 2 + |4 * h ^ 4 * f| * 2 ^ 2 + 0) =
      cubicAngularError n f g |h| := by
    simp only [cubicAngularError, abs_mul, abs_div, abs_pow, abs_of_nonneg hf,
      abs_of_nonneg hg, abs_neg]
    norm_num
    ring
  rw [HC] at H
  have HF : (fun x : ℝ =>
      g ^ 2 * (Real.sin (n * x + α) * Real.sin (n * x + α) *
        (Real.sin ((n - 3) * x + (α + β)) * Real.sin ((n - 3) * x + (α + β)))) +
      4 / 27 * f ^ 3 * (Real.sin (n * x + α) * (Real.sin ((n - 2) * x + α) *
        (Real.sin ((n - 2) * x + α) * Real.sin ((n - 2) * x + α)))) +
      2 * h * f * g * (Real.sin (2 * x) * Real.sin (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      h ^ 2 * f ^ 2 * Real.sin (2 * x) ^ 2 + -4 / 3 * h ^ 2 * f ^ 2 * Real.sin ((n - 2) * x + α) ^ 2 +
      4 * h ^ 3 * g * (Real.cos (n * x + α) * Real.sin ((n - 3) * x + (α + β))) +
      4 * h ^ 4 * f * Real.cos (2 * x) + -4 * h ^ 6) =
      (fun θ : ℝ => cubicPhaseTest n α β f g θ h) := by
    funext θ
    dsimp [cubicPhaseTest]
    simp only [add_assoc]
    ring
  rw [HF] at H
  exact ⟨_, _, H⟩
def cubicPhase_angular_interpolation (n α β f g F G h r a b t : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G)
    (hr : |h| ≤ r) (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * cubicPhaseTest n α β f g a h + t * cubicPhaseTest n α β f g b h -
      cubicAngularError n F G r * (b - a) ^ 2 / 8 ≤
    cubicPhaseTest n α β f g ((1 - t) * a + t * b) h := by
  obtain ⟨A, B, H⟩ := cubicPhase_angular_bounds n α β f g h hn hf hg
  exact (H.mono le_rfl le_rfl
    (cubicAngularError_mono n f g |h| F G r hf hg (abs_nonneg h) hF hG hr)).interpolation a b t hab ht
end EHP
end

section
namespace EHP
def sexticDeficit_interpolation (a₀ a₁ a₂ a₃ a₄ f g r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * sexticDeficit a₀ a₁ a₂ a₃ a₄ a + t * sexticDeficit a₀ a₁ a₂ a₃ a₄ b -
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    sexticDeficit a₀ a₁ a₂ a₃ a₄ ((1 - t) * a + t * b) := by
  apply interpolation_lower_bound _ (sexticDeficitFirst a₁ a₂ a₃ a₄)
    (sexticDeficitSecond a₂ a₃ a₄) a b _ t hab (le_max_left _ _) ht
  · exact (show Continuous (sexticDeficit a₀ a₁ a₂ a₃ a₄) from
      continuous_iff_continuousAt.mpr (fun h => (sexticDeficit_hasDerivAt a₀ a₁ a₂ a₃ a₄ h).continuousAt)).continuousOn
  · exact fun h _ => sexticDeficit_hasDerivAt a₀ a₁ a₂ a₃ a₄ h
  · exact fun h _ => sexticDeficitFirst_hasDerivAt a₁ a₂ a₃ a₄ h
  · intro h hh
    exact sexticDeficitSecond_upper_bound a₂ a₃ a₄ f g r v h hf hg hv h₂ h₃ h₄
      (hcell h ⟨hh.1.le, hh.2.le⟩).1 (hcell h ⟨hh.1.le, hh.2.le⟩).2
def cubicPhase_height_interpolation (n α β f g F G θ r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * cubicPhaseTest n α β f g θ a + t * cubicPhaseTest n α β f g θ b -
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    cubicPhaseTest n α β f g θ ((1 - t) * a + t * b) := by
  have hc := cubicPhase_height_coeff_bounds n α β f g θ hf hg
  rw [cubicPhaseTest_as_sextic]
  apply sexticDeficit_interpolation _ _ _ _ _ F G r v a b t (hf.trans hF) (hg.trans hG) hv
  · exact hc.1.trans (by nlinarith)
  · exact hc.2.1.trans (by linarith)
  · exact hc.2.2.trans (by linarith)
  · exact hab
  · exact ht
  · exact hcell
end EHP
end

section
namespace EHP
theorem interval_lower_bound_from_interpolation (f : ℝ → ℝ) (a b E m : ℝ)
    (hab : a ≤ b) (hE : 0 ≤ E)
    (hinterp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * f a + t * f b - E ≤ f ((1 - t) * a + t * b))
    (ha : m ≤ f a) (hb : m ≤ f b) :
    ∀ x ∈ Set.Icc a b, m - E ≤ f x := by
  intro x hx
  rcases hab.eq_or_lt with heq | hlt
  · have hxa : x = a := by linarith [hx.1, hx.2]
    rw [hxa]
    linarith
  · let t := (x - a) / (b - a)
    have hw : 0 < b - a := sub_pos.mpr hlt
    have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
        (div_le_one hw).mpr (by linarith [hx.2])⟩
    have heq : (1 - t) * a + t * b = x := by
      dsimp [t]
      field_simp
      ring
    have hh := hinterp t ht
    rw [heq] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha),
      mul_nonneg ht.1 (sub_nonneg.mpr hb)]
end EHP
end

section
namespace EHP
def rectangle_lower_bound (F : ℝ → ℝ → ℝ) (a b c d Eθ Eh m : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hEθ : 0 ≤ Eθ) (hEh : 0 ≤ Eh)
    (hθ : ∀ h ∈ Set.Icc c d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F a h + t * F b h - Eθ ≤ F ((1 - t) * a + t * b) h)
    (hh : ∀ θ ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F θ c + t * F θ d - Eh ≤ F θ ((1 - t) * c + t * d))
    (hac : m ≤ F a c) (had : m ≤ F a d) (hbc : m ≤ F b c) (hbd : m ≤ F b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, m - Eh - Eθ ≤ F θ h := by
  intro θ hθmem h hhmem
  have hleft : m - Eh ≤ F a h := interval_lower_bound_from_interpolation
    (F a) c d Eh m hcd hEh (hh a ⟨le_rfl, hab⟩) hac had h hhmem
  have hright : m - Eh ≤ F b h := interval_lower_bound_from_interpolation
    (F b) c d Eh m hcd hEh (hh b ⟨hab, le_rfl⟩) hbc hbd h hhmem
  exact interval_lower_bound_from_interpolation (fun θ => F θ h) a b Eθ (m - Eh)
    hab hEθ (hθ h hhmem) hleft hright θ hθmem
theorem cubicPhase_positive_on_rectangle
    (n α β f g F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ cubicPhaseTest n α β f g a c) (had : m ≤ cubicPhaseTest n α β f g a d)
    (hbc : m ≤ cubicPhaseTest n α β f g b c) (hbd : m ≤ cubicPhaseTest n α β f g b d)
    (hm : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicPhaseTest n α β f g θ h := by
  have hr : 0 ≤ r := (abs_nonneg c).trans (hcell c ⟨le_rfl, hcd⟩).2
  have haerr := cubicAngularError_nonneg n F G r (hf.trans hF) (hg.trans hG) hr
  have H := rectangle_lower_bound (cubicPhaseTest n α β f g) a b c d
    (cubicAngularError n F G r * (b - a) ^ 2 / 8)
    (max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2 / 8) m
    hab hcd (by positivity) (by positivity)
    (fun h hh t ht => cubicPhase_angular_interpolation n α β f g F G h r a b t
      hn hf hg hF hG (hcell h hh).2 hab ht)
    (fun θ _ t ht => cubicPhase_height_interpolation n α β f g F G θ r v c d t
      hf hg hF hG hv hcd ht hcell) hac had hbc hbd
  intro θ hθ h hh
  have H' := H θ hθ h hh
  linarith
end EHP
end

section
namespace EHP
def cubicCoordinate_positive_on_rectangle
    (n : ℕ) (A B u : ℂ) (F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ cubicCoordinateTest n A B u a c)
    (had : m ≤ cubicCoordinateTest n A B u a d)
    (hbc : m ≤ cubicCoordinateTest n A B u b c)
    (hbd : m ≤ cubicCoordinateTest n A B u b d)
    (hm : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicCoordinateTest n A B u θ h := by
  let s := A.arg / 2
  let α := (n : ℝ) * s - u.arg
  let β := B.arg - 3 * s
  have he (x h : ℝ) : cubicCoordinateTest n A B u x h =
      cubicPhaseTest n α β ‖A‖ ‖B‖ (x - s) h := by
    simpa only [s, α, β, sub_add_cancel] using cubicCoordinate_phase n (by omega) A B u hu (x - s) h
  rw [he] at hac had hbc hbd
  have herror : (cubicAngularError n F G r * ((b - s) - (a - s)) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m := by
    simpa only [sub_sub_sub_cancel_right] using hm
  have H := cubicPhase_positive_on_rectangle n α β ‖A‖ ‖B‖ F G r v
    (a - s) (b - s) c d m (by exact_mod_cast hn) (norm_nonneg _) (norm_nonneg _)
    hF hG hv (sub_le_sub_right hab s) hcd hcell hac had hbc hbd herror
  intro θ hθ h hh
  rw [he]
  exact H (θ - s) ⟨sub_le_sub_right hθ.1 s, sub_le_sub_right hθ.2 s⟩ h hh
def cubicCoordinate_positive_of_strict_vertices
    (n : ℕ) (A B u : ℂ) (F G r v a b c d e : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (he : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 ≤ e)
    (hac : e < cubicCoordinateTest n A B u a c)
    (had : e < cubicCoordinateTest n A B u a d)
    (hbc : e < cubicCoordinateTest n A B u b c)
    (hbd : e < cubicCoordinateTest n A B u b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicCoordinateTest n A B u θ h := by
  let m := min (min (cubicCoordinateTest n A B u a c) (cubicCoordinateTest n A B u a d))
    (min (cubicCoordinateTest n A B u b c) (cubicCoordinateTest n A B u b d))
  have hm : e < m := lt_min (lt_min hac had) (lt_min hbc hbd)
  exact cubicCoordinate_positive_on_rectangle n A B u F G r v a b c d m
    hn hu hF hG hv hab hcd hcell
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (he.trans_lt hm)
end EHP
end

def dP (m p : Int) : Dyadic := Dyadic.ofIntWithPrec m p
instance : LinearOrder Dyadic where
  le_refl := Std.IsPreorder.le_refl
  le_trans := Std.IsPreorder.le_trans
  le_antisymm := Std.IsPartialOrder.le_antisymm
  lt_iff_le_not_ge := Std.LawfulOrderLT.lt_iff
  le_total := Std.IsLinearOrder.le_total
  toDecidableLE := Dyadic.instDecidableLE
instance : AddCommGroup Dyadic where
  nsmul := (· * ·)
  zsmul := (· * ·)
  add_zero := Dyadic.add_zero
  zero_add := Dyadic.zero_add
  add_assoc := Dyadic.add_assoc
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel := Dyadic.neg_add_cancel
  add_comm := Dyadic.add_comm
  nsmul_zero := by grind
  nsmul_succ := by grind
  zsmul_zero' := by grind
  zsmul_succ' := by grind
  zsmul_neg' := by grind
namespace Dyadic
def step (prec : Int) : Dyadic := .ofOdd 1 prec (by decide)
theorem ofIntWithPrec_one (prec : Int) : ofIntWithPrec 1 prec = step prec := by
  simp [step, ofIntWithPrec, Int.trailingZeros_eq_zero_of_mod_eq (show 1 % 2 = 1 by decide)]
section Real
def toReal (d : Dyadic) : ℝ := d.toRat
@[simp]
lemma toReal_natCast (n : ℕ) : toReal (n : Dyadic) = (n : ℝ) := by simp [toReal]
@[simp]
lemma toReal_ofNat (n : ℕ) [n.AtLeastTwo] :
    toReal (ofNat(n) : Dyadic) = (ofNat(n) : ℝ) := by
  rw [← Nat.cast_ofNat (R := Dyadic), ← Nat.cast_ofNat (R := ℝ)]
  exact toReal_natCast n
@[simp]
lemma toReal_intCast (z : ℤ) : toReal (z : Dyadic) = (z : ℝ) := by simp [toReal]
@[simp]
lemma toReal_add (a b : Dyadic) : toReal (a + b) = toReal a + toReal b := by simp [toReal]
@[simp]
lemma toReal_mul (a b : Dyadic) : toReal (a * b) = toReal a * toReal b := by simp [toReal]
@[simp]
lemma toReal_pow (a : Dyadic) (n : ℕ) : toReal (a ^ n) = toReal a ^ n := by
  simpa [toReal] using map_pow (Rat.castHom ℝ) a.toRat n
def toRealAddMonoidHom : Dyadic →+ ℝ where
  toFun := toReal
  map_zero' := by simp [toReal]
  map_add' := toReal_add
@[simp]
lemma toReal_le_toReal {a b : Dyadic} : toReal a ≤ toReal b ↔ a ≤ b := by simp [toReal]
@[simp]
lemma toReal_lt_toReal {a b : Dyadic} : toReal a < toReal b ↔ a < b := by simp [toReal]
def toRealOrderEmbedding : Dyadic ↪o ℝ :=
  OrderEmbedding.ofStrictMono toReal fun _ _ h ↦ toReal_lt_toReal.mpr h
end Real
end Dyadic
namespace Inclusion
class ToSet (Iα : Type*) (α : outParam Type*) where
    toSet : Iα → Set α
instance {Iα α : Type*} [ToSet Iα α] : Membership α Iα where
  mem s a := ToSet.toSet s a
lemma ToSet.mem_def {Iα α : Type*} [ToSet Iα α] (a : α) (s : Iα) :
    a ∈ s ↔ a ∈ ToSet.toSet s := Iff.rfl
lemma ToSet.mem_of_eq_of_mem {Iα α : Type*} [ToSet Iα α] {x y : α} {s : Iα}
    (hxy : x = y) (hy : y ∈ s) : x ∈ s := hxy ▸ hy
lemma ToSet.mem_of_mem_of_eq {Iα α : Type*} [ToSet Iα α] {x y : α} {s : Iα}
    (hxy : x = y) (hx : x ∈ s) : y ∈ s := hxy ▸ hx
class Univ (Iα α : Type*) [ToSet Iα α] where
    univ : Iα
    mem_univ (x : α) : x ∈ univ
class Refine (Iα α : Type*) [ToSet Iα α] where
    refine : Iα → Iα → Iα
    mem_refine {x : α} {s t : Iα} (hs : x ∈ s) (ht : x ∈ t) : x ∈ refine s t
class Coarsen (Iα α : Type*) [ToSet Iα α] where
    coarsen : Iα → Iα → Iα
    mem_coarsen_left {x : α} {s t : Iα} (hx : x ∈ s) : x ∈ coarsen s t
    mem_coarsen_right {x : α} {s t : Iα} (hx : x ∈ t) : x ∈ coarsen s t
universe u
structure Cover (Iα α : Type*) [ToSet Iα α] where
    coverMap {Iβ β : Type u} [ToSet Iβ β] [Coarsen Iβ β] (s : Iα) (F : Iα → Iβ) : Iβ
    mem_coverMap {Iβ β : Type u} [ToSet Iβ β] [Coarsen Iβ β] {s : Iα} {F : Iα → Iβ} {x : α} {y : β}
    (hx : x ∈ s) (hy : ∀ t, x ∈ t → y ∈ F t) : y ∈ coverMap s F
section IntervalBool
inductive IntervalBool
  | true
  | false
  | undetermined
def IntervalBool.toPropSet : IntervalBool → Set Prop
  | true => {True}
  | false => {False}
  | undetermined => {True, False}
instance : ToSet IntervalBool Prop := ⟨IntervalBool.toPropSet⟩
@[simp]
theorem IntervalBool.mem_true_iff {p : Prop} : p ∈ IntervalBool.true ↔ p := by
  simp [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet]
@[simp]
theorem IntervalBool.mem_false_iff {p : Prop} : p ∈ IntervalBool.false ↔ ¬p := by
  simp [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet]
theorem IntervalBool.mem_true {p : Prop} (hp : p) : p ∈ IntervalBool.true :=
  IntervalBool.mem_true_iff.mpr hp
theorem IntervalBool.mem_false {p : Prop} (hp : ¬p) : p ∈ IntervalBool.false :=
  IntervalBool.mem_false_iff.mpr hp
@[simp]
theorem IntervalBool.mem_undetermined (p : Prop) : p ∈ IntervalBool.undetermined := by
  simpa [ToSet.mem_def, ToSet.toSet, IntervalBool.toPropSet] using Classical.em p
def IntervalBool.not : IntervalBool → IntervalBool
  | .true => .false
  | .false => .true
  | .undetermined => .undetermined
theorem IntervalBool.not_mem {p : Prop} {a : IntervalBool}
    (hp : p ∈ a) : (¬p) ∈ a.not := by
  cases a <;> by_cases hp' : p <;> simp_all [IntervalBool.not]
def IntervalBool.and : IntervalBool → IntervalBool → IntervalBool
  | .true, .true => .true
  | .false, _ | _, .false => .false
  | _, _ => .undetermined
theorem IntervalBool.and_mem {p q : Prop} {a b : IntervalBool}
    (hp : p ∈ a) (hq : q ∈ b) : (p ∧ q) ∈ a.and b := by
  cases a <;> cases b <;> simp_all [IntervalBool.and]
def IntervalBool.or : IntervalBool → IntervalBool → IntervalBool
  | .true, _ | _, .true => .true
  | .false, .false => .false
  | _, _ => .undetermined
theorem IntervalBool.or_mem {p q : Prop} {a b : IntervalBool}
    (hp : p ∈ a) (hq : q ∈ b) : (p ∨ q) ∈ a.or b := by
  cases a <;> cases b <;> by_cases hp' : p <;> by_cases hq' : q <;>
    simp_all [IntervalBool.or]
theorem true_of_mem_intervalBool_true {p : Prop} (hp : p ∈ IntervalBool.true) : p :=
  IntervalBool.mem_true_iff.mp hp
theorem true_of_mem_intervalBool_eq_true {p : Prop} {b : IntervalBool} (hp : p ∈ b)
    (hb : b = IntervalBool.true) : p :=
  true_of_mem_intervalBool_true (hb ▸ hp)
def IntervalBool.isTrue : IntervalBool → Bool
  | .true => Bool.true
  | .false | .undetermined => Bool.false
theorem IntervalBool.eq_true_of_isTrue_eq_true {b : IntervalBool}
    (h : b.isTrue = Bool.true) : b = .true := by
  cases b <;> simp_all [IntervalBool.isTrue]
def IntervalBool.union : IntervalBool → IntervalBool → IntervalBool
  | .true, .true => .true
  | .false, .false => .false
  | _, _ => .undetermined
instance : Coarsen IntervalBool Prop where
  coarsen := IntervalBool.union
  mem_coarsen_left := by
    intro p s t hp
    cases s <;> cases t <;> simp_all [IntervalBool.union]
  mem_coarsen_right := by
    intro p s t hp
    cases s <;> cases t <;> simp_all [IntervalBool.union]
end IntervalBool
end Inclusion
namespace Inclusion
variable {α β : Type*}
structure DInterval (α : Type*) where
    lb : WithBot α
    ub : WithTop α
  deriving Inhabited
def DInterval.toSet [Preorder α] (I : DInterval α) : Set α := {a | I.lb ≤ a ∧ a ≤ I.ub}
instance [Preorder α] : ToSet (DInterval α) α := ⟨DInterval.toSet⟩
@[simp]
theorem DInterval.mem_def [Preorder α] {x : α} {I : DInterval α} :
    x ∈ I ↔ I.lb ≤ x ∧ x ≤ I.ub := Iff.rfl
def DInterval.map (I : DInterval α) (f : α → β) : DInterval β :=
  ⟨WithBot.map f I.lb, WithTop.map f I.ub⟩
theorem DInterval.map_map {γ : Type*} (I : DInterval α) (f : α → β) (g : β → γ) :
    (I.map f).map g = I.map (g ∘ f) := by
  simp [DInterval.map, WithBot.map_map, WithTop.map_map]
theorem DInterval.map_comp {γ : Type*} (I : DInterval α) (f : α → β) (g : β → γ) :
    I.map (g ∘ f) = (I.map f).map g := (I.map_map f g).symm
theorem DInterval.mem_map_iff [Preorder β] (f : α → β) {x : β} {I : DInterval α} :
    x ∈ I.map f ↔ (∀ a : α, I.lb = ↑a → f a ≤ x) ∧
      (∀ a : α, I.ub = ↑a → x ≤ f a) := by
  simp [DInterval.map, WithBot.le_coe_iff, WithTop.coe_le_iff,
    WithBot.map_eq_some_iff, WithTop.map_eq_some_iff]
def DInterval.univ (α : Type*) : DInterval α := ⟨⊥, ⊤⟩
instance [Preorder α] : Univ (DInterval α) α where
  univ := DInterval.univ α
  mem_univ _ := ⟨bot_le, le_top⟩
theorem DInterval.mem_map_univ [Preorder β] (f : α → β) (x : β) :
    x ∈ (DInterval.univ α).map f := ⟨bot_le, le_top⟩
def DInterval.singleton (a : α) : DInterval α := ⟨a, a⟩
theorem DInterval.mem_map_singleton [Preorder β] (a : α) (f : α → β) :
    f a ∈ (DInterval.singleton a).map f := ⟨le_rfl, le_rfl⟩
def DInterval.Icc (lb : WithBot α) (ub : WithTop α) : DInterval α := ⟨lb, ub⟩
theorem DInterval.mem_map_Icc [Preorder β] (f : α → β) {lb ub : α} {x : β}
    (hl : f lb ≤ x) (hu : x ≤ f ub) : x ∈ (DInterval.Icc lb ub).map f :=
  ⟨WithBot.coe_le_coe.mpr hl, WithTop.coe_le_coe.mpr hu⟩
theorem DInterval.map_lb_le [Preorder β] (f : α → β) {lb : α} {ub : WithTop α} {x : β}
    (hx : x ∈ (DInterval.Icc lb ub).map f) : f lb ≤ x :=
  WithBot.coe_le_coe.mp hx.1
theorem DInterval.le_map_ub [Preorder β] (f : α → β) {lb : WithBot α} {ub : α} {x : β}
    (hx : x ∈ (DInterval.Icc lb ub).map f) : x ≤ f ub :=
  WithTop.coe_le_coe.mp hx.2
def DInterval.Iic (ub : WithTop α) : DInterval α := ⟨⊥, ub⟩
def DInterval.Ici (lb : WithBot α) : DInterval α := ⟨lb, ⊤⟩
theorem DInterval.mem_Iic_of_le [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x ≤ y) (hy : y ∈ I) : x ∈ DInterval.Iic I.ub :=
  ⟨bot_le, (WithTop.coe_le_coe.mpr hxy).trans hy.2⟩
theorem DInterval.mem_Ici_of_le [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x ≤ y) (hx : x ∈ I) : y ∈ DInterval.Ici I.lb :=
  ⟨hx.1.trans (WithBot.coe_le_coe.mpr hxy), le_top⟩
theorem DInterval.mem_Icc_of_le [Preorder α] {a b x : α} {I J : DInterval α}
    (ha : a ∈ I) (hax : a ≤ x) (hxb : x ≤ b) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.Icc, WithBot.le_coe_iff, WithTop.coe_le_iff]
theorem DInterval.mem_Iic_of_lt [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x < y) (hy : y ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hxy.le hy
theorem DInterval.mem_Ici_of_lt [Preorder α] {x y : α} {I : DInterval α}
    (hxy : x < y) (hx : x ∈ I) : y ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hxy.le hx
theorem DInterval.mem_Ici_of_mem_Ici [Preorder α] {a x : α} {I : DInterval α}
    (hx : x ∈ Set.Ici a) (ha : a ∈ I) : x ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hx ha
theorem DInterval.mem_Ici_of_mem_Ioi [Preorder α] {a x : α} {I : DInterval α}
    (hx : x ∈ Set.Ioi a) (ha : a ∈ I) : x ∈ DInterval.Ici I.lb :=
  DInterval.mem_Ici_of_le hx.le ha
theorem DInterval.mem_Iic_of_mem_Iic [Preorder α] {b x : α} {I : DInterval α}
    (hx : x ∈ Set.Iic b) (hb : b ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hx hb
theorem DInterval.mem_Iic_of_mem_Iio [Preorder α] {b x : α} {I : DInterval α}
    (hx : x ∈ Set.Iio b) (hb : b ∈ I) : x ∈ DInterval.Iic I.ub :=
  DInterval.mem_Iic_of_le hx.le hb
theorem DInterval.mem_Icc_of_mem_Ico [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ico a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1 hx.2.le hb
theorem DInterval.mem_Icc_of_mem_Ioc [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ioc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1.le hx.2 hb
theorem DInterval.mem_Icc_of_mem_Icc [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Icc a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1 hx.2 hb
theorem DInterval.mem_Icc_of_mem_Ioo [Preorder α] {a b x : α} {I J : DInterval α}
    (hx : x ∈ Set.Ioo a b) (ha : a ∈ I) (hb : b ∈ J) :
    x ∈ DInterval.Icc I.lb J.ub :=
  DInterval.mem_Icc_of_le ha hx.1.le hx.2.le hb
def DInterval.inter [LinearOrder α] (I J : DInterval α) : DInterval α :=
  ⟨max I.lb J.lb, min I.ub J.ub⟩
instance [LinearOrder α] : Refine (DInterval α) α where
  refine := DInterval.inter
  mem_refine hs ht := ⟨max_le hs.1 ht.1, le_min hs.2 ht.2⟩
@[simp]
theorem DInterval.map_inter [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : DInterval α) :
    (I.inter J).map f = (I.map f).inter (J.map f) := by
  simp [f.monotone.withBot_map.map_max, f.monotone.withTop_map.map_min,
    DInterval.inter, DInterval.map]
theorem DInterval.inter_mem [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hxI : x ∈ I.map f) (hxJ : x ∈ J.map f) :
    x ∈ (I.inter J).map f := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.inter, max_le, le_min]
def DInterval.hull [LinearOrder α] (I J : DInterval α) : DInterval α :=
  ⟨min I.lb J.lb, max I.ub J.ub⟩
theorem DInterval.mem_hull_left [LinearOrder α] {x : α} {I J : DInterval α} (hx : x ∈ I) :
    x ∈ I.hull J := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.hull, min_le_left, le_max_left]
theorem DInterval.mem_hull_right [LinearOrder α] {x : α} {I J : DInterval α} (hx : x ∈ J) :
    x ∈ I.hull J := by
  grind [WithBot.some, WithTop.some, ← WithBot.coe_zero, ← WithTop.coe_zero, ← WithBot.none_eq_bot, ← WithTop.none_eq_top, WithBot.coe_le_coe, WithTop.coe_le_coe, = WithBot.coe_le_iff, = WithTop.le_coe_iff, OrderEmbedding.le_iff_le, = DInterval.mem_map_iff, DInterval.mem_def, DInterval.hull, min_le_right, le_max_right]
instance [LinearOrder α] : Coarsen (DInterval α) α where
  coarsen := DInterval.hull
  mem_coarsen_left := DInterval.mem_hull_left
  mem_coarsen_right := DInterval.mem_hull_right
@[simp]
theorem DInterval.map_hull [LinearOrder α] [LinearOrder β] (f : α ↪o β) (I J : DInterval α) :
    (I.hull J).map f = (I.map f).hull (J.map f) := by
  simp [f.monotone.withBot_map.map_min, f.monotone.withTop_map.map_max,
    DInterval.hull, DInterval.map]
theorem DInterval.hull_mem_left [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hx : x ∈ I.map f) : x ∈ (I.hull J).map f := by
  simpa using DInterval.mem_hull_left hx
theorem DInterval.hull_mem_right [LinearOrder α] [LinearOrder β] (f : α ↪o β)
    {x : β} {I J : DInterval α} (hx : x ∈ J.map f) : x ∈ (I.hull J).map f := by
  simpa using DInterval.mem_hull_right hx
def DInterval.add [Add α] (I J : DInterval α) : DInterval α where
  lb := match I.lb, J.lb with
    | some a, some b => some (a + b)
    | _, _ => ⊥
  ub := match I.ub, J.ub with
    | some a, some b => some (a + b)
    | _, _ => ⊤
@[simp]
theorem DInterval.add_lb [AddZero α] (I J : DInterval α) : (I.add J).lb = I.lb + J.lb := by
  rcases I with ⟨_ | il, iu⟩ <;> rcases J with ⟨_ | jl, ju⟩ <;> rfl
@[simp]
theorem DInterval.add_ub [AddZero α] (I J : DInterval α) : (I.add J).ub = I.ub + J.ub := by
  rcases I with ⟨il, _ | iu⟩ <;> rcases J with ⟨jl, _ | ju⟩ <;> rfl
theorem DInterval.add_mem [AddZero α] [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    x + y ∈ (I.add J).map f := by
  rw [DInterval.mem_map_iff] at hx hy ⊢
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [DInterval.add_lb, WithBot.add_eq_coe] at ha
    obtain ⟨b, c, hb, hc, rfl⟩ := ha
    rw [map_add]
    exact add_le_add (hx.1 b hb.symm) (hy.1 c hc.symm)
  · rw [DInterval.add_ub, WithTop.add_eq_coe] at ha
    obtain ⟨b, c, hb, hc, rfl⟩ := ha
    rw [map_add]
    exact add_le_add (hx.2 b hb.symm) (hy.2 c hc.symm)
def DInterval.neg [Neg α] (I : DInterval α) : DInterval α where
  lb := match I.ub with
    | some a => some (-a)
    | ⊤ => ⊥
  ub := match I.lb with
    | some a => some (-a)
    | ⊥ => ⊤
theorem DInterval.neg_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x : β} {I : DInterval α} (hx : x ∈ I.map f) : -x ∈ I.neg.map f := by
  rw [DInterval.mem_map_iff] at hx ⊢
  rcases I with ⟨_ | l, _ | u⟩ <;>
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
    simp only [DInterval.neg] at ha <;>
    first
    | exact absurd ha (by simp)
    | (obtain rfl := Option.some.inj ha
       first
       | (rw [map_neg]; exact neg_le_neg_iff.mpr (hx.2 _ rfl))
       | (rw [map_neg]; exact neg_le_neg_iff.mpr (hx.1 _ rfl)))
def DInterval.abs [Zero α] [Neg α] [LinearOrder α] (I : DInterval α) : DInterval α :=
  match I.lb with
  | some lb =>
    if 0 ≤ lb then
      I
    else
      match I.ub with
      | some ub => if ub ≤ 0 then  ⟨some (-ub), some (-lb)⟩ else ⟨0, some (max (-lb) ub)⟩
      | ⊤ => DInterval.Ici 0
  | ⊥ =>
    let lb := match I.ub with
      | some ub => if ub ≤ 0 then some (-ub) else 0
      | ⊤ => 0
    DInterval.Ici lb
def DInterval.sub [Sub α] (I J : DInterval α) : DInterval α where
  lb := match I.lb, J.ub with
    | some a, some b => some (a - b)
    | _, _ => ⊥
  ub := match I.ub, J.lb with
    | some a, some b => some (a - b)
    | _, _ => ⊤
theorem DInterval.sub_eq_add_neg [AddGroup α] (I J : DInterval α) : I.sub J = I.add J.neg := by
  rcases I with ⟨_ | il, _ | iu⟩ <;> rcases J with ⟨_ | jl, _ | ju⟩ <;>
    simp [DInterval.sub, DInterval.add, DInterval.neg, _root_.sub_eq_add_neg] <;> rfl
theorem DInterval.sub_mem [AddGroup α] [AddCommGroup β] [Preorder β] [IsOrderedAddMonoid β]
    (f : α →+ β) {x y : β} {I J : DInterval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x - y ∈ (I.sub J).map f := by
  rw [_root_.sub_eq_add_neg, DInterval.sub_eq_add_neg]
  exact DInterval.add_mem f hx (DInterval.neg_mem f hy)
-- 今回の長方形証明で使う有限区間では4端点の積の最小・最大を計算する。
-- 非有界な区間の結果を全区間としても包含性は保たれる。
def DInterval.mul [Mul α] [Zero α] [LinearOrder α] (I J : DInterval α) : DInterval α :=
  match I.lb, I.ub, J.lb, J.ub with
  | some a, some b, some c, some d =>
    .Icc (min (min (a * c) (a * d)) (min (b * c) (b * d)))
      (max (max (a * c) (a * d)) (max (b * c) (b * d)))
  | _, _, _, _ => DInterval.univ α

private theorem product_between_ends {a b x k : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a * k) (b * k) ≤ x * k ∧ x * k ≤ max (a * k) (b * k) := by
  rcases le_total 0 k with hk | hk
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right ha hk),
      (mul_le_mul_of_nonneg_right hb hk).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hb hk),
      (mul_le_mul_of_nonpos_right ha hk).trans (le_max_left _ _)⟩

private theorem product_between_corners {a b c d x y : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hl := product_between_ends (k := a) hc hd
  rw [mul_comm c a, mul_comm d a, mul_comm y a] at hl
  have hr := product_between_ends (k := b) hc hd
  rw [mul_comm c b, mul_comm d b, mul_comm y b] at hr
  have hm := product_between_ends (k := y) ha hb
  exact ⟨(le_min ((min_le_left _ _).trans hl.1) ((min_le_right _ _).trans hr.1)).trans hm.1,
    hm.2.trans (max_le (hl.2.trans (le_max_left _ _)) (hr.2.trans (le_max_right _ _)))⟩

def DInterval.mul_mem [Mul α] [Zero α] [LinearOrder α] (f : α ↪o ℝ) (_map_zero : f 0 = 0)
    (map_mul : ∀ a b, f (a * b) = f a * f b) {x y : ℝ} {I J : DInterval α}
    (hx : x ∈ I.map f) (hy : y ∈ J.map f) : x * y ∈ (I.mul J).map f := by
  rcases I with ⟨_ | a, _ | b⟩ <;> rcases J with ⟨_ | c, _ | d⟩ <;>
    try exact DInterval.mem_map_univ f _
  have ha : f a ≤ x := WithBot.coe_le_coe.mp hx.1
  have hb : x ≤ f b := WithTop.coe_le_coe.mp hx.2
  have hc : f c ≤ y := WithBot.coe_le_coe.mp hy.1
  have hd : y ≤ f d := WithTop.coe_le_coe.mp hy.2
  have H := product_between_corners ha hb hc hd
  change x * y ∈ (DInterval.Icc
    (min (min (a * c) (a * d)) (min (b * c) (b * d)))
    (max (max (a * c) (a * d)) (max (b * c) (b * d)))).map f
  apply DInterval.mem_map_Icc f
  · simpa only [f.monotone.map_min, map_mul] using H.1
  · simpa only [f.monotone.map_max, map_mul] using H.2
def DInterval.pow [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    (I : DInterval α) (n : ℕ) : DInterval α :=
  if n = 0 then
    DInterval.singleton 1
  else if n % 2 = 1 || 0 ≤ I.lb then
    I.map (· ^ n)
  else if I.ub ≤ 0 then
    let lb := match I.ub with | some ub => some (ub ^ n) | ⊤ => ⊥
    let ub := match I.lb with | some lb => some (lb ^ n) | ⊥ => ⊤
    ⟨lb, ub⟩
  else
    let ub := match I.lb, I.ub with
      | some lb, some ub => some (max (-lb) ub ^ n)
      | _, _ => ⊤
    ⟨0, ub⟩
theorem Even.pow_le_pow_of_nonpos {β : Type*} [Ring β] [LinearOrder β] [IsStrictOrderedRing β]
    {n : ℕ} (hn : Even n) {a b : β} (ha : a ≤ 0) (hab : b ≤ a) : a ^ n ≤ b ^ n := by
  rw [← hn.pow_abs a, ← hn.pow_abs b]
  refine pow_le_pow_left₀ (abs_nonneg a) ?_ n
  rw [abs_of_nonpos ha, abs_of_nonpos (hab.trans ha)]
  exact neg_le_neg hab
def DInterval.pow_mem [Pow α ℕ] [Zero α] [One α] [Neg α] [LinearOrder α]
    [Ring β] [LinearOrder β] [IsStrictOrderedRing β] (f : α ↪o β)
    (map_zero : f 0 = 0) (map_one : f 1 = 1) (map_neg : ∀ a, f (-a) = -f a)
    (map_pow : ∀ a n, f (a ^ n) = f a ^ n) (n : ℕ) {x : β} {I : DInterval α}
    (hx : x ∈ I.map f) : x ^ n ∈ (I.pow n).map f := by
  have ⟨hl, hu⟩ := (DInterval.mem_map_iff f).mp hx
  unfold DInterval.pow
  split_ifs with h0 hsign hneg
  · simp [h0, DInterval.singleton, DInterval.map, map_one]
  · simp only [DInterval.map_map, DInterval.mem_map_iff, Function.comp_apply, map_pow]
    obtain hn | hpos : Odd n ∨ 0 ≤ I.lb := by simpa [Nat.odd_iff] using hsign
    · simpa [hn.pow_le_pow] using And.intro hl hu
    · have hx0 : 0 ≤ x := by simpa [map_zero] using (f.monotone.withBot_map hpos).trans hx.1
      constructor <;> intro a ha
      · apply pow_le_pow_left₀ _ (hl _ ha) n
        simpa [ha, map_zero] using f.monotone.withBot_map hpos
      · exact pow_le_pow_left₀ hx0 (hu _ ha) n
  all_goals obtain ⟨hn, _⟩ : Even n ∧ ¬0 ≤ I.lb := (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsign; exact ⟨Nat.even_iff.mpr (by omega), hsign.2⟩)
  · obtain ⟨ub, hub, hub0⟩ := WithTop.le_coe_iff.mp hneg
    have hub0 : f ub ≤ 0 := by simpa [map_zero] using f.monotone hub0
    constructor
    · have H := Even.pow_le_pow_of_nonpos hn hub0 (hu _ hub)
      simp [hub, DInterval.map, WithBot.some_eq_coe, map_pow]
      exact_mod_cast H
    · cases h : I.lb with
      | bot => exact le_top
      | coe lb =>
        have H := Even.pow_le_pow_of_nonpos hn ((hu _ hub).trans hub0) (hl _ h)
        simp [DInterval.map, WithTop.some_eq_coe, map_pow]
        exact_mod_cast H
  · constructor
    · have h0x : (0 : β) ≤ x ^ n := hn.pow_nonneg x
      simp only [DInterval.map]
      rw [show (0 : WithBot α) = ((0 : α) : WithBot α) from rfl, WithBot.map_coe, map_zero]
      exact WithBot.coe_le_coe.mpr h0x
    · rcases I with ⟨_ | lb, _ | ub⟩ <;> try exact le_top
      apply WithTop.coe_le_coe.mpr
      rw [map_pow, f.monotone.map_max, map_neg, ← hn.pow_abs x]
      apply pow_le_pow_left₀ (abs_nonneg x)
      rw [abs_le']
      simp [hl _ rfl, hu _ rfl]
def DInterval.orderRelFalse (r : α → α → Prop) [DecidableRel r]
    (I J : DInterval α) : IntervalBool :=
  match I.lb, J.ub with
  | some il, some ju => if r il ju then .undetermined else .false
  | _, _ => .undetermined
def DInterval.orderRelFalse_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ DInterval.orderRelFalse r I J := by
  rcases I with ⟨_ | il, iu⟩
  · simp [DInterval.orderRelFalse]
  rcases J with ⟨jl, _ | ju⟩
  · simp [DInterval.orderRelFalse]
  dsimp [DInterval.orderRelFalse]
  split_ifs with h
  · simp
  · exact IntervalBool.mem_false fun hxy ↦ h <| f.map_rel_iff.mp <|
      trans (DInterval.map_lb_le f hx) (trans hxy (DInterval.le_map_ub f hy))
def DInterval.orderRel (r : α → α → Prop) [DecidableRel r]
    (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if r iu jl then
        .true
      else
        DInterval.orderRelFalse r I J
  | _, _ => DInterval.orderRelFalse r I J
theorem DInterval.orderRel_mem [Preorder β] {r : α → α → Prop} {s : β → β → Prop}
    [DecidableRel r] [Trans (· ≤ ·) s s] [Trans s (· ≤ ·) s] (f : r ↪r s)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    s x y ∈ DInterval.orderRel r I J := by
  have hFalse := DInterval.orderRelFalse_mem f hx hy
  rcases I with ⟨il, _ | iu⟩
  · exact hFalse
  rcases J with ⟨_ | jl, ju⟩
  · exact hFalse
  dsimp [DInterval.orderRel]
  split_ifs with h
  · apply IntervalBool.mem_true
    exact trans (DInterval.le_map_ub f hx) <| trans (f.map_rel_iff.mpr h) (DInterval.map_lb_le f hy)
  · exact hFalse
def DInterval.le [LE α] [DecidableLE α] (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if iu ≤ jl then .true
      else
        match I.lb, J.ub with
        | some il, some ju => if il ≤ ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | some il, some ju => if il ≤ ju then .undetermined else .false
      | _, _ => .undetermined
theorem DInterval.le_mem [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x ≤ y) ∈ I.le J :=
  DInterval.orderRel_mem f hx hy
def DInterval.lt [LT α] [DecidableLT α] (I J : DInterval α) : IntervalBool :=
  match I.ub, J.lb with
  | some iu, some jl =>
      if iu < jl then .true
      else
        match I.lb, J.ub with
        | some il, some ju => if il < ju then .undetermined else .false
        | _, _ => .undetermined
  | _, _ =>
      match I.lb, J.ub with
      | some il, some ju => if il < ju then .undetermined else .false
      | _, _ => .undetermined
theorem DInterval.lt_mem [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x < y) ∈ I.lt J :=
  DInterval.orderRel_mem f.ltEmbedding hx hy
def DInterval.eq [LE α] [DecidableLE α] (I J : DInterval α) : IntervalBool :=
  (I.le J).and (J.le I)
theorem DInterval.eq_mem [Preorder α] [PartialOrder β] [DecidableLE α] (f : α ↪o β)
    {x y : β} {I J : DInterval α} (hx : x ∈ I.map f) (hy : y ∈ J.map f) :
    (x = y) ∈ I.eq J := by
  apply ToSet.mem_of_eq_of_mem (propext le_antisymm_iff)
  exact IntervalBool.and_mem (DInterval.le_mem f hx hy) (DInterval.le_mem f hy hx)
theorem DInterval.mem_Ici [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a x : β} {I J : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ici a) ∈ I.le J := DInterval.le_mem f ha hx
theorem DInterval.mem_Ioi [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a x : β} {I J : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f) :
    (x ∈ Set.Ioi a) ∈ I.lt J := DInterval.lt_mem f ha hx
theorem DInterval.mem_Iic [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {b x : β} {I J : DInterval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iic b) ∈ I.le J := DInterval.le_mem f hx hb
theorem DInterval.mem_Iio [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {b x : β} {I J : DInterval α} (hx : x ∈ I.map f) (hb : b ∈ J.map f) :
    (x ∈ Set.Iio b) ∈ I.lt J := DInterval.lt_mem f hx hb
theorem DInterval.mem_Icc [Preorder α] [Preorder β] [DecidableLE α] (f : α ↪o β)
    {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  IntervalBool.and_mem (DInterval.le_mem f ha hx) (DInterval.le_mem f hx hb)
theorem DInterval.mem_Ico [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  IntervalBool.and_mem (DInterval.le_mem f ha hx) (DInterval.lt_mem f hx hb)
theorem DInterval.mem_Ioc [Preorder α] [Preorder β] [DecidableLE α] [DecidableLT α]
    (f : α ↪o β) {a b x : β} {I J K : DInterval α}
    (ha : a ∈ I.map f) (hx : x ∈ J.map f) (hb : b ∈ K.map f) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  IntervalBool.and_mem (DInterval.lt_mem f ha hx) (DInterval.le_mem f hx hb)
theorem DInterval.mem_Ioo [Preorder α] [Preorder β] [DecidableLT α] (f : α ↪o β)
    {a b x : β} {I J K : DInterval α} (ha : a ∈ I.map f) (hx : x ∈ J.map f)
    (hb : b ∈ K.map f) : (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  IntervalBool.and_mem (DInterval.lt_mem f ha hx) (DInterval.lt_mem f hx hb)
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
instance instToSetIntervalDyadicReal : ToSet (DInterval Dyadic) ℝ where
  toSet I := (I.map Dyadic.toReal).toSet
instance : Univ (DInterval Dyadic) ℝ where
  univ := DInterval.univ Dyadic
  mem_univ := DInterval.mem_map_univ Dyadic.toReal
instance : Refine (DInterval Dyadic) ℝ where
  refine := DInterval.inter
  mem_refine := DInterval.inter_mem Dyadic.toRealOrderEmbedding
instance : Coarsen (DInterval Dyadic) ℝ where
  coarsen := DInterval.hull
  mem_coarsen_left := DInterval.hull_mem_left Dyadic.toRealOrderEmbedding
  mem_coarsen_right := DInterval.hull_mem_right Dyadic.toRealOrderEmbedding
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
def midpoint (a b : Dyadic) : Dyadic :=
  match a + b with
  | .zero => .zero
  | .ofOdd n k hn => .ofOdd n (k + 1) hn
def binarySplitMap {Iβ β : Type*} [ToSet Iβ β] [Coarsen Iβ β] :
    ℕ → DInterval Dyadic → (DInterval Dyadic → Iβ) → Iβ
  | 0, I, F => F I
  | n + 1, I, F =>
      match I with
      | ⟨some l, some u⟩ =>
          let m := midpoint l u
          Coarsen.coarsen β (binarySplitMap n ⟨l, m⟩ F) (binarySplitMap n ⟨m, u⟩ F)
      | _ => F I
theorem mem_binarySplitMap {Iβ β : Type*} [ToSet Iβ β] [Coarsen Iβ β]
    (n : ℕ) {I : DInterval Dyadic} {F : DInterval Dyadic → Iβ} {y : β} {r : ℝ}
    (hr : r ∈ I) (hy : ∀ J, r ∈ J → y ∈ F J) : y ∈ binarySplitMap n I F := by
  induction n generalizing I with
  | zero => exact hy I hr
  | succ n ih => match I with
    | ⟨some l, some u⟩ =>
      let m := midpoint l u
      by_cases hl : r ≤ Dyadic.toReal m
      · exact Coarsen.mem_coarsen_left (ih ⟨hr.1, WithTop.coe_le_coe.mpr hl⟩)
      · exact Coarsen.mem_coarsen_right (ih ⟨WithBot.coe_le_coe.mpr (le_of_not_ge hl), hr.2⟩)
    | ⟨⊥, ⊤⟩ | ⟨⊥, some u⟩ | ⟨some l, ⊤⟩ => exact hy _ hr
def binarySplit (n : ℕ) : Cover (DInterval Dyadic) ℝ where
  coverMap := binarySplitMap n
  mem_coverMap := mem_binarySplitMap n
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
theorem mem_iff_mem_map {x : ℝ} {I : DInterval Dyadic} : x ∈ I ↔ x ∈ I.map Dyadic.toReal :=
  Iff.rfl
section Constants
theorem natCast_mem (n : ℕ) : (n : ℝ) ∈ DInterval.singleton (n : Dyadic) := by
  simpa [mem_iff_mem_map] using DInterval.mem_map_singleton (n : Dyadic) Dyadic.toReal
theorem ofNat_mem (n : ℕ) : (OfNat.ofNat n : ℝ) ∈ DInterval.singleton (n : Dyadic) := by
  rw [Semiring.toGrindSemiring_ofNat]
  exact natCast_mem n
theorem intCast_mem (z : ℤ) : (z : ℝ) ∈ DInterval.singleton (z : Dyadic) := by
  simpa [mem_iff_mem_map] using DInterval.mem_map_singleton (z : Dyadic) Dyadic.toReal
end Constants
section Arithmetic
theorem add_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x + y ∈ I.add J :=
  DInterval.add_mem Dyadic.toRealAddMonoidHom hx hy
theorem neg_mem {x : ℝ} {I : DInterval Dyadic} (hx : x ∈ I) : -x ∈ I.neg :=
  DInterval.neg_mem Dyadic.toRealAddMonoidHom hx
theorem sub_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x - y ∈ I.sub J :=
  DInterval.sub_mem Dyadic.toRealAddMonoidHom hx hy
theorem mul_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ I.mul J :=
  DInterval.mul_mem Dyadic.toRealOrderEmbedding (map_zero Dyadic.toRealAddMonoidHom)
    Dyadic.toReal_mul hx hy
theorem pow_mem (n : ℕ) {x : ℝ} {I : DInterval Dyadic} (hx : x ∈ I) : x ^ n ∈ I.pow n :=
  DInterval.pow_mem Dyadic.toRealOrderEmbedding (map_zero Dyadic.toRealAddMonoidHom)
    (by exact map_one (Rat.castHom ℝ)) (map_neg Dyadic.toRealAddMonoidHom) Dyadic.toReal_pow n hx
end Arithmetic
section Props
theorem le_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x ≤ y) ∈ I.le J :=
  DInterval.le_mem Dyadic.toRealOrderEmbedding hx hy
theorem lt_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x < y) ∈ I.lt J :=
  DInterval.lt_mem Dyadic.toRealOrderEmbedding hx hy
theorem eq_mem {x y : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hy : y ∈ J) :
    (x = y) ∈ I.eq J :=
  DInterval.eq_mem Dyadic.toRealOrderEmbedding hx hy
theorem mem_Ici {a x : ℝ} {I J : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) :
    (x ∈ Set.Ici a) ∈ I.le J :=
  DInterval.mem_Ici Dyadic.toRealOrderEmbedding ha hx
theorem mem_Ioi {a x : ℝ} {I J : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) :
    (x ∈ Set.Ioi a) ∈ I.lt J :=
  DInterval.mem_Ioi Dyadic.toRealOrderEmbedding ha hx
theorem mem_Iic {b x : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hb : b ∈ J) :
    (x ∈ Set.Iic b) ∈ I.le J :=
  DInterval.mem_Iic Dyadic.toRealOrderEmbedding hx hb
theorem mem_Iio {b x : ℝ} {I J : DInterval Dyadic} (hx : x ∈ I) (hb : b ∈ J) :
    (x ∈ Set.Iio b) ∈ I.lt J :=
  DInterval.mem_Iio Dyadic.toRealOrderEmbedding hx hb
theorem mem_Icc {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Icc a b) ∈ (I.le J).and (J.le K) :=
  DInterval.mem_Icc Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ico {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ico a b) ∈ (I.le J).and (J.lt K) :=
  DInterval.mem_Ico Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ioc {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ioc a b) ∈ (I.lt J).and (J.le K) :=
  DInterval.mem_Ioc Dyadic.toRealOrderEmbedding ha hx hb
theorem mem_Ioo {a b x : ℝ} {I J K : DInterval Dyadic} (ha : a ∈ I) (hx : x ∈ J) (hb : b ∈ K) :
    (x ∈ Set.Ioo a b) ∈ (I.lt J).and (J.lt K) :=
  DInterval.mem_Ioo Dyadic.toRealOrderEmbedding ha hx hb
end Props
end IntervalDyadicReal
end Inclusion
namespace Inclusion
namespace IntervalDyadicReal
def rat (x : ℚ) (prec : ℕ) : DInterval Dyadic :=
  let lower := x.toDyadic prec
  let upper := if lower.toRat = x then lower else lower + Dyadic.step prec
  DInterval.Icc lower upper
theorem ratCast_mem (q : ℚ) (prec : ℕ) : (q : ℝ) ∈ rat q prec := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · exact Rat.cast_le.mpr Rat.toRat_toDyadic_le
  · split_ifs with h
    · rw [Dyadic.toReal, h]
    · rw [← Dyadic.ofIntWithPrec_one]
      exact Rat.cast_lt.mpr Rat.lt_toRat_toDyadic_add |>.le
def natDiv (m d prec : ℕ) : DInterval Dyadic :=
  let scaled := m <<< prec
  let quotient := scaled / d
  let lower := Dyadic.ofIntWithPrec quotient prec
  let upper := if quotient * d = scaled then lower else lower + Dyadic.step prec
  DInterval.Icc lower upper
theorem natDiv_eq_rat (m : ℕ) {d : ℕ} (prec : ℕ) (hd : 0 < d) :
    natDiv m d prec = rat (mkRat m d) prec := by
  rw [natDiv, rat]
  congr 2 <;>
    simp [Rat.toDyadic_mkRat, Dyadic.toRat_ofIntWithPrec_eq_mkRat, Rat.mkRat_eq_iff,
      Int.shiftLeft_eq, Nat.shiftLeft_eq, hd.ne']
  norm_cast
theorem natDiv_mem (m : ℕ) {d : ℕ} (prec : ℕ) (hd : 0 < d) :
    (m : ℝ) / d ∈ natDiv m d prec := by
  rw [natDiv_eq_rat m prec hd]
  simpa [Rat.cast_mkRat_of_ne_zero, hd.ne'] using ratCast_mem (mkRat m d) prec
def scientific (m : ℕ) (s : Bool) (e prec : ℕ) : DInterval Dyadic :=
  if s then
    natDiv m (10 ^ e) prec
  else
    DInterval.singleton (m * (10 : Dyadic) ^ e)
theorem scientific_mem (m : ℕ) (s : Bool) (e prec : ℕ) :
    (OfScientific.ofScientific (α := ℝ) m s e) ∈ scientific m s e prec := by
  cases s
  · simpa [scientific, NNRatCast.ofScientific_eq_ite, mem_iff_mem_map] using
      DInterval.mem_map_singleton (m * (10 : Dyadic) ^ e) Dyadic.toReal
  · simpa [scientific, NNRatCast.ofScientific_eq_ite] using
      natDiv_mem m prec (Nat.pow_pos (by decide : 0 < 10))
end IntervalDyadicReal
end Inclusion
section
open scoped BigOperators
namespace EHP
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)
theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩
def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)
def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)
def taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y| ≤ 1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)| ≤
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ) ≠ x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)
theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))
theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ ≤ sinTaylor n y) (hb : sinTaylor n y ≤ b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ e)
    (hδ : |x - y| ≤ δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith
theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ ≤ cosTaylor n y) (hb : cosTaylor n y ≤ b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ e)
    (hδ : |x - y| ≤ δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith
end EHP
end
section
namespace EHP
theorem pi_grid_center_error :
    |Real.pi / 256 - (314159265358979323846 : ℝ) / 25600000000000000000000| ≤
      1 / 10000000000000000000000 := by
  rw [abs_le]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
theorem sin_pi_div_256_enclosure :
    Real.sin (Real.pi / 256) ∈ Set.Icc
      ((14148120384212744 : ℝ) / 1152921504606846976)
      ((14148120384212745 : ℝ) / 1152921504606846976) := by
  apply sin_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [sinTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [sinTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [Nat.factorial]
  · exact pi_grid_center_error
theorem cos_pi_div_256_enclosure :
    Real.cos (Real.pi / 256) ∈ Set.Icc
      ((1152834691737939371 : ℝ) / 1152921504606846976)
      ((1152834691737939372 : ℝ) / 1152921504606846976) := by
  apply cos_mem_of_taylor_center 8 _
    ((314159265358979323846 : ℝ) / 25600000000000000000000) _ _
    (1 / 10000000000000000000000) (1 / 10000000000000000000000)
  · norm_num [cosTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [cosTaylor, Finset.sum_range_succ, trigZeroCoeff, Nat.factorial]
  · norm_num [Nat.factorial]
  · exact pi_grid_center_error
end EHP
end
section
open Inclusion
namespace EHP
def sineStepEnclosure : DInterval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 14148120384212744 60)
    (Dyadic.ofIntWithPrec 14148120384212745 60)
def cosineStepEnclosure : DInterval Dyadic :=
  .Icc (Dyadic.ofIntWithPrec 1152834691737939371 60)
    (Dyadic.ofIntWithPrec 1152834691737939372 60)
def sineStepEnclosure_correct : Real.sin (Real.pi / 256) ∈ sineStepEnclosure := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · convert sin_pi_div_256_enclosure.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert sin_pi_div_256_enclosure.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
def cosineStepEnclosure_correct : Real.cos (Real.pi / 256) ∈ cosineStepEnclosure := by
  apply DInterval.mem_map_Icc Dyadic.toReal
  · convert cos_pi_div_256_enclosure.1 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
  · convert cos_pi_div_256_enclosure.2 using 1
    norm_num [Dyadic.toReal, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]
end EHP
end
section
open Inclusion
namespace EHP
structure ComplexDyadicInterval where
  re : DInterval Dyadic
  im : DInterval Dyadic
namespace ComplexDyadicInterval
def Contains (I : ComplexDyadicInterval) (z : ℂ) : Prop := z.re ∈ I.re ∧ z.im ∈ I.im
def mul (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im), (I.re.mul J.im).add (I.im.mul J.re)⟩
def conjugate (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re, I.im.neg⟩
theorem mul_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.mul J).Contains (z * w) := by
  simp only [Contains, mul, Complex.mul_re, Complex.mul_im]
  exact ⟨IntervalDyadicReal.sub_mem (IntervalDyadicReal.mul_mem hz.1 hw.1)
      (IntervalDyadicReal.mul_mem hz.2 hw.2),
    IntervalDyadicReal.add_mem (IntervalDyadicReal.mul_mem hz.1 hw.2)
      (IntervalDyadicReal.mul_mem hz.2 hw.1)⟩
theorem conjugate_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.conjugate.Contains (star z) :=
  ⟨hz.1, IntervalDyadicReal.neg_mem hz.2⟩
end ComplexDyadicInterval
end EHP
end
section
open Inclusion
namespace EHP
def rationalSqrtLower (x : ℚ) (prec : ℕ) : ℚ :=
  (Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) / (2 : ℚ) ^ prec
def rationalSqrtUpper (x : ℚ) (prec : ℕ) : ℚ :=
  ((Nat.sqrt ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊ : ℚ) + 1) / (2 : ℚ) ^ prec
def rationalSqrt_bounds (x : ℚ) (hx : 0 ≤ x) (prec : ℕ) :
    (rationalSqrtLower x prec : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) ≤ (rationalSqrtUpper x prec : ℝ) := by
  let N := ⌊x * ((2 : ℚ) ^ prec) ^ 2⌋₊
  let m := Nat.sqrt N
  let S : ℝ := (2 : ℝ) ^ prec
  have hS : 0 < S := by dsimp [S]; positivity
  have hN : (N : ℝ) ≤ (x : ℝ) * S ^ 2 := by
    have H : (N : ℚ) ≤ x * ((2 : ℚ) ^ prec) ^ 2 :=
      Nat.floor_le (mul_nonneg hx (sq_nonneg ((2 : ℚ) ^ prec)))
    have H' : ((N : ℚ) : ℝ) ≤ ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) := Rat.cast_le.mpr H
    simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using H'
  have hN' : (x : ℝ) * S ^ 2 < (N : ℝ) + 1 := by
    have H : x * ((2 : ℚ) ^ prec) ^ 2 < (N : ℚ) + 1 :=
      Nat.lt_floor_add_one (x * ((2 : ℚ) ^ prec) ^ (2 : ℕ))
    have H' : ((x * ((2 : ℚ) ^ prec) ^ 2 : ℚ) : ℝ) < (((N : ℚ) + 1 : ℚ) : ℝ) := Rat.cast_lt.mpr H
    simpa only [S, Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_one] using H'
  have hm : (m : ℝ) ^ 2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hm' : (N : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.succ_le_succ_sqrt' N
  constructor
  · simp only [rationalSqrtLower, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    change (m : ℝ) / S ≤ Real.sqrt (x : ℝ)
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hS)]
    exact hm.trans hN
  · simp only [rationalSqrtUpper, Rat.cast_div, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
    change Real.sqrt (x : ℝ) ≤ ((m : ℝ) + 1) / S
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hS)]
    exact hN'.le.trans hm'
def sqrtDyadicInterval (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      .Icc (IntervalDyadicReal.rat (rationalSqrtLower (max 0 lo.toRat) prec) prec).lb
        (IntervalDyadicReal.rat (rationalSqrtUpper (max 0 hi.toRat) prec) prec).ub
  | _, _ => .univ _
theorem sqrt_nonnegative_clamp (x : ℝ) : Real.sqrt (max 0 x) = Real.sqrt x := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx), Real.sqrt_zero,
      Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
def sqrtDyadicInterval_correct (I : DInterval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : Real.sqrt x ∈ sqrtDyadicInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hlo := (rationalSqrt_bounds (max 0 lo.toRat) (le_max_left _ _) prec).1
      have hhi := (rationalSqrt_bounds (max 0 hi.toRat) (le_max_left _ _) prec).2
      have hmaxlo : Real.sqrt ((max 0 lo.toRat : ℚ) : ℝ) = Real.sqrt lo.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact sqrt_nonnegative_clamp _
      have hmaxhi : Real.sqrt ((max 0 hi.toRat : ℚ) : ℝ) = Real.sqrt hi.toReal := by
        simp only [Rat.cast_max, Rat.cast_zero]
        exact sqrt_nonnegative_clamp _
      rw [hmaxlo] at hlo
      rw [hmaxhi] at hhi
      have hl := hlo.trans (Real.sqrt_le_sqrt hb.1)
      have hh := (Real.sqrt_le_sqrt hb.2).trans hhi
      exact DInterval.mem_Icc_of_le
        (IntervalDyadicReal.ratCast_mem (rationalSqrtLower (max 0 lo.toRat) prec) prec)
        hl hh
        (IntervalDyadicReal.ratCast_mem (rationalSqrtUpper (max 0 hi.toRat) prec) prec)
end EHP
end
section
open Inclusion
namespace EHP
def positiveInverseInterval (I : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  match I.lb, I.ub with
  | some lo, some hi =>
      if 0 < lo.toRat then
        .Icc (IntervalDyadicReal.rat hi.toRat⁻¹ prec).lb
          (IntervalDyadicReal.rat lo.toRat⁻¹ prec).ub
      else .univ _
  | _, _ => .univ _
def positiveInverseInterval_correct (I : DInterval Dyadic) (prec : ℕ) (x : ℝ)
    (hx : x ∈ I) : x⁻¹ ∈ positiveInverseInterval I prec := by
  rcases I with ⟨lo, hi⟩
  cases lo with
  | bot => exact DInterval.mem_map_univ Dyadic.toReal _
  | coe lo =>
    cases hi with
    | top => exact DInterval.mem_map_univ Dyadic.toReal _
    | coe hi =>
      have hb : lo.toReal ≤ x ∧ x ≤ hi.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      dsimp only [positiveInverseInterval]
      split_ifs with hpos
      · have hlo : 0 < lo.toReal := Rat.cast_pos.mpr hpos
        have hxpos : 0 < x := hlo.trans_le hb.1
        have hlow : ((hi.toRat⁻¹ : ℚ) : ℝ) ≤ x⁻¹ := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hxpos hb.2
        have hupp : x⁻¹ ≤ ((lo.toRat⁻¹ : ℚ) : ℝ) := by
          rw [Rat.cast_inv]
          exact inv_anti₀ hlo hb.1
        exact DInterval.mem_Icc_of_le
          (IntervalDyadicReal.ratCast_mem hi.toRat⁻¹ prec) hlow hupp
          (IntervalDyadicReal.ratCast_mem lo.toRat⁻¹ prec)
      · exact DInterval.mem_map_univ Dyadic.toReal _
end EHP
end
section
open Inclusion
namespace EHP.ComplexDyadicInterval
def add (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.add J.re, I.im.add J.im⟩
def sub (I J : ComplexDyadicInterval) : ComplexDyadicInterval :=
  ⟨I.re.sub J.re, I.im.sub J.im⟩
def neg (I : ComplexDyadicInterval) : ComplexDyadicInterval := ⟨I.re.neg, I.im.neg⟩
def real (I : DInterval Dyadic) : ComplexDyadicInterval := ⟨I, .singleton 0⟩
def scale (I : ComplexDyadicInterval) (a : DInterval Dyadic) : ComplexDyadicInterval :=
  ⟨a.mul I.re, a.mul I.im⟩
def norm (I : ComplexDyadicInterval) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval ((I.re.pow 2).add (I.im.pow 2)) prec
theorem add_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.add J).Contains (z + w) :=
  ⟨IntervalDyadicReal.add_mem hz.1 hw.1, IntervalDyadicReal.add_mem hz.2 hw.2⟩
theorem sub_correct (I J : ComplexDyadicInterval) (z w : ℂ)
    (hz : I.Contains z) (hw : J.Contains w) : (I.sub J).Contains (z - w) :=
  ⟨IntervalDyadicReal.sub_mem hz.1 hw.1, IntervalDyadicReal.sub_mem hz.2 hw.2⟩
theorem neg_correct (I : ComplexDyadicInterval) (z : ℂ)
    (hz : I.Contains z) : I.neg.Contains (-z) :=
  ⟨IntervalDyadicReal.neg_mem hz.1, IntervalDyadicReal.neg_mem hz.2⟩
theorem real_correct (I : DInterval Dyadic) (x : ℝ) (hx : x ∈ I) :
    (real I).Contains (x : ℂ) := by
  refine ⟨hx, ?_⟩
  change (0 : ℝ) ∈ (DInterval.singleton (0 : Dyadic)).map Dyadic.toReal
  convert DInterval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1 <;> norm_num [Dyadic.toReal]
theorem parts_correct (I J : DInterval Dyadic) (x y : ℝ) (hx : x ∈ I) (hy : y ∈ J) :
    (ComplexDyadicInterval.mk I J).Contains ((x : ℂ) + Complex.I * (y : ℂ)) := by
  simpa only [Contains, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, sub_zero, add_zero, zero_add] using And.intro hx hy
theorem scale_correct (I : ComplexDyadicInterval) (J : DInterval Dyadic) (z : ℂ) (x : ℝ)
    (hz : I.Contains z) (hx : x ∈ J) : (I.scale J).Contains ((x : ℂ) * z) := by
  simpa only [Contains, scale, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] using
    And.intro (IntervalDyadicReal.mul_mem hx hz.1) (IntervalDyadicReal.mul_mem hx hz.2)
theorem norm_correct (I : ComplexDyadicInterval) (z : ℂ) (hz : I.Contains z) (prec : ℕ) :
    ‖z‖ ∈ I.norm prec := by
  have H := sqrtDyadicInterval_correct ((I.re.pow 2).add (I.im.pow 2)) prec
    (z.re ^ 2 + z.im ^ 2)
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.pow_mem 2 hz.1)
      (IntervalDyadicReal.pow_mem 2 hz.2))
  have hs : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm
  rw [hs, Real.sqrt_sq (norm_nonneg z)] at H
  exact H
end EHP.ComplexDyadicInterval
end
section
open Inclusion
namespace EHP
def dyadicEnclosureCheck (I : DInterval Dyadic) (lo hi : Dyadic) : Bool :=
  match I.lb, I.ub with
  | some a, some b => decide (lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat)
  | _, _ => false
theorem dyadicEnclosureCheck_sound (I : DInterval Dyadic) (lo hi : Dyadic)
    (hcheck : dyadicEnclosureCheck I lo hi = true) (x : ℝ) (hx : x ∈ I) :
    x ∈ (DInterval.Icc lo hi : DInterval Dyadic) := by
  rcases I with ⟨a, b⟩
  cases a with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe a =>
    cases b with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe b =>
      have hab : a.toReal ≤ x ∧ x ≤ b.toReal := by
        simpa only [IntervalDyadicReal.mem_iff_mem_map, DInterval.mem_def, DInterval.map,
          WithBot.map_coe, WithTop.map_coe, WithBot.coe_le_coe, WithTop.coe_le_coe] using hx
      have hc : lo.toRat ≤ a.toRat ∧ b.toRat ≤ hi.toRat := of_decide_eq_true hcheck
      exact DInterval.mem_map_Icc Dyadic.toReal
        ((Rat.cast_le.mpr hc.1).trans hab.1) (hab.2.trans (Rat.cast_le.mpr hc.2))
def intervalEnclosureCheck (I J : DInterval Dyadic) : Bool :=
  match J.lb, J.ub with
  | some lo, some hi => dyadicEnclosureCheck I lo hi
  | _, _ => false
theorem intervalEnclosureCheck_sound (I J : DInterval Dyadic)
    (hcheck : intervalEnclosureCheck I J = true) (x : ℝ) (hx : x ∈ I) : x ∈ J := by
  rcases J with ⟨lo, hi⟩
  cases lo with
  | bot => exact False.elim (Bool.false_ne_true hcheck)
  | coe lo =>
    cases hi with
    | top => exact False.elim (Bool.false_ne_true hcheck)
    | coe hi => exact dyadicEnclosureCheck_sound I lo hi hcheck x hx
end EHP
end
section
open Inclusion
namespace EHP
def trigWitnessStepCheck (a b : DInterval Dyadic × DInterval Dyadic) : Bool :=
  intervalEnclosureCheck ((a.1.mul cosineStepEnclosure).add (a.2.mul sineStepEnclosure)) b.1 &&
  intervalEnclosureCheck ((a.2.mul cosineStepEnclosure).sub (a.1.mul sineStepEnclosure)) b.2
def TrigWitnessValid (k : ℕ) (a : DInterval Dyadic × DInterval Dyadic) : Prop :=
  Real.sin ((k : ℝ) * Real.pi / 256) ∈ a.1 ∧
    Real.cos ((k : ℝ) * Real.pi / 256) ∈ a.2
def trigWitness_step (k : ℕ) (a b : DInterval Dyadic × DInterval Dyadic)
    (ha : TrigWitnessValid k a) (hcheck : trigWitnessStepCheck a b = true) :
    TrigWitnessValid (k + 1) b := by
  simp only [trigWitnessStepCheck, Bool.and_eq_true] at hcheck
  have heq : ((k + 1 : ℕ) : ℝ) * Real.pi / 256 =
      (k : ℝ) * Real.pi / 256 + Real.pi / 256 := by push_cast; ring
  unfold TrigWitnessValid
  rw [heq, Real.sin_add, Real.cos_add]
  exact ⟨intervalEnclosureCheck_sound _ _ hcheck.1 _
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem ha.1 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ha.2 sineStepEnclosure_correct)),
    intervalEnclosureCheck_sound _ _ hcheck.2 _
      (IntervalDyadicReal.sub_mem
        (IntervalDyadicReal.mul_mem ha.2 cosineStepEnclosure_correct)
        (IntervalDyadicReal.mul_mem ha.1 sineStepEnclosure_correct))⟩
theorem trigWitness_zero : TrigWitnessValid 0 (.singleton 0, .singleton 1) := by
  simp only [TrigWitnessValid, Nat.cast_zero, zero_mul, zero_div, Real.sin_zero, Real.cos_zero]
  constructor
  · change (0 : ℝ) ∈ (DInterval.singleton (0 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (0 : Dyadic) Dyadic.toReal using 1
    norm_num [Dyadic.toReal]
  · change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
def complex_exp_from_trigWitness (k : ℕ) (a : DInterval Dyadic × DInterval Dyadic)
    (ha : TrigWitnessValid (k % 512) a) :
    (ComplexDyadicInterval.mk a.2 a.1).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) := by
  change _ ∈ a.2 ∧ _ ∈ a.1
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hk : (k : ℝ) = (k % 512 : ℕ) + 512 * (k / 512 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 512).symm
  have he : (k : ℝ) * Real.pi / 256 =
      ((k % 512 : ℕ) : ℝ) * Real.pi / 256 + ((k / 512 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hk]
    ring
  rw [he, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨ha.2, ha.1⟩
end EHP
end
section
open Inclusion
namespace EHP.TrigTable
def te000 : DInterval Dyadic × DInterval Dyadic := (.singleton 0, .singleton 1)
def tv000 : TrigWitnessValid 0 te000 := trigWitness_zero
def te001 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 14148120384212744 60) (dP 14148120384212745 60)), (.Icc (dP 1152834691737939371 60) (dP 1152834691737939372 60)))
def ts001 : trigWitnessStepCheck te000 te001 = true := by decide +kernel
def tv001 : TrigWitnessValid 1 te001 :=
  trigWitness_step 0 te000 te001 tv000 ts001
def te002 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 28294110113536502 60) (dP 28294110113536506 60)), (.Icc (dP 1152574266204915291 60) (dP 1152574266204915295 60)))
def ts002 : trigWitnessStepCheck te001 te002 = true := by decide +kernel
def tv002 : TrigWitnessValid 2 te002 :=
  trigWitness_step 1 te001 te002 tv001 ts002
def te003 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 42435838853951077 60) (dP 42435838853951084 60)), (.Icc (dP 1152140267226902090 60) (dP 1152140267226902097 60)))
def ts003 : trigWitnessStepCheck te002 te003 = true := by decide +kernel
def tv003 : TrigWitnessValid 3 te003 :=
  trigWitness_step 2 te002 te003 tv002 ts003
def te004 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 56571176913125529 60) (dP 56571176913125539 60)), (.Icc (dP 1151532760162549484 60) (dP 1151532760162549494 60)))
def ts004 : trigWitnessStepCheck te003 te004 = true := by decide +kernel
def tv004 : TrigWitnessValid 4 te004 :=
  trigWitness_step 3 te003 te004 tv003 ts004
def te005 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 70697995561142007 60) (dP 70697995561142020 60)), (.Icc (dP 1150751836500186776 60) (dP 1150751836500186789 60)))
def ts005 : trigWitnessStepCheck te004 te005 = true := by decide +kernel
def tv005 : TrigWitnessValid 5 te005 :=
  trigWitness_step 4 te004 te005 tv004 ts005
def te006 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 84814167351074642 60) (dP 84814167351074659 60)), (.Icc (dP 1149797613844045057 60) (dP 1149797613844045073 60)))
def ts006 : trigWitnessStepCheck te005 te006 = true := by decide +kernel
def tv006 : TrigWitnessValid 6 te006 :=
  trigWitness_step 5 te005 te006 tv005 ts006
def te007 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 98917566439375231 60) (dP 98917566439375251 60)), (.Icc (dP 1148670235896546434 60) (dP 1148670235896546453 60)))
def ts007 : trigWitnessStepCheck te006 te007 = true := by decide +kernel
def tv007 : TrigWitnessValid 7 te007 :=
  trigWitness_step 6 te006 te007 tv006 ts007
def te008 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 113006068906017455 60) (dP 113006068906017478 60)), (.Icc (dP 1147369872436662978 60) (dP 1147369872436663000 60)))
def ts008 : trigWitnessStepCheck te007 te008 = true := by decide +kernel
def tv008 : TrigWitnessValid 8 te008 :=
  trigWitness_step 7 te007 te008 tv007 ts008
def te009 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 127077553074351422 60) (dP 127077553074351448 60)), (.Icc (dP 1145896719294348635 60) (dP 1145896719294348660 60)))
def ts009 : trigWitnessStepCheck te008 te009 = true := by decide +kernel
def tv009 : TrigWitnessValid 9 te009 :=
  trigWitness_step 8 te008 te009 tv008 ts009
def te010 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 141129899830620368 60) (dP 141129899830620397 60)), (.Icc (dP 1144250998321047955 60) (dP 1144250998321047983 60)))
def ts010 : trigWitnessStepCheck te009 te010 = true := by decide +kernel
def tv010 : TrigWitnessValid 10 te010 :=
  trigWitness_step 9 te009 te010 tv009 ts010
def te011 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 155160992943091393 60) (dP 155160992943091425 60)), (.Icc (dP 1142432957356286079 60) (dP 1142432957356286111 60)))
def ts011 : trigWitnessStepCheck te010 te011 = true := by decide +kernel
def tv011 : TrigWitnessValid 11 te011 :=
  trigWitness_step 10 te010 te011 tv010 ts011
def te012 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 169168719380752174 60) (dP 169168719380752209 60)), (.Icc (dP 1140442870190345020 60) (dP 1140442870190345055 60)))
def ts012 : trigWitnessStepCheck te011 te012 = true := by decide +kernel
def tv012 : TrigWitnessValid 12 te012 :=
  trigWitness_step 11 te011 te012 tv011 ts012
def te013 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 183150969631525666 60) (dP 183150969631525706 60)), (.Icc (dP 1138281036523031853 60) (dP 1138281036523031892 60)))
def ts013 : trigWitnessStepCheck te012 te013 = true := by decide +kernel
def tv013 : TrigWitnessValid 13 te013 :=
  trigWitness_step 12 te012 te013 tv012 ts013
def te014 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 197105638019954863 60) (dP 197105638019954907 60)), (.Icc (dP 1135947781918545026 60) (dP 1135947781918545069 60)))
def ts014 : trigWitnessStepCheck te013 te014 = true := by decide +kernel
def tv014 : TrigWitnessValid 14 te014 :=
  trigWitness_step 13 te013 te014 tv013 ts014
def te015 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 211030623024309771 60) (dP 211030623024309819 60)), (.Icc (dP 1133443457756445590 60) (dP 1133443457756445636 60)))
def ts015 : trigWitnessStepCheck te014 te015 = true := by decide +kernel
def tv015 : TrigWitnessValid 15 te015 :=
  trigWitness_step 14 te014 te015 tv014 ts015
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te016 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 224923827593068854 60) (dP 224923827593068906 60)), (.Icc (dP 1130768441178740729 60) (dP 1130768441178740778 60)))
def ts016 : trigWitnessStepCheck te015 te016 = true := by decide +kernel
def tv016 : TrigWitnessValid 16 te016 :=
  trigWitness_step 15 te015 te016 tv015 ts016
def te017 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 238783159460727281 60) (dP 238783159460727336 60)), (.Icc (dP 1127923135033087560 60) (dP 1127923135033087613 60)))
def ts017 : trigWitnessStepCheck te016 te017 = true := by decide +kernel
def tv017 : TrigWitnessValid 17 te017 :=
  trigWitness_step 16 te016 te017 tv016 ts017
def te018 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 252606531462884411 60) (dP 252606531462884469 60)), (.Icc (dP 1124907967812125762 60) (dP 1124907967812125819 60)))
def ts018 : trigWitnessStepCheck te017 te018 = true := by decide +kernel
def tv018 : TrigWitnessValid 18 te018 :=
  trigWitness_step 17 te017 te018 tv017 ts018
def te019 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 266391861850563076 60) (dP 266391861850563139 60)), (.Icc (dP 1121723393588948154 60) (dP 1121723393588948215 60)))
def ts019 : trigWitnessStepCheck te018 te019 = true := by decide +kernel
def tv019 : TrigWitnessValid 19 te019 :=
  trigWitness_step 18 te018 te019 tv018 ts019
def te020 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 280137074603713323 60) (dP 280137074603713391 60)), (.Icc (dP 1118369891948718961 60) (dP 1118369891948719026 60)))
def ts020 : trigWitnessStepCheck te019 te020 = true := by decide +kernel
def tv020 : TrigWitnessValid 20 te020 :=
  trigWitness_step 19 te019 te020 tv019 ts020
def te021 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 293840099743853394 60) (dP 293840099743853466 60)), (.Icc (dP 1114847967916450054 60) (dP 1114847967916450123 60)))
def ts021 : trigWitnessStepCheck te020 te021 = true := by decide +kernel
def tv021 : TrigWitnessValid 21 te021 :=
  trigWitness_step 20 te020 te021 tv020 ts021
def te022 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 307498873645800872 60) (dP 307498873645800948 60)), (.Icc (dP 1111158151880946038 60) (dP 1111158151880946111 60)))
def ts022 : trigWitnessStepCheck te021 te022 = true := by decide +kernel
def tv022 : TrigWitnessValid 22 te022 :=
  trigWitness_step 21 te021 te022 tv021 ts022
def te023 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 321111339348447042 60) (dP 321111339348447122 60)), (.Icc (dP 1107300999514929650 60) (dP 1107300999514929727 60)))
def ts023 : trigWitnessStepCheck te022 te023 = true := by decide +kernel
def tv023 : TrigWitnessValid 23 te023 :=
  trigWitness_step 22 te022 te023 tv022 ts023
def te024 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 334675446864527669 60) (dP 334675446864527753 60)), (.Icc (dP 1103277091691359490 60) (dP 1103277091691359571 60)))
def ts024 : trigWitnessStepCheck te023 te024 = true := by decide +kernel
def tv024 : TrigWitnessValid 24 te024 :=
  trigWitness_step 23 te023 te024 tv023 ts024
def te025 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 348189153489343540 60) (dP 348189153489343629 60)), (.Icc (dP 1099087034395952692 60) (dP 1099087034395952778 60)))
def ts025 : trigWitnessStepCheck te024 te025 = true := by decide +kernel
def tv025 : TrigWitnessValid 25 te025 :=
  trigWitness_step 24 te024 te025 tv024 ts025
def te026 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 361650424108384278 60) (dP 361650424108384371 60)), (.Icc (dP 1094731458635925702 60) (dP 1094731458635925793 60)))
def ts026 : trigWitnessStepCheck te025 te026 = true := by decide +kernel
def tv026 : TrigWitnessValid 26 te026 :=
  trigWitness_step 25 te025 te026 tv025 ts026
def te027 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 375057231503809100 60) (dP 375057231503809197 60)), (.Icc (dP 1090211020344966914 60) (dP 1090211020344967009 60)))
def ts027 : trigWitnessStepCheck te026 te027 = true := by decide +kernel
def tv027 : TrigWitnessValid 27 te027 :=
  trigWitness_step 26 te026 te027 tv026 ts027
def te028 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 388407556659738367 60) (dP 388407556659738470 60)), (.Icc (dP 1085526400284455466 60) (dP 1085526400284455566 60)))
def ts028 : trigWitnessStepCheck te027 te028 = true := by decide +kernel
def tv028 : TrigWitnessValid 28 te028 :=
  trigWitness_step 27 te027 te028 tv027 ts028
def te029 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 401699389066309953 60) (dP 401699389066310061 60)), (.Icc (dP 1080678303940941085 60) (dP 1080678303940941190 60)))
def ts029 : trigWitnessStepCheck te028 te029 = true := by decide +kernel
def tv029 : TrigWitnessValid 29 te029 :=
  trigWitness_step 28 te028 te029 tv028 ts029
def te030 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 414930727022454630 60) (dP 414930727022454742 60)), (.Icc (dP 1075667461419900405 60) (dP 1075667461419900515 60)))
def ts030 : trigWitnessStepCheck te029 te030 = true := by decide +kernel
def tv030 : TrigWitnessValid 30 te030 :=
  trigWitness_step 29 te029 te030 tv029 ts030
def te031 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 428099577937344888 60) (dP 428099577937345004 60)), (.Icc (dP 1070494627335785768 60) (dP 1070494627335785882 60)))
def ts031 : trigWitnessStepCheck te030 te031 = true := by decide +kernel
def tv031 : TrigWitnessValid 31 te031 :=
  trigWitness_step 30 te030 te031 tv030 ts031
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te032 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 441203958630471785 60) (dP 441203958630471906 60)), (.Icc (dP 1065160580698383061 60) (dP 1065160580698383180 60)))
def ts032 : trigWitnessStepCheck te031 te032 = true := by decide +kernel
def tv032 : TrigWitnessValid 32 te032 :=
  trigWitness_step 31 te031 te032 tv031 ts032
def te033 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 454241895630304637 60) (dP 454241895630304763 60)), (.Icc (dP 1059666124795495712 60) (dP 1059666124795495836 60)))
def ts033 : trigWitnessStepCheck te032 te033 = true := by decide +kernel
def tv033 : TrigWitnessValid 33 te033 :=
  trigWitness_step 32 te032 te033 tv032 ts033
def te034 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 467211425471488570 60) (dP 467211425471488701 60)), (.Icc (dP 1054012087071972499 60) (dP 1054012087071972628 60)))
def ts034 : trigWitnessStepCheck te033 te034 = true := by decide +kernel
def tv034 : TrigWitnessValid 34 te034 :=
  trigWitness_step 33 te033 te034 tv033 ts034
def te035 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 480110594990535183 60) (dP 480110594990535318 60)), (.Icc (dP 1048199319005097398 60) (dP 1048199319005097532 60)))
def ts035 : trigWitnessStepCheck te034 te035 = true := by decide +kernel
def tv035 : TrigWitnessValid 35 te035 :=
  trigWitness_step 34 te034 te035 tv034 ts035
def te036 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 492937461619961781 60) (dP 492937461619961920 60)), (.Icc (dP 1042228695976360240 60) (dP 1042228695976360379 60)))
def ts036 : trigWitnessStepCheck te035 te036 = true := by decide +kernel
def tv036 : TrigWitnessValid 36 te036 :=
  trigWitness_step 35 te035 te036 tv035 ts036
def te037 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 505690093680834896 60) (dP 505690093680835039 60)), (.Icc (dP 1036101117139627476 60) (dP 1036101117139627619 60)))
def ts037 : trigWitnessStepCheck te036 te037 = true := by decide +kernel
def tv037 : TrigWitnessValid 37 te037 :=
  trigWitness_step 36 te036 te037 tv036 ts037
def te038 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 518366570673674027 60) (dP 518366570673674175 60)), (.Icc (dP 1029817505285732910 60) (dP 1029817505285733058 60)))
def ts038 : trigWitnessStepCheck te037 te038 = true := by decide +kernel
def tv038 : TrigWitnessValid 38 te038 :=
  trigWitness_step 37 te037 te038 tv037 ts038
def te039 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 530964983567671800 60) (dP 530964983567671953 60)), (.Icc (dP 1023378806703508799 60) (dP 1023378806703508952 60)))
def ts039 : trigWitnessStepCheck te038 te039 = true := by decide +kernel
def tv039 : TrigWitnessValid 39 te039 :=
  trigWitness_step 38 te038 te039 tv038 ts039
def te040 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 543483435088186983 60) (dP 543483435088187142 60)), (.Icc (dP 1016785991037278231 60) (dP 1016785991037278389 60)))
def ts040 : trigWitnessStepCheck te039 te040 = true := by decide +kernel
def tv040 : TrigWitnessValid 40 te040 :=
  trigWitness_step 39 te039 te040 tv039 ts040
def te041 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 555920040002467070 60) (dP 555920040002467235 60)), (.Icc (dP 1010040051140830259 60) (dP 1010040051140830421 60)))
def ts041 : trigWitnessStepCheck te040 te041 = true := by decide +kernel
def tv041 : TrigWitnessValid 41 te041 :=
  trigWitness_step 40 te040 te041 tv040 ts041
def te042 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 568272925403557399 60) (dP 568272925403557570 60)), (.Icc (dP 1003142002927899770 60) (dP 1003142002927899936 60)))
def ts042 : trigWitnessStepCheck te041 te042 = true := by decide +kernel
def tv042 : TrigWitnessValid 42 te042 :=
  trigWitness_step 41 te041 te042 tv041 ts042
def te043 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 580540230992354050 60) (dP 580540230992354226 60)), (.Icc (dP 996092885219174615 60) (dP 996092885219174787 60)))
def ts043 : trigWitnessStepCheck te042 te043 = true := by decide +kernel
def tv043 : TrigWitnessValid 43 te043 :=
  trigWitness_step 42 te042 te043 tv042 ts043
def te044 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 592720109357758045 60) (dP 592720109357758227 60)), (.Icc (dP 988893759585853037 60) (dP 988893759585853215 60)))
def ts044 : trigWitnessStepCheck te043 te044 = true := by decide +kernel
def tv044 : TrigWitnessValid 44 te044 :=
  trigWitness_step 43 te043 te044 tv043 ts044
def te045 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 604810726254888669 60) (dP 604810726254888857 60)), (.Icc (dP 981545710189774949 60) (dP 981545710189775132 60)))
def ts045 : trigWitnessStepCheck te044 te045 = true := by decide +kernel
def tv045 : TrigWitnessValid 45 te045 :=
  trigWitness_step 44 te044 te045 tv044 ts045
def te046 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 616810260881313997 60) (dP 616810260881314191 60)), (.Icc (dP 974049843620151149 60) (dP 974049843620151338 60)))
def ts046 : trigWitnessStepCheck te045 te046 = true := by decide +kernel
def tv046 : TrigWitnessValid 46 te046 :=
  trigWitness_step 45 te045 te046 tv045 ts046
def te047 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 628716906151257048 60) (dP 628716906151257248 60)), (.Icc (dP 966407288726915060 60) (dP 966407288726915255 60)))
def ts047 : trigWitnessStepCheck te046 te047 = true := by decide +kernel
def tv047 : TrigWitnessValid 47 te047 :=
  trigWitness_step 46 te046 te047 tv046 ts047
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te048 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 640528868967736251 60) (dP 640528868967736457 60)), (.Icc (dP 958619196450722076 60) (dP 958619196450722276 60)))
def ts048 : trigWitnessStepCheck te047 te048 = true := by decide +kernel
def tv048 : TrigWitnessValid 48 te048 :=
  trigWitness_step 47 te047 te048 tv047 ts048
def te049 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 652244370492599258 60) (dP 652244370492599470 60)), (.Icc (dP 950686739649622137 60) (dP 950686739649622343 60)))
def ts049 : trigWitnessStepCheck te048 te049 = true := by decide +kernel
def tv049 : TrigWitnessValid 49 te049 :=
  trigWitness_step 48 te048 te049 tv048 ts049
def te050 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 663861646414409427 60) (dP 663861646414409644 60)), (.Icc (dP 942611112922431620 60) (dP 942611112922431832 60)))
def ts050 : trigWitnessStepCheck te049 te050 = true := by decide +kernel
def tv050 : TrigWitnessValid 50 te050 :=
  trigWitness_step 49 te049 te050 tv049 ts050
def te051 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 675378947214144631 60) (dP 675378947214144854 60)), (.Icc (dP 934393532428831149 60) (dP 934393532428831367 60)))
def ts051 : trigWitnessStepCheck te050 te051 = true := by decide +kernel
def tv051 : TrigWitnessValid 51 te051 :=
  trigWitness_step 50 te050 te051 tv050 ts051
def te052 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 686794538428668393 60) (dP 686794538428668621 60)), (.Icc (dP 926035235706216425 60) (dP 926035235706216649 60)))
def ts052 : trigWitnessStepCheck te051 te052 = true := by decide +kernel
def tv052 : TrigWitnessValid 52 te052 :=
  trigWitness_step 51 te051 te052 tv051 ts052
def te053 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 698106700911933649 60) (dP 698106700911933883 60)), (.Icc (dP 917537481483329641 60) (dP 917537481483329872 60)))
def ts053 : trigWitnessStepCheck te052 te053 = true := by decide +kernel
def tv053 : TrigWitnessValid 53 te053 :=
  trigWitness_step 52 te052 te053 tv052 ts053
def te054 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 709313731093879823 60) (dP 709313731093880064 60)), (.Icc (dP 908901549490699568 60) (dP 908901549490699806 60)))
def ts054 : trigWitnessStepCheck te053 te054 = true := by decide +kernel
def tv054 : TrigWitnessValid 54 te054 :=
  trigWitness_step 53 te053 te054 tv053 ts054
def te055 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 720413941236984212 60) (dP 720413941236984460 60)), (.Icc (dP 900128740267918842 60) (dP 900128740267919086 60)))
def ts055 : trigWitnessStepCheck te054 te055 = true := by decide +kernel
def tv055 : TrigWitnessValid 55 te055 :=
  trigWitness_step 54 te054 te055 tv054 ts055
def te056 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 731405659690429045 60) (dP 731405659690429300 60)), (.Icc (dP 891220374967787485 60) (dP 891220374967787735 60)))
def ts056 : trigWitnessStepCheck te055 te056 = true := by decide +kernel
def tv056 : TrigWitnessValid 56 te056 :=
  trigWitness_step 55 te055 te056 tv055 ts056
def te057 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 742287231141845952 60) (dP 742287231141846214 60)), (.Icc (dP 882177795157352154 60) (dP 882177795157352411 60)))
def ts057 : trigWitnessStepCheck te056 te057 = true := by decide +kernel
def tv057 : TrigWitnessValid 57 te057 :=
  trigWitness_step 56 te056 te057 tv056 ts057
def te058 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 753057016866599915 60) (dP 753057016866600184 60)), (.Icc (dP 873002362615871077 60) (dP 873002362615871341 60)))
def ts058 : trigWitnessStepCheck te057 te058 = true := by decide +kernel
def tv058 : TrigWitnessValid 58 te058 :=
  trigWitness_step 57 te057 te058 tv057 ts058
def te059 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 763713394974575172 60) (dP 763713394974575447 60)), (.Icc (dP 863695459129735109 60) (dP 863695459129735380 60)))
def ts059 : trigWitnessStepCheck te058 te059 = true := by decide +kernel
def tv059 : TrigWitnessValid 59 te059 :=
  trigWitness_step 58 te058 te059 tv058 ts059
def te060 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 774254760654425900 60) (dP 774254760654426181 60)), (.Icc (dP 854258486284375781 60) (dP 854258486284376058 60)))
def ts060 : trigWitnessStepCheck te059 te060 = true := by decide +kernel
def tv060 : TrigWitnessValid 60 te060 :=
  trigWitness_step 59 te059 te060 tv059 ts060
def te061 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 784679526415254904 60) (dP 784679526415255192 60)), (.Icc (dP 844692865253191689 60) (dP 844692865253191973 60)))
def ts061 : trigWitnessStepCheck te060 te061 = true := by decide +kernel
def tv061 : TrigWitnessValid 61 te061 :=
  trigWitness_step 60 te060 te061 tv060 ts061
def te062 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 794986122325683905 60) (dP 794986122325684200 60)), (.Icc (dP 835000036583525010 60) (dP 835000036583525300 60)))
def ts062 : trigWitnessStepCheck te061 te062 = true := by decide +kernel
def tv062 : TrigWitnessValid 62 te062 :=
  trigWitness_step 61 te061 te062 tv061 ts062
def te063 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 805172996250279432 60) (dP 805172996250279734 60)), (.Icc (dP 825181459979720369 60) (dP 825181459979720667 60)))
def ts063 : trigWitnessStepCheck te062 te063 = true := by decide +kernel
def tv063 : TrigWitnessValid 63 te063 :=
  trigWitness_step 62 te062 te063 tv062 ts063
end EHP.TrigTable
end
section
open Inclusion
namespace EHP.TrigTable
def te064 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 815238614083298707 60) (dP 815238614083299017 60)), (.Icc (dP 815238614083298737 60) (dP 815238614083299043 60)))
def ts064 : trigWitnessStepCheck te063 te064 = true := by decide +kernel
def tv064 : TrigWitnessValid 64 te064 :=
  trigWitness_step 63 te063 te064 tv063 ts064
def te065 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 825181459979720331 60) (dP 825181459979720649 60)), (.Icc (dP 805172996250279454 60) (dP 805172996250279767 60)))
def ts065 : trigWitnessStepCheck te064 te065 = true := by decide +kernel
def tv065 : TrigWitnessValid 65 te065 :=
  trigWitness_step 64 te064 te065 tv064 ts065
def te066 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 835000036583524964 60) (dP 835000036583525289 60)), (.Icc (dP 794986122325683919 60) (dP 794986122325684240 60)))
def ts066 : trigWitnessStepCheck te065 te066 = true := by decide +kernel
def tv066 : TrigWitnessValid 66 te066 :=
  trigWitness_step 65 te065 te066 tv065 ts066
def te067 : DInterval Dyadic × DInterval Dyadic :=
  ((.Icc (dP 844692865253191636 60) (dP 844692865253191968 60)), (.Icc (dP 784679526415254911 60) (dP 784679526415255240 60)))
def ts067 : trigWitnessStepCheck te066 te067 = true := by decide +kernel
def tv067 : TrigWitnessValid 67 te067 :=
  trigWitness_step 66 te066 te067 tv066 ts067
end EHP.TrigTable
end
section
namespace EHP
def quarticR (t : ℝ) : ℝ := Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2)
def quarticU (t : ℝ) : ℝ := Real.sqrt (2 * quarticR t + 3 - t ^ 2)
def quarticV (t : ℝ) : ℝ := Real.sqrt 3 * (1 - t ^ 2) / quarticU t
end EHP
end
section
open Inclusion
namespace EHP
def quarticRInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  let S := (DInterval.singleton 1).sub (T.pow 2)
  sqrtDyadicInterval (((DInterval.singleton 1).add S).add (S.pow 2)) prec
def quarticUInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval
    ((((DInterval.singleton 2).mul (quarticRInterval T prec)).add (DInterval.singleton 3)).sub (T.pow 2)) prec
def quarticVInterval (T : DInterval Dyadic) (prec : ℕ) : DInterval Dyadic :=
  ((sqrtDyadicInterval (DInterval.singleton 3) prec).mul
    ((DInterval.singleton 1).sub (T.pow 2))).mul
      (positiveInverseInterval (quarticUInterval T prec) prec)
theorem quarticRInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticR t ∈ quarticRInterval T prec := by
  have h1 : (1 : ℝ) ∈ DInterval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have hS := IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)
  exact sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.add_mem (IntervalDyadicReal.add_mem h1 hS) (IntervalDyadicReal.pow_mem 2 hS))
theorem quarticUInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticU t ∈ quarticUInterval T prec := by
  have h2 : (2 : ℝ) ∈ DInterval.singleton (2 : Dyadic) := IntervalDyadicReal.natCast_mem 2
  have h3 : (3 : ℝ) ∈ DInterval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  exact sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.sub_mem
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.mul_mem h2 (quarticRInterval_correct T prec t ht)) h3)
      (IntervalDyadicReal.pow_mem 2 ht))
theorem quarticVInterval_correct (T : DInterval Dyadic) (prec : ℕ) (t : ℝ) (ht : t ∈ T) :
    quarticV t ∈ quarticVInterval T prec := by
  have h1 : (1 : ℝ) ∈ DInterval.singleton (1 : Dyadic) := by
    change (1 : ℝ) ∈ (DInterval.singleton (1 : Dyadic)).map Dyadic.toReal
    convert DInterval.mem_map_singleton (1 : Dyadic) Dyadic.toReal using 1
    change (1 : ℝ) = ((1 : ℚ) : ℝ)
    norm_num
  have h3 : (3 : ℝ) ∈ DInterval.singleton (3 : Dyadic) := IntervalDyadicReal.natCast_mem 3
  have H := IntervalDyadicReal.mul_mem
    (IntervalDyadicReal.mul_mem (sqrtDyadicInterval_correct _ prec _ h3)
      (IntervalDyadicReal.sub_mem h1 (IntervalDyadicReal.pow_mem 2 ht)))
    (positiveInverseInterval_correct _ prec _ (quarticUInterval_correct T prec t ht))
  simpa only [quarticV, div_eq_mul_inv, quarticVInterval] using H
noncomputable def quarticChartValue (sheet : Fin 4) (t : ℝ) : ℂ :=
  match sheet.val with
  | 0 => (t : ℂ) + quarticU t
  | 1 => (t : ℂ) - quarticU t
  | 2 => -(t : ℂ) + Complex.I * (quarticV t : ℂ)
  | _ => -(t : ℂ) - Complex.I * (quarticV t : ℂ)
def quarticChartBox (sheet : Fin 4) (T : DInterval Dyadic) (prec : ℕ) : ComplexDyadicInterval :=
  match sheet.val with
  | 0 => ComplexDyadicInterval.real (T.add (quarticUInterval T prec))
  | 1 => ComplexDyadicInterval.real (T.sub (quarticUInterval T prec))
  | 2 => ⟨T.neg, quarticVInterval T prec⟩
  | _ => ⟨T.neg, (quarticVInterval T prec).neg⟩
def quarticChartBox_correct (sheet : Fin 4) (T : DInterval Dyadic) (prec : ℕ)
    (t : ℝ) (ht : t ∈ T) : (quarticChartBox sheet T prec).Contains (quarticChartValue sheet t) := by
  have hu := quarticUInterval_correct T prec t ht
  have hv := quarticVInterval_correct T prec t ht
  fin_cases sheet
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_add] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.add_mem ht hu)
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_sub] using
      ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.sub_mem ht hu)
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (quarticV t) (IntervalDyadicReal.neg_mem ht) hv
  · simpa only [quarticChartBox, quarticChartValue, Complex.ofReal_neg, mul_neg, sub_eq_add_neg] using
      ComplexDyadicInterval.parts_correct _ _ (-t) (-quarticV t)
        (IntervalDyadicReal.neg_mem ht) (IntervalDyadicReal.neg_mem hv)
end EHP
end
section
open Inclusion
namespace EHP
def quarticABox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  ((ComplexDyadicInterval.real (IntervalDyadicReal.rat 1 prec)).add
    ((Z.mul Z).scale (IntervalDyadicReal.rat (1 / 3) prec))).neg
def quarticBBox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  (Z.scale (IntervalDyadicReal.rat (2 / 3) prec)).sub
    (((Z.mul Z).mul Z).scale (IntervalDyadicReal.rat (2 / 27) prec))
def quarticUnitBox (Z : ComplexDyadicInterval) (prec : ℕ) : ComplexDyadicInterval :=
  Z.conjugate.scale (positiveInverseInterval (Z.norm prec) prec)
theorem quarticABox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticABox Z prec).Contains (-1 - ζ ^ 2 / 3) := by
  have H := ComplexDyadicInterval.neg_correct _ _
    (ComplexDyadicInterval.add_correct _ _ _ _
      (ComplexDyadicInterval.real_correct _ _ (IntervalDyadicReal.ratCast_mem 1 prec))
      (ComplexDyadicInterval.scale_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ)
        (IntervalDyadicReal.ratCast_mem (1 / 3) prec)))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticBBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticBBox Z prec).Contains (2 * ζ / 3 - 2 * ζ ^ 3 / 27) := by
  have H := ComplexDyadicInterval.sub_correct _ _ _ _
    (ComplexDyadicInterval.scale_correct _ _ _ _ hζ
      (IntervalDyadicReal.ratCast_mem (2 / 3) prec))
    (ComplexDyadicInterval.scale_correct _ _ _ _
      (ComplexDyadicInterval.mul_correct _ _ _ _
        (ComplexDyadicInterval.mul_correct Z Z ζ ζ hζ hζ) hζ)
      (IntervalDyadicReal.ratCast_mem (2 / 27) prec))
  convert H using 1 <;> first | rfl | (norm_num; ring)
theorem quarticUnitBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) : (quarticUnitBox Z prec).Contains ((‖ζ‖⁻¹ : ℝ) * star ζ) := by
  exact ComplexDyadicInterval.scale_correct _ _ _ _
    (ComplexDyadicInterval.conjugate_correct Z ζ hζ)
    (positiveInverseInterval_correct _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))
theorem quartic_unit_inverse (ζ : ℂ) (hζ : ζ ≠ 0) :
    ‖ζ / (‖ζ‖ : ℂ)‖ = 1 ∧
      (ζ / (‖ζ‖ : ℂ))⁻¹ = (‖ζ‖⁻¹ : ℝ) * star ζ := by
  have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
  constructor
  · simp [norm_div, Complex.norm_real, abs_of_nonneg (norm_nonneg ζ), hn]
  · have H : ζ / (‖ζ‖ : ℂ) * ((‖ζ‖⁻¹ : ℝ) * star ζ) = 1 := by
      rw [Complex.ofReal_inv, div_eq_mul_inv]
      calc
        ζ * (‖ζ‖ : ℂ)⁻¹ * ((‖ζ‖ : ℂ)⁻¹ * star ζ) =
            (ζ * star ζ) / (‖ζ‖ : ℂ) ^ 2 := by ring
        _ = 1 := by
          rw [Complex.star_def, Complex.mul_conj']
          exact div_self (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn))
    exact inv_eq_of_mul_eq_one_right H
theorem quartic_coefficient_boxes_correct (Z : ComplexDyadicInterval) (prec : ℕ)
    (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    (quarticUnitBox Z prec).Contains u⁻¹ ∧
    ((quarticUnitBox Z prec).mul (quarticABox Z prec)).Contains (u⁻¹ * A) ∧
    ((quarticUnitBox Z prec).mul (quarticBBox Z prec)).Contains (u⁻¹ * B) ∧
    (quarticABox Z prec).conjugate.Contains (star A) := by
  dsimp only
  have hA := quarticABox_correct Z prec ζ hζ
  have hB := quarticBBox_correct Z prec ζ hζ
  have hE := quarticUnitBox_correct Z prec ζ hζ
  rw [← (quartic_unit_inverse ζ hζ0).2] at hE
  exact ⟨hE, ComplexDyadicInterval.mul_correct _ _ _ _ hE hA,
    ComplexDyadicInterval.mul_correct _ _ _ _ hE hB,
    ComplexDyadicInterval.conjugate_correct _ _ hA⟩
end EHP
end
section
open Inclusion
namespace EHP
def scaledCubicInterval (er ei ji zr zi c h : DInterval Dyadic) : DInterval Dyadic :=
  let nat (k : ℕ) := DInterval.singleton (k : Dyadic)
  ((nat 27).mul (((h.mul zi).add (ei.mul c)).pow 2)).add
    (((nat 4).mul ei).mul (ji.pow 3)) |>.add
      ((h.pow 2).mul
        (((((nat 108).mul h).mul er).mul c).sub ((nat 36).mul (ji.pow 2)) |>.add
          (((nat 108).mul (h.pow 2)).mul (zr.sub (h.pow 2)))))
theorem scaledCubicInterval_correct (E J : ℂ) (c h : ℝ)
    (er ei ji zr zi ci hi : DInterval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) :
    27 * cubicSliceTest E J c h ∈ scaledCubicInterval er ei ji zr zi ci hi := by
  have hnat (k : ℕ) := IntervalDyadicReal.natCast_mem k
  have hmain := IntervalDyadicReal.add_mem
    (IntervalDyadicReal.add_mem
      (IntervalDyadicReal.mul_mem (hnat 27)
        (IntervalDyadicReal.pow_mem 2 (IntervalDyadicReal.add_mem
          (IntervalDyadicReal.mul_mem hh hzi) (IntervalDyadicReal.mul_mem hei hc))))
      (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 4) hei)
        (IntervalDyadicReal.pow_mem 3 hji)))
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.pow_mem 2 hh)
      (IntervalDyadicReal.add_mem
        (IntervalDyadicReal.sub_mem
          (IntervalDyadicReal.mul_mem
            (IntervalDyadicReal.mul_mem (IntervalDyadicReal.mul_mem (hnat 108) hh) her) hc)
          (IntervalDyadicReal.mul_mem (hnat 36) (IntervalDyadicReal.pow_mem 2 hji)))
        (IntervalDyadicReal.mul_mem
          (IntervalDyadicReal.mul_mem (hnat 108) (IntervalDyadicReal.pow_mem 2 hh))
          (IntervalDyadicReal.sub_mem hzr (IntervalDyadicReal.pow_mem 2 hh)))))
  convert hmain using 1 <;> first | rfl | (norm_num [cubicSliceTest]; ring)
def cubicVertexCheck (er ei ji zr zi c h bound : DInterval Dyadic) : Bool :=
  (bound.lt (scaledCubicInterval er ei ji zr zi c h)).isTrue
theorem cubicVertexCheck_sound (E J : ℂ) (c h m : ℝ)
    (er ei ji zr zi ci hi bound : DInterval Dyadic)
    (her : E.re ∈ er) (hei : E.im ∈ ei) (hji : J.im ∈ ji)
    (hzr : (E * star J).re ∈ zr) (hzi : (E * star J).im ∈ zi)
    (hc : c ∈ ci) (hh : h ∈ hi) (hm : 27 * m ∈ bound)
    (hcheck : cubicVertexCheck er ei ji zr zi ci hi bound = true) :
    m < cubicSliceTest E J c h := by
  have hD := scaledCubicInterval_correct E J c h er ei ji zr zi ci hi her hei hji hzr hzi hc hh
  have hlt : 27 * m < 27 * cubicSliceTest E J c h :=
    true_of_mem_intervalBool_eq_true (IntervalDyadicReal.lt_mem hm hD)
      (IntervalBool.eq_true_of_isTrue_eq_true hcheck)
  linarith
end EHP
end
section
open Inclusion
namespace EHP
def rationalGridHeight (j : ℕ) : ℚ := -3 + 3 * (j : ℚ) / 128
def rationalAngularError (n : ℕ) (F G r : ℚ) : ℚ :=
  (4 * (n : ℚ) - 6) ^ 2 * (G ^ 2 + 4 * F ^ 3 / 27) +
  2 * (2 * (n : ℚ) - 1) ^ 2 * F * G * r +
  (8 + 8 / 3 * ((n : ℚ) - 2) ^ 2) * F ^ 2 * r ^ 2 +
  (4 * (n : ℚ) - 6) ^ 2 * G * r ^ 3 + 16 * F * r ^ 4
theorem rationalGridHeight_cast (j : ℕ) : (rationalGridHeight j : ℝ) = gridHeight j := by
  norm_num [rationalGridHeight, gridHeight]
theorem rationalAngularError_cast (n : ℕ) (F G r : ℚ) :
    (rationalAngularError n F G r : ℝ) = cubicAngularError n F G r := by
  norm_num [rationalAngularError, cubicAngularError]
def gridHeightEnclosure (j : ℕ) : DInterval Dyadic :=
  IntervalDyadicReal.rat (rationalGridHeight j) 60
theorem gridHeightEnclosure_correct (j : ℕ) : gridHeight j ∈ gridHeightEnclosure j := by
  rw [← rationalGridHeight_cast]
  exact IntervalDyadicReal.ratCast_mem _ _
end EHP
end
section
open Inclusion
open scoped ENNReal
namespace EHP
def quarticGammaBox (Z : ComplexDyadicInterval) (prec : ℕ) : DInterval Dyadic :=
  sqrtDyadicInterval (sqrtDyadicInterval
    ((IntervalDyadicReal.rat (3 / 8) prec).mul
      (positiveInverseInterval (Z.norm prec) prec)) prec) prec
theorem quarticGammaBox_correct (Z : ComplexDyadicInterval) (prec : ℕ) (ζ : ℂ)
    (hζ : Z.Contains ζ) :
    Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∈ quarticGammaBox Z prec := by
  have H := sqrtDyadicInterval_correct _ prec _ (sqrtDyadicInterval_correct _ prec _
    (IntervalDyadicReal.mul_mem (IntervalDyadicReal.ratCast_mem (3 / 8) prec)
      (positiveInverseInterval_correct _ prec _ (ComplexDyadicInterval.norm_correct Z ζ hζ prec))))
  have he : (3 : ℝ) / (8 * ‖ζ‖) = (3 / 8 : ℝ) * ‖ζ‖⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at H
  simpa only [he, quarticGammaBox] using H
end EHP
end
section
open Inclusion
namespace EHP
def complexBoxEnclosureCheck (I J : ComplexDyadicInterval) : Bool :=
  intervalEnclosureCheck I.re J.re && intervalEnclosureCheck I.im J.im
theorem complexBoxEnclosureCheck_sound (I J : ComplexDyadicInterval)
    (hcheck : complexBoxEnclosureCheck I J = true) (z : ℂ) (hz : I.Contains z) : J.Contains z := by
  simp only [complexBoxEnclosureCheck, Bool.and_eq_true] at hcheck
  exact ⟨intervalEnclosureCheck_sound I.re J.re hcheck.1 z.re hz.1,
    intervalEnclosureCheck_sound I.im J.im hcheck.2 z.im hz.2⟩
structure QuarticInput where
  E : ComplexDyadicInterval
  J : ComplexDyadicInterval
  C : ComplexDyadicInterval
  Z : ComplexDyadicInterval
  F : ℚ
  G : ℚ
  gamma : ℚ
def intervalLeCheck (I J : DInterval Dyadic) : Bool := (I.le J).isTrue
theorem intervalLeCheck_sound (I J : DInterval Dyadic) (x y : ℝ)
    (hx : x ∈ I) (hy : y ∈ J) (hc : intervalLeCheck I J = true) : x ≤ y :=
  true_of_mem_intervalBool_eq_true (IntervalDyadicReal.le_mem hx hy)
    (IntervalBool.eq_true_of_isTrue_eq_true hc)
def quarticInputCheck (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput) : Bool :=
  complexBoxEnclosureCheck (quarticUnitBox Z prec) a.E &&
  complexBoxEnclosureCheck ((quarticUnitBox Z prec).mul (quarticABox Z prec)) a.J &&
  complexBoxEnclosureCheck ((quarticUnitBox Z prec).mul (quarticBBox Z prec)) a.C &&
  complexBoxEnclosureCheck (quarticABox Z prec).conjugate a.Z &&
  intervalLeCheck ((quarticABox Z prec).norm prec) (IntervalDyadicReal.rat a.F prec) &&
  intervalLeCheck ((quarticBBox Z prec).norm prec) (IntervalDyadicReal.rat a.G prec) &&
  intervalLeCheck (IntervalDyadicReal.rat a.gamma prec) (quarticGammaBox Z prec) &&
  decide (0 ≤ a.gamma)
def quarticInputCheck_sound (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (hcheck : quarticInputCheck Z prec a = true) (ζ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    let A := -1 - ζ ^ 2 / 3
    let B := 2 * ζ / 3 - 2 * ζ ^ 3 / 27
    let u := ζ / (‖ζ‖ : ℂ)
    a.E.Contains u⁻¹ ∧ a.J.Contains (u⁻¹ * A) ∧ a.C.Contains (u⁻¹ * B) ∧
      a.Z.Contains (star A) ∧ ‖A‖ ≤ (a.F : ℝ) ∧ ‖B‖ ≤ (a.G : ℝ) ∧
      (a.gamma : ℝ) ≤ Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) ∧ 0 ≤ (a.gamma : ℝ) := by
  dsimp only
  simp only [quarticInputCheck, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hE, hJ⟩, hC⟩, hZ⟩, hF⟩, hG⟩, hgamma⟩, hpos⟩
  obtain ⟨hE', hJ', hC', hZ'⟩ := quartic_coefficient_boxes_correct Z prec ζ hζ hζ0
  exact ⟨complexBoxEnclosureCheck_sound _ _ hE _ hE',
    complexBoxEnclosureCheck_sound _ _ hJ _ hJ',
    complexBoxEnclosureCheck_sound _ _ hC _ hC',
    complexBoxEnclosureCheck_sound _ _ hZ _ hZ',
    intervalLeCheck_sound _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticABox_correct Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.F prec) hF,
    intervalLeCheck_sound _ _ _ _
      (ComplexDyadicInterval.norm_correct _ _ (quarticBBox_correct Z prec ζ hζ) prec)
      (IntervalDyadicReal.ratCast_mem a.G prec) hG,
    intervalLeCheck_sound _ _ _ _ (IntervalDyadicReal.ratCast_mem a.gamma prec)
      (quarticGammaBox_correct Z prec ζ hζ) hgamma,
    Rat.cast_nonneg.mpr hpos⟩
end EHP
end
section
open Inclusion
namespace EHP
def gridRectangleRadius (j₀ j₁ : ℕ) : ℚ :=
  max |rationalGridHeight j₀| |rationalGridHeight j₁|
def gridRectangleDistance (j₀ j₁ : ℕ) : ℚ :=
  max 0 (max (rationalGridHeight j₀) (-rationalGridHeight j₁))
def gridRectangleError (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) : ℚ :=
  let r := gridRectangleRadius j₀ j₁
  let v := gridRectangleDistance j₀ j₁
  (10 * rationalAngularError n F G r * (((k₁ : ℚ) - k₀) / 256) ^ 2 +
    max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
      (rationalGridHeight j₁ - rationalGridHeight j₀) ^ 2) / 8
theorem gridRectangle_height_bounds (j₀ j₁ : ℕ) (h : ℝ)
    (hh : h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁)) :
    (gridRectangleDistance j₀ j₁ : ℝ) ≤ |h| ∧ |h| ≤ (gridRectangleRadius j₀ j₁ : ℝ) := by
  simp only [gridRectangleDistance, gridRectangleRadius, Rat.cast_max, Rat.cast_zero,
    Rat.cast_abs, Rat.cast_neg, rationalGridHeight_cast]
  constructor
  · exact max_le (abs_nonneg _) (max_le (hh.1.trans (le_abs_self _))
      ((neg_le_neg hh.2).trans (neg_le_abs _)))
  · apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hh.1),
      hh.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
theorem gridRectangleError_bounds (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ)
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    let r : ℝ := gridRectangleRadius j₀ j₁
    let v : ℝ := gridRectangleDistance j₀ j₁
    (cubicAngularError n F G r * (gridAngle k₁ - gridAngle k₀) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) *
        (gridHeight j₁ - gridHeight j₀) ^ 2) / 8 ≤
      (gridRectangleError n k₀ k₁ j₀ j₁ F G : ℝ) := by
  dsimp only
  have hr : (0 : ℝ) ≤ gridRectangleRadius j₀ j₁ := by
    simp only [gridRectangleRadius, Rat.cast_max, Rat.cast_abs]
    exact (abs_nonneg _).trans (le_max_left _ _)
  have hA := cubicAngularError_nonneg n F G (gridRectangleRadius j₀ j₁)
    (Rat.cast_nonneg.mpr hF) (Rat.cast_nonneg.mpr hG) hr
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have H := mul_le_mul_of_nonneg_left hp
    (mul_nonneg hA (sq_nonneg (((k₁ : ℝ) - k₀) / 256)))
  have hw : gridAngle k₁ - gridAngle k₀ = (((k₁ : ℝ) - k₀) / 256) * Real.pi := by
    unfold gridAngle
    ring
  rw [hw]
  simp only [gridRectangleError, Rat.cast_div, Rat.cast_add, Rat.cast_mul,
    Rat.cast_pow, Rat.cast_sub, Rat.cast_max, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_zero, rationalAngularError_cast, rationalGridHeight_cast]
  nlinarith
end EHP
end
section
open Inclusion
namespace EHP
def witnessExpGrid (T : ℕ → DInterval Dyadic × DInterval Dyadic) (k : ℕ) : ComplexDyadicInterval :=
  ⟨(T (k % 512)).2, (T (k % 512)).1⟩
theorem witnessExpGrid_correct (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (k : ℕ) :
    (witnessExpGrid T k).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I)) :=
  complex_exp_from_trigWitness k (T (k % 512)) (hT _ (Nat.mod_lt _ (by norm_num)))
theorem witnessExpGrid_pow_correct (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (j k : ℕ) :
    (witnessExpGrid T (j * k)).Contains
      (Complex.exp ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) ^ j) := by
  rw [← Complex.exp_nat_mul]
  have he : (j : ℂ) * ((((k : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I) =
      ((((j * k : ℕ) : ℝ) * Real.pi / 256 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he]
  exact witnessExpGrid_correct T hT (j * k)
def witnessGridVertexCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (n k : ℕ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) (height bound : DInterval Dyadic) : Bool :=
  let E := E₀.mul (witnessExpGrid T (n * k))
  let J := J₀.mul (witnessExpGrid T ((n - 2) * k))
  let C := C₀.mul (witnessExpGrid T ((n - 3) * k))
  let Z := Z₀.mul (witnessExpGrid T (2 * k))
  cubicVertexCheck E.re E.im J.im Z.re Z.im C.im height bound
theorem witnessGridVertexCheck_sound (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (n k : ℕ) (hn : 3 ≤ n)
    (A B u : ℂ) (hu : ‖u‖ = 1) (h m : ℝ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (height bound : DInterval Dyadic) (hE₀ : E₀.Contains u⁻¹) (hJ₀ : J₀.Contains (u⁻¹ * A))
    (hC₀ : C₀.Contains (u⁻¹ * B)) (hZ₀ : Z₀.Contains (star A))
    (hh : h ∈ height) (hm : 27 * m ∈ bound)
    (hcheck : witnessGridVertexCheck T n k E₀ J₀ C₀ Z₀ height bound = true) :
    m < cubicCoordinateTest n A B u (gridAngle k) h := by
  let θ := gridAngle k
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  have hpow (j : ℕ) : (witnessExpGrid T (j * k)).Contains (v ^ j) :=
    witnessExpGrid_pow_correct T hT j k
  have hE := E₀.mul_correct _ u⁻¹ (v ^ n) hE₀ (hpow n)
  have hJ := J₀.mul_correct _ (u⁻¹ * A) (v ^ (n - 2)) hJ₀ (hpow (n - 2))
  have hC := C₀.mul_correct _ (u⁻¹ * B) (v ^ (n - 3)) hC₀ (hpow (n - 3))
  have hZ := Z₀.mul_correct _ (star A) (v ^ 2) hZ₀ (hpow 2)
  have heq : (u⁻¹ * v ^ n) * star (u⁻¹ * A * v ^ (n - 2)) = star A * v ^ 2 :=
    cubicCoordinate_product n (by omega) A u v hu (Complex.norm_exp_ofReal_mul_I θ)
  rw [← heq] at hZ
  exact cubicVertexCheck_sound _ _ _ _ m _ _ _ _ _ _ _ _
    hE.1 hE.2 hJ.2 hZ.1 hZ.2 hC.2 hh hm hcheck
def witnessRectangleCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (n k₀ k₁ j₀ j₁ : ℕ) (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval) : Bool :=
  let bound := IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  witnessGridVertexCheck T n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  witnessGridVertexCheck T n k₀ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound &&
  witnessGridVertexCheck T n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₀) bound &&
  witnessGridVertexCheck T n k₁ E₀ J₀ C₀ Z₀ (gridHeightEnclosure j₁) bound
def witnessRectangleCheck_sound (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k)) (n k₀ k₁ j₀ j₁ : ℕ) (hn : 4 ≤ n)
    (hk : k₀ ≤ k₁) (hj : j₀ ≤ j₁) (A B u : ℂ) (hu : ‖u‖ = 1)
    (F G : ℚ) (E₀ J₀ C₀ Z₀ : ComplexDyadicInterval)
    (hF : ‖A‖ ≤ (F : ℝ)) (hG : ‖B‖ ≤ (G : ℝ))
    (hE : E₀.Contains u⁻¹) (hJ : J₀.Contains (u⁻¹ * A))
    (hC : C₀.Contains (u⁻¹ * B)) (hZ : Z₀.Contains (star A))
    (hcheck : witnessRectangleCheck T n k₀ k₁ j₀ j₁ F G E₀ J₀ C₀ Z₀ = true) :
    ∀ θ ∈ Set.Icc (gridAngle k₀) (gridAngle k₁),
      ∀ h ∈ Set.Icc (gridHeight j₀) (gridHeight j₁), 0 < cubicCoordinateTest n A B u θ h := by
  let e : ℝ := gridRectangleError n k₀ k₁ j₀ j₁ F G
  have hm : 27 * e ∈ IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60 := by
    simpa only [e, Rat.cast_mul, Rat.cast_ofNat] using
      IntervalDyadicReal.ratCast_mem (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60
  have H (k j : ℕ) (ht : witnessGridVertexCheck T n k E₀ J₀ C₀ Z₀ (gridHeightEnclosure j)
      (IntervalDyadicReal.rat (27 * gridRectangleError n k₀ k₁ j₀ j₁ F G) 60) = true) :
      e < cubicCoordinateTest n A B u (gridAngle k) (gridHeight j) :=
    witnessGridVertexCheck_sound T hT n k (by omega) A B u hu _ e _ _ _ _ _ _
      hE hJ hC hZ (gridHeightEnclosure_correct j) hm ht
  simp only [witnessRectangleCheck, Bool.and_eq_true] at hcheck
  rcases hcheck with ⟨⟨⟨h₀₀, h₀₁⟩, h₁₀⟩, h₁₁⟩
  have hθ : gridAngle k₀ ≤ gridAngle k₁ := by
    unfold gridAngle
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) Real.pi_pos.le) (by norm_num)
  have hh : gridHeight j₀ ≤ gridHeight j₁ := by
    unfold gridHeight
    have H : (j₀ : ℝ) ≤ j₁ := by exact_mod_cast hj
    linarith
  have hv : (0 : ℝ) ≤ gridRectangleDistance j₀ j₁ := by
    simp only [gridRectangleDistance, Rat.cast_max, Rat.cast_zero]
    exact le_max_left _ _
  exact cubicCoordinate_positive_of_strict_vertices n A B u F G
    (gridRectangleRadius j₀ j₁) (gridRectangleDistance j₀ j₁)
    (gridAngle k₀) (gridAngle k₁) (gridHeight j₀) (gridHeight j₁) e
    hn hu hF hG hv hθ hh (gridRectangle_height_bounds j₀ j₁)
    (gridRectangleError_bounds n k₀ k₁ j₀ j₁ F G
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hF))
      (Rat.cast_nonneg.mp ((norm_nonneg _).trans hG)))
    (H _ _ h₀₀) (H _ _ h₀₁) (H _ _ h₁₀) (H _ _ h₁₁)
end EHP
end
section
open Inclusion MeasureTheory
open scoped ENNReal
namespace EHP
structure GridRectangle where
  k₀ : ℕ
  k₁ : ℕ
  j₀ : ℕ
  j₁ : ℕ
  deriving DecidableEq, Repr
def GridRectangle.valid (r : GridRectangle) : Prop :=
  r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256
instance (r : GridRectangle) : Decidable r.valid := inferInstanceAs (Decidable
  (r.k₀ < r.k₁ ∧ r.k₁ ≤ 256 ∧ r.j₀ < r.j₁ ∧ r.j₁ ≤ 256))
def GridRectangle.separated (r s : GridRectangle) : Prop :=
  r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀
instance (r s : GridRectangle) : Decidable (r.separated s) := inferInstanceAs (Decidable
  (r.k₁ ≤ s.k₀ ∨ s.k₁ ≤ r.k₀ ∨ r.j₁ ≤ s.j₀ ∨ s.j₁ ≤ r.j₀))
def GridRectangle.areaUnits (r : GridRectangle) : ℕ := (r.k₁ - r.k₀) * (r.j₁ - r.j₀)
theorem gridAngle_mono : Monotone gridAngle := by
  intro i j hij
  unfold gridAngle
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) Real.pi_pos.le) (by norm_num)
theorem gridHeight_mono : Monotone gridHeight := by
  intro i j hij
  unfold gridHeight
  have H : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith
theorem gridRectangle_disjoint (r s : GridRectangle) (h : r.separated s) :
    Disjoint ((Set.Ioo (gridAngle r.k₀) (gridAngle r.k₁)) ×ˢ
      (Set.Ioo (gridHeight r.j₀) (gridHeight r.j₁)))
      ((Set.Ioo (gridAngle s.k₀) (gridAngle s.k₁)) ×ˢ
        (Set.Ioo (gridHeight s.j₀) (gridHeight s.j₁))) := by
  apply Set.disjoint_left.mpr
  rintro ⟨θ, h'⟩ hr hs
  rcases h with h | h | h | h
  · exact (not_lt_of_ge (gridAngle_mono h)) (hs.1.1.trans hr.1.2)
  · exact (not_lt_of_ge (gridAngle_mono h)) (hr.1.1.trans hs.1.2)
  · exact (not_lt_of_ge (gridHeight_mono h)) (hs.2.1.trans hr.2.2)
  · exact (not_lt_of_ge (gridHeight_mono h)) (hr.2.1.trans hs.2.2)
theorem gridRectangle_area (r : GridRectangle) (hr : r.valid) :
    ENNReal.ofReal (gridAngle r.k₁ - gridAngle r.k₀) *
      ENNReal.ofReal (gridHeight r.j₁ - gridHeight r.j₀) =
        (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
  have hθ : 0 ≤ gridAngle r.k₁ - gridAngle r.k₀ := sub_nonneg.mpr (gridAngle_mono hr.1.le)
  rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r.areaUnits)]
  congr 1
  simp only [gridAngle, gridHeight, GridRectangle.areaUnits, Nat.cast_mul,
    Nat.cast_sub hr.1.le, Nat.cast_sub hr.2.2.1.le]
  ring
theorem gridRectangles_area_le_region (I : Finset GridRectangle)
    (F : ℝ → ℝ → Prop) [∀ θ h, Decidable (F θ h)]
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hF : ∀ r ∈ I, ∀ θ ∈ Set.Icc (gridAngle r.k₀) (gridAngle r.k₁),
      ∀ h ∈ Set.Icc (gridHeight r.j₀) (gridHeight r.j₁), F θ h) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ, if F θ h then (1 : ℝ≥0∞) else 0 := by
  have H := rectangle_area_le_region I (fun r => gridAngle r.k₀) (fun r => gridAngle r.k₁)
    (fun r => gridHeight r.j₀) (fun r => gridHeight r.j₁) F
    (fun r hr => ⟨by unfold gridAngle; positivity,
      by simpa only [gridAngle, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (256 : ℝ) ≠ 0)]
        using gridAngle_mono (hvalid r hr).2.1⟩)
    (fun r hr s hs hne => gridRectangle_disjoint r s (hsep r hr s hs hne))
    (fun r hr θ hθ h hh => hF r hr θ ⟨hθ.1.le, hθ.2.le⟩ h ⟨hh.1.le, hh.2.le⟩)
  have he : (∑ r ∈ I, ENNReal.ofReal (gridAngle r.k₁ - gridAngle r.k₀) *
      ENNReal.ofReal (gridHeight r.j₁ - gridHeight r.j₀)) =
      ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) := by
    calc
      _ = ∑ r ∈ I, (r.areaUnits : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) :=
        Finset.sum_congr rfl (fun r hr => gridRectangle_area r (hvalid r hr))
      _ = _ := by rw [← Finset.sum_mul, Nat.cast_sum]
  rwa [he] at H
end EHP
end
section
open Inclusion MeasureTheory Polynomial
open scoped ENNReal
namespace EHP
def quarticRectangleCheck (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (a : QuarticInput) (r : GridRectangle) : Bool :=
  witnessRectangleCheck T 4 r.k₀ r.k₁ r.j₀ r.j₁ a.F a.G a.E a.J a.C a.Z
def HA (Δ : ℂ → ℂ → ℝ) : Prop := ∀ ζ w₀ : ℂ, ζ ≠ 0 →
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3) (2 * ζ / 3 - 2 * ζ ^ 3 / 27)
        (ζ / (‖ζ‖ : ℂ)) θ h then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (Δ ζ w₀)
def HB (Δ : ℂ → ℂ → ℝ) : Prop := ∀ ζ w₀ : ℂ, ζ ≠ 0 → 0 ≤ Δ ζ w₀
theorem quarticAdaptive_area_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : quarticInputCheck Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, quarticRectangleCheck T a r = true)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    ((∑ r ∈ I, r.areaUnits : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 * Real.pi / 32768) ≤
      ENNReal.ofReal (Δ ζ w₀) := by
  obtain ⟨hE, hJ, hC, hZ, hF, hG, _, _⟩ := quarticInputCheck_sound Z prec a ha ζ hζ hζ0
  have hu := (quartic_unit_inverse ζ hζ0).1
  have H := gridRectangles_area_le_region I
    (fun θ h => 0 < cubicCoordinateTest 4 (-1 - ζ ^ 2 / 3)
      (2 * ζ / 3 - 2 * ζ ^ 3 / 27) (ζ / (‖ζ‖ : ℂ)) θ h) hvalid hsep
    (fun r hr => witnessRectangleCheck_sound T hT 4 r.k₀ r.k₁ r.j₀ r.j₁ (by norm_num)
      (hvalid r hr).1.le (hvalid r hr).2.2.1.le _ _ _ hu a.F a.G a.E a.J a.C a.Z
      hF hG hE hJ hC hZ (hcheck r hr))
  have H' := hA0 ζ w₀ hζ0
  exact H.trans H'
def quarticAdaptive_sound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (T : ℕ → DInterval Dyadic × DInterval Dyadic)
    (hT : ∀ k < 512, TrigWitnessValid k (T k))
    (Z : ComplexDyadicInterval) (prec : ℕ) (a : QuarticInput)
    (ha : quarticInputCheck Z prec a = true) (I : Finset GridRectangle)
    (hvalid : ∀ r ∈ I, r.valid)
    (hsep : ∀ r ∈ I, ∀ s ∈ I, r ≠ s → r.separated s)
    (hcheck : ∀ r ∈ I, quarticRectangleCheck T a r = true)
    (harea : (29 / 20 : ℚ) < a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits)
    (ζ w₀ : ℂ) (hζ : Z.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ := by
  obtain ⟨_, _, _, _, _, _, hgamma, hg0⟩ := quarticInputCheck_sound Z prec a ha ζ hζ hζ0
  have hδ := hB0 ζ w₀ hζ0
  have H := quarticAdaptive_area_bound Δ hA0 T hT Z prec a ha I hvalid hsep hcheck ζ w₀ hζ hζ0
  have hreal := ENNReal.toReal_mono (by simp) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * Real.pi / 32768)] at hreal
  have hq : (29 / 20 : ℝ) < (a.gamma : ℝ) * (3 * (333 / 106) / 32768) *
      (∑ r ∈ I, r.areaUnits : ℕ) := by
    have H' : (((29 / 20 : ℚ) : ℝ)) <
        ((a.gamma * (3 * (333 / 106) / 32768) * ∑ r ∈ I, r.areaUnits : ℚ) : ℝ) :=
      Rat.cast_lt.mpr harea
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using H'
  have hpi : (333 / 106 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hsmall : (3 * (333 / 106) / 32768 : ℝ) * (∑ r ∈ I, r.areaUnits : ℕ) ≤
      Δ ζ w₀ := by
    calc
      _ ≤ (3 * Real.pi / 32768) * (∑ r ∈ I, r.areaUnits : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by simpa only [mul_comm] using hreal
  calc
    (29 / 20 : ℝ) < (a.gamma : ℝ) *
        ((3 * (333 / 106) / 32768) * (∑ r ∈ I, r.areaUnits : ℕ)) := by
          simpa only [mul_assoc] using hq
    _ ≤ (a.gamma : ℝ) * Δ ζ w₀ :=
      mul_le_mul_of_nonneg_left hsmall hg0
    _ ≤ _ := mul_le_mul_of_nonneg_right hgamma hδ
end EHP
end
section
open Inclusion
namespace EHP
def quarticParameterRange (lo hi : ℕ) : DInterval Dyadic :=
  .Icc (IntervalDyadicReal.rat ((lo : ℚ) / 128) 60).lb
    (IntervalDyadicReal.rat ((hi : ℚ) / 128) 60).ub
theorem quarticParameterRange_correct (lo hi : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc ((lo : ℝ) / 128) ((hi : ℝ) / 128)) :
    t ∈ quarticParameterRange lo hi := by
  have hl := IntervalDyadicReal.ratCast_mem ((lo : ℚ) / 128) 60
  have hu := IntervalDyadicReal.ratCast_mem ((hi : ℚ) / 128) 60
  norm_num only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hl hu
  exact DInterval.mem_Icc_of_le hl ht.1 ht.2 hu
end EHP
end
section
open Inclusion
namespace EHP.TrigTable
-- 第1象限の一部の区間を保持し、残りを正弦・余弦の対称性から求める。
def baseEntry : ℕ → DInterval Dyadic × DInterval Dyadic
  | 0 => te000
  | 1 => te001
  | 2 => te002
  | 3 => te003
  | 4 => te004
  | 5 => te005
  | 6 => te006
  | 7 => te007
  | 8 => te008
  | 9 => te009
  | 10 => te010
  | 11 => te011
  | 12 => te012
  | 13 => te013
  | 14 => te014
  | 15 => te015
  | 16 => te016
  | 17 => te017
  | 18 => te018
  | 19 => te019
  | 20 => te020
  | 21 => te021
  | 22 => te022
  | 23 => te023
  | 24 => te024
  | 25 => te025
  | 26 => te026
  | 27 => te027
  | 28 => te028
  | 29 => te029
  | 30 => te030
  | 31 => te031
  | 32 => te032
  | 33 => te033
  | 34 => te034
  | 35 => te035
  | 36 => te036
  | 37 => te037
  | 38 => te038
  | 39 => te039
  | 40 => te040
  | 41 => te041
  | 42 => te042
  | 43 => te043
  | 44 => te044
  | 45 => te045
  | 46 => te046
  | 47 => te047
  | 48 => te048
  | 49 => te049
  | 50 => te050
  | 51 => te051
  | 52 => te052
  | 53 => te053
  | 54 => te054
  | 55 => te055
  | 56 => te056
  | 57 => te057
  | 58 => te058
  | 59 => te059
  | 60 => te060
  | 61 => te061
  | 62 => te062
  | 63 => te063
  | 64 => te064
  | 65 => te065
  | 66 => te066
  | 67 => te067
  | _ => te000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def baseValid (k : ℕ) (hk : k < 68) : TrigWitnessValid k (baseEntry k) := by
  interval_cases k
  · exact tv000
  · exact tv001
  · exact tv002
  · exact tv003
  · exact tv004
  · exact tv005
  · exact tv006
  · exact tv007
  · exact tv008
  · exact tv009
  · exact tv010
  · exact tv011
  · exact tv012
  · exact tv013
  · exact tv014
  · exact tv015
  · exact tv016
  · exact tv017
  · exact tv018
  · exact tv019
  · exact tv020
  · exact tv021
  · exact tv022
  · exact tv023
  · exact tv024
  · exact tv025
  · exact tv026
  · exact tv027
  · exact tv028
  · exact tv029
  · exact tv030
  · exact tv031
  · exact tv032
  · exact tv033
  · exact tv034
  · exact tv035
  · exact tv036
  · exact tv037
  · exact tv038
  · exact tv039
  · exact tv040
  · exact tv041
  · exact tv042
  · exact tv043
  · exact tv044
  · exact tv045
  · exact tv046
  · exact tv047
  · exact tv048
  · exact tv049
  · exact tv050
  · exact tv051
  · exact tv052
  · exact tv053
  · exact tv054
  · exact tv055
  · exact tv056
  · exact tv057
  · exact tv058
  · exact tv059
  · exact tv060
  · exact tv061
  · exact tv062
  · exact tv063
  · exact tv064
  · exact tv065
  · exact tv066
  · exact tv067

def firstQuadrantEntry (k : ℕ) : DInterval Dyadic × DInterval Dyadic :=
  if k < 68 then baseEntry k else
    let p := baseEntry (128 - k)
    (p.2, p.1)

def firstQuadrantValid (k : ℕ) (hk : k < 128) :
    TrigWitnessValid k (firstQuadrantEntry k) := by
  by_cases h : k < 68
  · simpa only [firstQuadrantEntry, if_pos h] using baseValid k h
  · have h' : 128 - k < 68 := by omega
    have H := baseValid (128 - k) h'
    unfold TrigWitnessValid at H ⊢
    simp only [firstQuadrantEntry, if_neg h]
    have heq : (k : ℝ) * Real.pi / 256 =
        Real.pi / 2 - ((128 - k : ℕ) : ℝ) * Real.pi / 256 := by
      rw [Nat.cast_sub (by omega : k ≤ 128)]
      push_cast
      ring
    rw [heq, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    exact ⟨H.2, H.1⟩

def entry (k : ℕ) : DInterval Dyadic × DInterval Dyadic :=
  if k < 128 then firstQuadrantEntry k
  else if k < 256 then
    let p := firstQuadrantEntry (k - 128)
    (p.2, p.1.neg)
  else if k < 384 then
    let p := firstQuadrantEntry (k - 256)
    (p.1.neg, p.2.neg)
  else
    let p := firstQuadrantEntry (k - 384)
    (p.2.neg, p.1)

def valid (k : ℕ) (hk : k < 512) : TrigWitnessValid k (entry k) := by
  by_cases h0 : k < 128
  · simpa only [entry, if_pos h0] using firstQuadrantValid k h0
  by_cases h1 : k < 256
  · have H := firstQuadrantValid (k - 128) (by omega)
    unfold TrigWitnessValid at H ⊢
    simp only [entry, if_neg h0, if_pos h1]
    have heq : (k : ℝ) * Real.pi / 256 =
        ((k - 128 : ℕ) : ℝ) * Real.pi / 256 + Real.pi / 2 := by
      rw [Nat.cast_sub (by omega : 128 ≤ k)]
      push_cast
      ring
    rw [heq, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    exact ⟨H.2, IntervalDyadicReal.neg_mem H.1⟩
  by_cases h2 : k < 384
  · have H := firstQuadrantValid (k - 256) (by omega)
    unfold TrigWitnessValid at H ⊢
    simp only [entry, if_neg h0, if_neg h1, if_pos h2]
    have heq : (k : ℝ) * Real.pi / 256 =
        ((k - 256 : ℕ) : ℝ) * Real.pi / 256 + Real.pi := by
      rw [Nat.cast_sub (by omega : 256 ≤ k)]
      push_cast
      ring
    rw [heq, Real.sin_add_pi, Real.cos_add_pi]
    exact ⟨IntervalDyadicReal.neg_mem H.1, IntervalDyadicReal.neg_mem H.2⟩
  · have H := firstQuadrantValid (k - 384) (by omega)
    unfold TrigWitnessValid at H ⊢
    simp only [entry, if_neg h0, if_neg h1, if_neg h2]
    have heq : (k : ℝ) * Real.pi / 256 =
        ((k - 384 : ℕ) : ℝ) * Real.pi / 256 + Real.pi / 2 + Real.pi := by
      rw [Nat.cast_sub (by omega : 384 ≤ k)]
      push_cast
      ring
    rw [heq, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, neg_neg]
    exact ⟨IntervalDyadicReal.neg_mem H.2, H.1⟩
end EHP.TrigTable
end
section
namespace EHP
instance : Std.Symm GridRectangle.separated where
  symm r s h := by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
theorem rectangleList_valid (rs : List GridRectangle) (hv : ∀ r ∈ rs, r.valid) :
    ∀ r ∈ rs.toFinset, r.valid := by
  intro r hr
  exact hv r (List.mem_toFinset.mp hr)
theorem rectangleList_separated (rs : List GridRectangle) (hp : rs.Pairwise GridRectangle.separated) :
    ∀ r ∈ rs.toFinset, ∀ s ∈ rs.toFinset, r ≠ s → r.separated s := by
  intro r hr s hs hne
  exact hp.forall (List.mem_toFinset.mp hr) (List.mem_toFinset.mp hs) hne
theorem rectangleList_checked (T : ℕ → Inclusion.DInterval Dyadic × Inclusion.DInterval Dyadic)
    (a : QuarticInput) (rs : List GridRectangle)
    (hc : ∀ r ∈ rs, quarticRectangleCheck T a r = true) :
    ∀ r ∈ rs.toFinset, quarticRectangleCheck T a r = true := by
  intro r hr
  exact hc r (List.mem_toFinset.mp hr)
theorem rectangleList_sum (rs : List GridRectangle) (hn : rs.Nodup) :
    ∑ r ∈ rs.toFinset, r.areaUnits = (rs.map GridRectangle.areaUnits).sum :=
  List.sum_toFinset _ hn
end EHP
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P000To008
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 0 8) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (dP (-1545233) 24) (dP 2 24)), (.Icc (dP (-16856930) 24) (dP (-16628163) 24))⟩
  J := ⟨(.Icc (dP (-2) 24) (dP 1788947 24)), (.Icc (dP 14007626 24) (dP 14291436 24))⟩
  C := ⟨(.Icc (dP 7897516 24) (dP 8132313 24)), (.Icc (dP (-738653) 24) (dP 811211 24))⟩
  Z := ⟨(.Icc (dP (-14223857) 24) (dP (-14177478) 24)), (.Icc (dP (-476624) 24) (dP 2 24))⟩
  F := (444745 / 524288)
  G := (8060385 / 16777216)
  gamma := (14433015 / 16777216)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input_checked : quarticInputCheck parameterBox 60 input = true := by decide +kernel
end EHP.QuarticCertificates.S2P000To008
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P000To008
def rc000 : GridRectangle := ⟨56, 64, 112, 120⟩
def ck000 : quarticRectangleCheck TrigTable.entry input rc000 = true := by decide +kernel
def rc001 : GridRectangle := ⟨88, 96, 88, 96⟩
def ck001 : quarticRectangleCheck TrigTable.entry input rc001 = true := by decide +kernel
def rc002 : GridRectangle := ⟨64, 72, 104, 112⟩
def ck002 : quarticRectangleCheck TrigTable.entry input rc002 = true := by decide +kernel
def rc003 : GridRectangle := ⟨72, 80, 96, 104⟩
def ck003 : quarticRectangleCheck TrigTable.entry input rc003 = true := by decide +kernel
def rc004 : GridRectangle := ⟨72, 80, 104, 112⟩
def ck004 : quarticRectangleCheck TrigTable.entry input rc004 = true := by decide +kernel
def rc005 : GridRectangle := ⟨64, 72, 112, 120⟩
def ck005 : quarticRectangleCheck TrigTable.entry input rc005 = true := by decide +kernel
def rc006 : GridRectangle := ⟨64, 72, 120, 128⟩
def ck006 : quarticRectangleCheck TrigTable.entry input rc006 = true := by decide +kernel
def rc007 : GridRectangle := ⟨72, 80, 112, 120⟩
def ck007 : quarticRectangleCheck TrigTable.entry input rc007 = true := by decide +kernel
def rc008 : GridRectangle := ⟨80, 88, 96, 104⟩
def ck008 : quarticRectangleCheck TrigTable.entry input rc008 = true := by decide +kernel
def rc009 : GridRectangle := ⟨80, 88, 104, 112⟩
def ck009 : quarticRectangleCheck TrigTable.entry input rc009 = true := by decide +kernel
def rc010 : GridRectangle := ⟨88, 96, 96, 104⟩
def ck010 : quarticRectangleCheck TrigTable.entry input rc010 = true := by decide +kernel
def rc011 : GridRectangle := ⟨96, 104, 88, 96⟩
def ck011 : quarticRectangleCheck TrigTable.entry input rc011 = true := by decide +kernel
def rc012 : GridRectangle := ⟨96, 104, 96, 104⟩
def ck012 : quarticRectangleCheck TrigTable.entry input rc012 = true := by decide +kernel
def rc013 : GridRectangle := ⟨120, 128, 112, 120⟩
def ck013 : quarticRectangleCheck TrigTable.entry input rc013 = true := by decide +kernel
def rc014 : GridRectangle := ⟨120, 128, 120, 128⟩
def ck014 : quarticRectangleCheck TrigTable.entry input rc014 = true := by decide +kernel
def rc015 : GridRectangle := ⟨112, 120, 128, 136⟩
def ck015 : quarticRectangleCheck TrigTable.entry input rc015 = true := by decide +kernel
def rc016 : GridRectangle := ⟨120, 128, 128, 136⟩
def ck016 : quarticRectangleCheck TrigTable.entry input rc016 = true := by decide +kernel
def rc017 : GridRectangle := ⟨120, 128, 136, 144⟩
def ck017 : quarticRectangleCheck TrigTable.entry input rc017 = true := by decide +kernel
def rc018 : GridRectangle := ⟨128, 136, 112, 120⟩
def ck018 : quarticRectangleCheck TrigTable.entry input rc018 = true := by decide +kernel
def rc019 : GridRectangle := ⟨128, 136, 120, 128⟩
def ck019 : quarticRectangleCheck TrigTable.entry input rc019 = true := by decide +kernel
def rc020 : GridRectangle := ⟨136, 144, 120, 128⟩
def ck020 : quarticRectangleCheck TrigTable.entry input rc020 = true := by decide +kernel
def rc021 : GridRectangle := ⟨128, 136, 128, 136⟩
def ck021 : quarticRectangleCheck TrigTable.entry input rc021 = true := by decide +kernel
def rc022 : GridRectangle := ⟨128, 136, 136, 144⟩
def ck022 : quarticRectangleCheck TrigTable.entry input rc022 = true := by decide +kernel
def rc023 : GridRectangle := ⟨136, 144, 128, 136⟩
def ck023 : quarticRectangleCheck TrigTable.entry input rc023 = true := by decide +kernel
def rc024 : GridRectangle := ⟨160, 168, 152, 160⟩
def ck024 : quarticRectangleCheck TrigTable.entry input rc024 = true := by decide +kernel
def rc025 : GridRectangle := ⟨168, 176, 144, 152⟩
def ck025 : quarticRectangleCheck TrigTable.entry input rc025 = true := by decide +kernel
def rc026 : GridRectangle := ⟨168, 176, 152, 160⟩
def ck026 : quarticRectangleCheck TrigTable.entry input rc026 = true := by decide +kernel
def rc027 : GridRectangle := ⟨176, 184, 136, 144⟩
def ck027 : quarticRectangleCheck TrigTable.entry input rc027 = true := by decide +kernel
def rc028 : GridRectangle := ⟨184, 192, 128, 136⟩
def ck028 : quarticRectangleCheck TrigTable.entry input rc028 = true := by decide +kernel
def rc029 : GridRectangle := ⟨184, 192, 136, 144⟩
def ck029 : quarticRectangleCheck TrigTable.entry input rc029 = true := by decide +kernel
def rc030 : GridRectangle := ⟨176, 184, 144, 152⟩
def ck030 : quarticRectangleCheck TrigTable.entry input rc030 = true := by decide +kernel
def rc031 : GridRectangle := ⟨176, 184, 152, 160⟩
def ck031 : quarticRectangleCheck TrigTable.entry input rc031 = true := by decide +kernel
def rc032 : GridRectangle := ⟨184, 192, 144, 152⟩
def ck032 : quarticRectangleCheck TrigTable.entry input rc032 = true := by decide +kernel
def rc033 : GridRectangle := ⟨192, 200, 136, 144⟩
def ck033 : quarticRectangleCheck TrigTable.entry input rc033 = true := by decide +kernel
def rc034 : GridRectangle := ⟨192, 200, 144, 152⟩
def ck034 : quarticRectangleCheck TrigTable.entry input rc034 = true := by decide +kernel
def rc035 : GridRectangle := ⟨56, 60, 104, 112⟩
def ck035 : quarticRectangleCheck TrigTable.entry input rc035 = true := by decide +kernel
def rc036 : GridRectangle := ⟨60, 64, 104, 112⟩
def ck036 : quarticRectangleCheck TrigTable.entry input rc036 = true := by decide +kernel
def rc037 : GridRectangle := ⟨48, 52, 112, 120⟩
def ck037 : quarticRectangleCheck TrigTable.entry input rc037 = true := by decide +kernel
def rc038 : GridRectangle := ⟨52, 56, 112, 120⟩
def ck038 : quarticRectangleCheck TrigTable.entry input rc038 = true := by decide +kernel
def rc039 : GridRectangle := ⟨52, 56, 120, 128⟩
def ck039 : quarticRectangleCheck TrigTable.entry input rc039 = true := by decide +kernel
def rc040 : GridRectangle := ⟨56, 60, 120, 128⟩
def ck040 : quarticRectangleCheck TrigTable.entry input rc040 = true := by decide +kernel
def rc041 : GridRectangle := ⟨60, 64, 120, 128⟩
def ck041 : quarticRectangleCheck TrigTable.entry input rc041 = true := by decide +kernel
def rc042 : GridRectangle := ⟨84, 88, 88, 96⟩
def ck042 : quarticRectangleCheck TrigTable.entry input rc042 = true := by decide +kernel
def rc043 : GridRectangle := ⟨68, 72, 96, 104⟩
def ck043 : quarticRectangleCheck TrigTable.entry input rc043 = true := by decide +kernel
def rc044 : GridRectangle := ⟨72, 76, 120, 128⟩
def ck044 : quarticRectangleCheck TrigTable.entry input rc044 = true := by decide +kernel
def rc045 : GridRectangle := ⟨76, 80, 120, 128⟩
def ck045 : quarticRectangleCheck TrigTable.entry input rc045 = true := by decide +kernel
def rc046 : GridRectangle := ⟨88, 92, 104, 112⟩
def ck046 : quarticRectangleCheck TrigTable.entry input rc046 = true := by decide +kernel
def rc047 : GridRectangle := ⟨80, 84, 112, 120⟩
def ck047 : quarticRectangleCheck TrigTable.entry input rc047 = true := by decide +kernel
def rc048 : GridRectangle := ⟨84, 88, 112, 120⟩
def ck048 : quarticRectangleCheck TrigTable.entry input rc048 = true := by decide +kernel
def rc049 : GridRectangle := ⟨80, 84, 120, 128⟩
def ck049 : quarticRectangleCheck TrigTable.entry input rc049 = true := by decide +kernel
def rc050 : GridRectangle := ⟨104, 108, 88, 96⟩
def ck050 : quarticRectangleCheck TrigTable.entry input rc050 = true := by decide +kernel
def rc051 : GridRectangle := ⟨104, 108, 96, 104⟩
def ck051 : quarticRectangleCheck TrigTable.entry input rc051 = true := by decide +kernel
def rc052 : GridRectangle := ⟨108, 112, 96, 104⟩
def ck052 : quarticRectangleCheck TrigTable.entry input rc052 = true := by decide +kernel
def rc053 : GridRectangle := ⟨112, 116, 96, 104⟩
def ck053 : quarticRectangleCheck TrigTable.entry input rc053 = true := by decide +kernel
def rc054 : GridRectangle := ⟨116, 120, 96, 104⟩
def ck054 : quarticRectangleCheck TrigTable.entry input rc054 = true := by decide +kernel
def rc055 : GridRectangle := ⟨116, 120, 104, 112⟩
def ck055 : quarticRectangleCheck TrigTable.entry input rc055 = true := by decide +kernel
def rc056 : GridRectangle := ⟨120, 124, 96, 104⟩
def ck056 : quarticRectangleCheck TrigTable.entry input rc056 = true := by decide +kernel
def rc057 : GridRectangle := ⟨120, 124, 104, 112⟩
def ck057 : quarticRectangleCheck TrigTable.entry input rc057 = true := by decide +kernel
def rc058 : GridRectangle := ⟨124, 128, 104, 112⟩
def ck058 : quarticRectangleCheck TrigTable.entry input rc058 = true := by decide +kernel
def rc059 : GridRectangle := ⟨112, 116, 112, 120⟩
def ck059 : quarticRectangleCheck TrigTable.entry input rc059 = true := by decide +kernel
def rc060 : GridRectangle := ⟨116, 120, 112, 120⟩
def ck060 : quarticRectangleCheck TrigTable.entry input rc060 = true := by decide +kernel
def rc061 : GridRectangle := ⟨112, 116, 120, 128⟩
def ck061 : quarticRectangleCheck TrigTable.entry input rc061 = true := by decide +kernel
def rc062 : GridRectangle := ⟨116, 120, 120, 128⟩
def ck062 : quarticRectangleCheck TrigTable.entry input rc062 = true := by decide +kernel
def rc063 : GridRectangle := ⟨108, 112, 128, 136⟩
def ck063 : quarticRectangleCheck TrigTable.entry input rc063 = true := by decide +kernel
end EHP.QuarticCertificates.S2P000To008
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P000To008
def rc064 : GridRectangle := ⟨116, 120, 136, 144⟩
def ck064 : quarticRectangleCheck TrigTable.entry input rc064 = true := by decide +kernel
def rc065 : GridRectangle := ⟨124, 128, 144, 152⟩
def ck065 : quarticRectangleCheck TrigTable.entry input rc065 = true := by decide +kernel
def rc066 : GridRectangle := ⟨128, 132, 104, 112⟩
def ck066 : quarticRectangleCheck TrigTable.entry input rc066 = true := by decide +kernel
def rc067 : GridRectangle := ⟨132, 136, 104, 112⟩
def ck067 : quarticRectangleCheck TrigTable.entry input rc067 = true := by decide +kernel
def rc068 : GridRectangle := ⟨136, 140, 112, 120⟩
def ck068 : quarticRectangleCheck TrigTable.entry input rc068 = true := by decide +kernel
def rc069 : GridRectangle := ⟨140, 144, 112, 120⟩
def ck069 : quarticRectangleCheck TrigTable.entry input rc069 = true := by decide +kernel
def rc070 : GridRectangle := ⟨144, 148, 120, 128⟩
def ck070 : quarticRectangleCheck TrigTable.entry input rc070 = true := by decide +kernel
def rc071 : GridRectangle := ⟨148, 152, 120, 128⟩
def ck071 : quarticRectangleCheck TrigTable.entry input rc071 = true := by decide +kernel
def rc072 : GridRectangle := ⟨136, 140, 136, 144⟩
def ck072 : quarticRectangleCheck TrigTable.entry input rc072 = true := by decide +kernel
def rc073 : GridRectangle := ⟨128, 132, 144, 152⟩
def ck073 : quarticRectangleCheck TrigTable.entry input rc073 = true := by decide +kernel
def rc074 : GridRectangle := ⟨132, 136, 144, 152⟩
def ck074 : quarticRectangleCheck TrigTable.entry input rc074 = true := by decide +kernel
def rc075 : GridRectangle := ⟨136, 140, 152, 160⟩
def ck075 : quarticRectangleCheck TrigTable.entry input rc075 = true := by decide +kernel
def rc076 : GridRectangle := ⟨140, 144, 152, 160⟩
def ck076 : quarticRectangleCheck TrigTable.entry input rc076 = true := by decide +kernel
def rc077 : GridRectangle := ⟨144, 148, 128, 136⟩
def ck077 : quarticRectangleCheck TrigTable.entry input rc077 = true := by decide +kernel
def rc078 : GridRectangle := ⟨144, 148, 152, 160⟩
def ck078 : quarticRectangleCheck TrigTable.entry input rc078 = true := by decide +kernel
def rc079 : GridRectangle := ⟨148, 152, 152, 160⟩
def ck079 : quarticRectangleCheck TrigTable.entry input rc079 = true := by decide +kernel
def rc080 : GridRectangle := ⟨152, 156, 152, 160⟩
def ck080 : quarticRectangleCheck TrigTable.entry input rc080 = true := by decide +kernel
def rc081 : GridRectangle := ⟨156, 160, 152, 160⟩
def ck081 : quarticRectangleCheck TrigTable.entry input rc081 = true := by decide +kernel
def rc082 : GridRectangle := ⟨156, 160, 160, 168⟩
def ck082 : quarticRectangleCheck TrigTable.entry input rc082 = true := by decide +kernel
def rc083 : GridRectangle := ⟨172, 176, 136, 144⟩
def ck083 : quarticRectangleCheck TrigTable.entry input rc083 = true := by decide +kernel
def rc084 : GridRectangle := ⟨164, 168, 144, 152⟩
def ck084 : quarticRectangleCheck TrigTable.entry input rc084 = true := by decide +kernel
def rc085 : GridRectangle := ⟨176, 180, 128, 136⟩
def ck085 : quarticRectangleCheck TrigTable.entry input rc085 = true := by decide +kernel
def rc086 : GridRectangle := ⟨180, 184, 128, 136⟩
def ck086 : quarticRectangleCheck TrigTable.entry input rc086 = true := by decide +kernel
def rc087 : GridRectangle := ⟨184, 188, 152, 160⟩
def ck087 : quarticRectangleCheck TrigTable.entry input rc087 = true := by decide +kernel
def rc088 : GridRectangle := ⟨160, 164, 160, 168⟩
def ck088 : quarticRectangleCheck TrigTable.entry input rc088 = true := by decide +kernel
def rc089 : GridRectangle := ⟨192, 196, 128, 136⟩
def ck089 : quarticRectangleCheck TrigTable.entry input rc089 = true := by decide +kernel
def rc090 : GridRectangle := ⟨196, 200, 128, 136⟩
def ck090 : quarticRectangleCheck TrigTable.entry input rc090 = true := by decide +kernel
def rc091 : GridRectangle := ⟨200, 204, 128, 136⟩
def ck091 : quarticRectangleCheck TrigTable.entry input rc091 = true := by decide +kernel
def rc092 : GridRectangle := ⟨200, 204, 136, 144⟩
def ck092 : quarticRectangleCheck TrigTable.entry input rc092 = true := by decide +kernel
def rc093 : GridRectangle := ⟨204, 208, 136, 144⟩
def ck093 : quarticRectangleCheck TrigTable.entry input rc093 = true := by decide +kernel
def rc094 : GridRectangle := ⟨44, 48, 116, 120⟩
def ck094 : quarticRectangleCheck TrigTable.entry input rc094 = true := by decide +kernel
def rc095 : GridRectangle := ⟨44, 48, 120, 124⟩
def ck095 : quarticRectangleCheck TrigTable.entry input rc095 = true := by decide +kernel
def rc096 : GridRectangle := ⟨52, 56, 108, 112⟩
def ck096 : quarticRectangleCheck TrigTable.entry input rc096 = true := by decide +kernel
def rc097 : GridRectangle := ⟨60, 64, 100, 104⟩
def ck097 : quarticRectangleCheck TrigTable.entry input rc097 = true := by decide +kernel
def rc098 : GridRectangle := ⟨48, 52, 120, 124⟩
def ck098 : quarticRectangleCheck TrigTable.entry input rc098 = true := by decide +kernel
def rc099 : GridRectangle := ⟨48, 52, 124, 128⟩
def ck099 : quarticRectangleCheck TrigTable.entry input rc099 = true := by decide +kernel
def rc100 : GridRectangle := ⟨72, 76, 92, 96⟩
def ck100 : quarticRectangleCheck TrigTable.entry input rc100 = true := by decide +kernel
def rc101 : GridRectangle := ⟨76, 80, 92, 96⟩
def ck101 : quarticRectangleCheck TrigTable.entry input rc101 = true := by decide +kernel
def rc102 : GridRectangle := ⟨80, 84, 92, 96⟩
def ck102 : quarticRectangleCheck TrigTable.entry input rc102 = true := by decide +kernel
def rc103 : GridRectangle := ⟨64, 68, 96, 100⟩
def ck103 : quarticRectangleCheck TrigTable.entry input rc103 = true := by decide +kernel
def rc104 : GridRectangle := ⟨64, 68, 100, 104⟩
def ck104 : quarticRectangleCheck TrigTable.entry input rc104 = true := by decide +kernel
def rc105 : GridRectangle := ⟨92, 96, 104, 108⟩
def ck105 : quarticRectangleCheck TrigTable.entry input rc105 = true := by decide +kernel
def rc106 : GridRectangle := ⟨92, 96, 108, 112⟩
def ck106 : quarticRectangleCheck TrigTable.entry input rc106 = true := by decide +kernel
def rc107 : GridRectangle := ⟨84, 88, 120, 124⟩
def ck107 : quarticRectangleCheck TrigTable.entry input rc107 = true := by decide +kernel
def rc108 : GridRectangle := ⟨84, 88, 124, 128⟩
def ck108 : quarticRectangleCheck TrigTable.entry input rc108 = true := by decide +kernel
def rc109 : GridRectangle := ⟨88, 92, 112, 116⟩
def ck109 : quarticRectangleCheck TrigTable.entry input rc109 = true := by decide +kernel
def rc110 : GridRectangle := ⟨88, 92, 116, 120⟩
def ck110 : quarticRectangleCheck TrigTable.entry input rc110 = true := by decide +kernel
def rc111 : GridRectangle := ⟨92, 96, 112, 116⟩
def ck111 : quarticRectangleCheck TrigTable.entry input rc111 = true := by decide +kernel
def rc112 : GridRectangle := ⟨108, 112, 88, 92⟩
def ck112 : quarticRectangleCheck TrigTable.entry input rc112 = true := by decide +kernel
def rc113 : GridRectangle := ⟨108, 112, 92, 96⟩
def ck113 : quarticRectangleCheck TrigTable.entry input rc113 = true := by decide +kernel
def rc114 : GridRectangle := ⟨112, 116, 92, 96⟩
def ck114 : quarticRectangleCheck TrigTable.entry input rc114 = true := by decide +kernel
def rc115 : GridRectangle := ⟨116, 120, 92, 96⟩
def ck115 : quarticRectangleCheck TrigTable.entry input rc115 = true := by decide +kernel
def rc116 : GridRectangle := ⟨96, 100, 104, 108⟩
def ck116 : quarticRectangleCheck TrigTable.entry input rc116 = true := by decide +kernel
def rc117 : GridRectangle := ⟨96, 100, 108, 112⟩
def ck117 : quarticRectangleCheck TrigTable.entry input rc117 = true := by decide +kernel
def rc118 : GridRectangle := ⟨100, 104, 104, 108⟩
def ck118 : quarticRectangleCheck TrigTable.entry input rc118 = true := by decide +kernel
def rc119 : GridRectangle := ⟨100, 104, 108, 112⟩
def ck119 : quarticRectangleCheck TrigTable.entry input rc119 = true := by decide +kernel
def rc120 : GridRectangle := ⟨104, 108, 104, 108⟩
def ck120 : quarticRectangleCheck TrigTable.entry input rc120 = true := by decide +kernel
def rc121 : GridRectangle := ⟨104, 108, 108, 112⟩
def ck121 : quarticRectangleCheck TrigTable.entry input rc121 = true := by decide +kernel
def rc122 : GridRectangle := ⟨108, 112, 104, 108⟩
def ck122 : quarticRectangleCheck TrigTable.entry input rc122 = true := by decide +kernel
def rc123 : GridRectangle := ⟨108, 112, 108, 112⟩
def ck123 : quarticRectangleCheck TrigTable.entry input rc123 = true := by decide +kernel
def rc124 : GridRectangle := ⟨108, 112, 120, 124⟩
def ck124 : quarticRectangleCheck TrigTable.entry input rc124 = true := by decide +kernel
def rc125 : GridRectangle := ⟨108, 112, 124, 128⟩
def ck125 : quarticRectangleCheck TrigTable.entry input rc125 = true := by decide +kernel
def rc126 : GridRectangle := ⟨112, 116, 104, 108⟩
def ck126 : quarticRectangleCheck TrigTable.entry input rc126 = true := by decide +kernel
def rc127 : GridRectangle := ⟨112, 116, 108, 112⟩
def ck127 : quarticRectangleCheck TrigTable.entry input rc127 = true := by decide +kernel
end EHP.QuarticCertificates.S2P000To008
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P000To008
def rc128 : GridRectangle := ⟨124, 128, 96, 100⟩
def ck128 : quarticRectangleCheck TrigTable.entry input rc128 = true := by decide +kernel
def rc129 : GridRectangle := ⟨124, 128, 100, 104⟩
def ck129 : quarticRectangleCheck TrigTable.entry input rc129 = true := by decide +kernel
def rc130 : GridRectangle := ⟨56, 60, 128, 132⟩
def ck130 : quarticRectangleCheck TrigTable.entry input rc130 = true := by decide +kernel
def rc131 : GridRectangle := ⟨60, 64, 128, 132⟩
def ck131 : quarticRectangleCheck TrigTable.entry input rc131 = true := by decide +kernel
def rc132 : GridRectangle := ⟨64, 68, 128, 132⟩
def ck132 : quarticRectangleCheck TrigTable.entry input rc132 = true := by decide +kernel
def rc133 : GridRectangle := ⟨64, 68, 132, 136⟩
def ck133 : quarticRectangleCheck TrigTable.entry input rc133 = true := by decide +kernel
def rc134 : GridRectangle := ⟨68, 72, 128, 132⟩
def ck134 : quarticRectangleCheck TrigTable.entry input rc134 = true := by decide +kernel
def rc135 : GridRectangle := ⟨72, 76, 128, 132⟩
def ck135 : quarticRectangleCheck TrigTable.entry input rc135 = true := by decide +kernel
def rc136 : GridRectangle := ⟨76, 80, 128, 132⟩
def ck136 : quarticRectangleCheck TrigTable.entry input rc136 = true := by decide +kernel
def rc137 : GridRectangle := ⟨104, 108, 128, 132⟩
def ck137 : quarticRectangleCheck TrigTable.entry input rc137 = true := by decide +kernel
def rc138 : GridRectangle := ⟨104, 108, 132, 136⟩
def ck138 : quarticRectangleCheck TrigTable.entry input rc138 = true := by decide +kernel
def rc139 : GridRectangle := ⟨108, 112, 136, 140⟩
def ck139 : quarticRectangleCheck TrigTable.entry input rc139 = true := by decide +kernel
def rc140 : GridRectangle := ⟨112, 116, 136, 140⟩
def ck140 : quarticRectangleCheck TrigTable.entry input rc140 = true := by decide +kernel
def rc141 : GridRectangle := ⟨112, 116, 140, 144⟩
def ck141 : quarticRectangleCheck TrigTable.entry input rc141 = true := by decide +kernel
def rc142 : GridRectangle := ⟨116, 120, 144, 148⟩
def ck142 : quarticRectangleCheck TrigTable.entry input rc142 = true := by decide +kernel
def rc143 : GridRectangle := ⟨120, 124, 144, 148⟩
def ck143 : quarticRectangleCheck TrigTable.entry input rc143 = true := by decide +kernel
def rc144 : GridRectangle := ⟨120, 124, 148, 152⟩
def ck144 : quarticRectangleCheck TrigTable.entry input rc144 = true := by decide +kernel
def rc145 : GridRectangle := ⟨124, 128, 152, 156⟩
def ck145 : quarticRectangleCheck TrigTable.entry input rc145 = true := by decide +kernel
def rc146 : GridRectangle := ⟨128, 132, 100, 104⟩
def ck146 : quarticRectangleCheck TrigTable.entry input rc146 = true := by decide +kernel
def rc147 : GridRectangle := ⟨136, 140, 108, 112⟩
def ck147 : quarticRectangleCheck TrigTable.entry input rc147 = true := by decide +kernel
def rc148 : GridRectangle := ⟨144, 148, 112, 116⟩
def ck148 : quarticRectangleCheck TrigTable.entry input rc148 = true := by decide +kernel
def rc149 : GridRectangle := ⟨144, 148, 116, 120⟩
def ck149 : quarticRectangleCheck TrigTable.entry input rc149 = true := by decide +kernel
def rc150 : GridRectangle := ⟨152, 156, 124, 128⟩
def ck150 : quarticRectangleCheck TrigTable.entry input rc150 = true := by decide +kernel
def rc151 : GridRectangle := ⟨180, 184, 124, 128⟩
def ck151 : quarticRectangleCheck TrigTable.entry input rc151 = true := by decide +kernel
def rc152 : GridRectangle := ⟨184, 188, 124, 128⟩
def ck152 : quarticRectangleCheck TrigTable.entry input rc152 = true := by decide +kernel
def rc153 : GridRectangle := ⟨188, 192, 124, 128⟩
def ck153 : quarticRectangleCheck TrigTable.entry input rc153 = true := by decide +kernel
def rc154 : GridRectangle := ⟨192, 196, 124, 128⟩
def ck154 : quarticRectangleCheck TrigTable.entry input rc154 = true := by decide +kernel
def rc155 : GridRectangle := ⟨196, 200, 124, 128⟩
def ck155 : quarticRectangleCheck TrigTable.entry input rc155 = true := by decide +kernel
def rc156 : GridRectangle := ⟨200, 204, 124, 128⟩
def ck156 : quarticRectangleCheck TrigTable.entry input rc156 = true := by decide +kernel
def rc157 : GridRectangle := ⟨140, 144, 136, 140⟩
def ck157 : quarticRectangleCheck TrigTable.entry input rc157 = true := by decide +kernel
def rc158 : GridRectangle := ⟨140, 144, 140, 144⟩
def ck158 : quarticRectangleCheck TrigTable.entry input rc158 = true := by decide +kernel
def rc159 : GridRectangle := ⟨128, 132, 152, 156⟩
def ck159 : quarticRectangleCheck TrigTable.entry input rc159 = true := by decide +kernel
def rc160 : GridRectangle := ⟨132, 136, 152, 156⟩
def ck160 : quarticRectangleCheck TrigTable.entry input rc160 = true := by decide +kernel
def rc161 : GridRectangle := ⟨132, 136, 156, 160⟩
def ck161 : quarticRectangleCheck TrigTable.entry input rc161 = true := by decide +kernel
def rc162 : GridRectangle := ⟨136, 140, 144, 148⟩
def ck162 : quarticRectangleCheck TrigTable.entry input rc162 = true := by decide +kernel
def rc163 : GridRectangle := ⟨136, 140, 148, 152⟩
def ck163 : quarticRectangleCheck TrigTable.entry input rc163 = true := by decide +kernel
def rc164 : GridRectangle := ⟨140, 144, 144, 148⟩
def ck164 : quarticRectangleCheck TrigTable.entry input rc164 = true := by decide +kernel
def rc165 : GridRectangle := ⟨140, 144, 148, 152⟩
def ck165 : quarticRectangleCheck TrigTable.entry input rc165 = true := by decide +kernel
def rc166 : GridRectangle := ⟨148, 152, 128, 132⟩
def ck166 : quarticRectangleCheck TrigTable.entry input rc166 = true := by decide +kernel
def rc167 : GridRectangle := ⟨144, 148, 136, 140⟩
def ck167 : quarticRectangleCheck TrigTable.entry input rc167 = true := by decide +kernel
def rc168 : GridRectangle := ⟨144, 148, 144, 148⟩
def ck168 : quarticRectangleCheck TrigTable.entry input rc168 = true := by decide +kernel
def rc169 : GridRectangle := ⟨144, 148, 148, 152⟩
def ck169 : quarticRectangleCheck TrigTable.entry input rc169 = true := by decide +kernel
def rc170 : GridRectangle := ⟨148, 152, 148, 152⟩
def ck170 : quarticRectangleCheck TrigTable.entry input rc170 = true := by decide +kernel
def rc171 : GridRectangle := ⟨152, 156, 148, 152⟩
def ck171 : quarticRectangleCheck TrigTable.entry input rc171 = true := by decide +kernel
def rc172 : GridRectangle := ⟨156, 160, 144, 148⟩
def ck172 : quarticRectangleCheck TrigTable.entry input rc172 = true := by decide +kernel
def rc173 : GridRectangle := ⟨156, 160, 148, 152⟩
def ck173 : quarticRectangleCheck TrigTable.entry input rc173 = true := by decide +kernel
def rc174 : GridRectangle := ⟨140, 144, 160, 164⟩
def ck174 : quarticRectangleCheck TrigTable.entry input rc174 = true := by decide +kernel
def rc175 : GridRectangle := ⟨144, 148, 160, 164⟩
def ck175 : quarticRectangleCheck TrigTable.entry input rc175 = true := by decide +kernel
def rc176 : GridRectangle := ⟨148, 152, 160, 164⟩
def ck176 : quarticRectangleCheck TrigTable.entry input rc176 = true := by decide +kernel
def rc177 : GridRectangle := ⟨152, 156, 160, 164⟩
def ck177 : quarticRectangleCheck TrigTable.entry input rc177 = true := by decide +kernel
def rc178 : GridRectangle := ⟨152, 156, 164, 168⟩
def ck178 : quarticRectangleCheck TrigTable.entry input rc178 = true := by decide +kernel
def rc179 : GridRectangle := ⟨164, 168, 140, 144⟩
def ck179 : quarticRectangleCheck TrigTable.entry input rc179 = true := by decide +kernel
def rc180 : GridRectangle := ⟨168, 172, 132, 136⟩
def ck180 : quarticRectangleCheck TrigTable.entry input rc180 = true := by decide +kernel
def rc181 : GridRectangle := ⟨172, 176, 128, 132⟩
def ck181 : quarticRectangleCheck TrigTable.entry input rc181 = true := by decide +kernel
def rc182 : GridRectangle := ⟨172, 176, 132, 136⟩
def ck182 : quarticRectangleCheck TrigTable.entry input rc182 = true := by decide +kernel
def rc183 : GridRectangle := ⟨168, 172, 136, 140⟩
def ck183 : quarticRectangleCheck TrigTable.entry input rc183 = true := by decide +kernel
def rc184 : GridRectangle := ⟨168, 172, 140, 144⟩
def ck184 : quarticRectangleCheck TrigTable.entry input rc184 = true := by decide +kernel
def rc185 : GridRectangle := ⟨160, 164, 144, 148⟩
def ck185 : quarticRectangleCheck TrigTable.entry input rc185 = true := by decide +kernel
def rc186 : GridRectangle := ⟨160, 164, 148, 152⟩
def ck186 : quarticRectangleCheck TrigTable.entry input rc186 = true := by decide +kernel
def rc187 : GridRectangle := ⟨188, 192, 152, 156⟩
def ck187 : quarticRectangleCheck TrigTable.entry input rc187 = true := by decide +kernel
def rc188 : GridRectangle := ⟨188, 192, 156, 160⟩
def ck188 : quarticRectangleCheck TrigTable.entry input rc188 = true := by decide +kernel
def rc189 : GridRectangle := ⟨164, 168, 160, 164⟩
def ck189 : quarticRectangleCheck TrigTable.entry input rc189 = true := by decide +kernel
def rc190 : GridRectangle := ⟨164, 168, 164, 168⟩
def ck190 : quarticRectangleCheck TrigTable.entry input rc190 = true := by decide +kernel
def rc191 : GridRectangle := ⟨168, 172, 160, 164⟩
def ck191 : quarticRectangleCheck TrigTable.entry input rc191 = true := by decide +kernel
end EHP.QuarticCertificates.S2P000To008
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P000To008
def rc192 : GridRectangle := ⟨172, 176, 160, 164⟩
def ck192 : quarticRectangleCheck TrigTable.entry input rc192 = true := by decide +kernel
def rc193 : GridRectangle := ⟨176, 180, 160, 164⟩
def ck193 : quarticRectangleCheck TrigTable.entry input rc193 = true := by decide +kernel
def rc194 : GridRectangle := ⟨180, 184, 160, 164⟩
def ck194 : quarticRectangleCheck TrigTable.entry input rc194 = true := by decide +kernel
def rc195 : GridRectangle := ⟨204, 208, 128, 132⟩
def ck195 : quarticRectangleCheck TrigTable.entry input rc195 = true := by decide +kernel
def rc196 : GridRectangle := ⟨204, 208, 132, 136⟩
def ck196 : quarticRectangleCheck TrigTable.entry input rc196 = true := by decide +kernel
def rc197 : GridRectangle := ⟨192, 196, 152, 156⟩
def ck197 : quarticRectangleCheck TrigTable.entry input rc197 = true := by decide +kernel
def rc198 : GridRectangle := ⟨200, 204, 144, 148⟩
def ck198 : quarticRectangleCheck TrigTable.entry input rc198 = true := by decide +kernel
def rc199 : GridRectangle := ⟨204, 208, 144, 148⟩
def ck199 : quarticRectangleCheck TrigTable.entry input rc199 = true := by decide +kernel
def rc200 : GridRectangle := ⟨208, 212, 128, 132⟩
def ck200 : quarticRectangleCheck TrigTable.entry input rc200 = true := by decide +kernel
def rc201 : GridRectangle := ⟨208, 212, 132, 136⟩
def ck201 : quarticRectangleCheck TrigTable.entry input rc201 = true := by decide +kernel
def rc202 : GridRectangle := ⟨208, 212, 136, 140⟩
def ck202 : quarticRectangleCheck TrigTable.entry input rc202 = true := by decide +kernel
def rc203 : GridRectangle := ⟨42, 44, 116, 120⟩
def ck203 : quarticRectangleCheck TrigTable.entry input rc203 = true := by decide +kernel
def rc204 : GridRectangle := ⟨46, 48, 112, 116⟩
def ck204 : quarticRectangleCheck TrigTable.entry input rc204 = true := by decide +kernel
def rc205 : GridRectangle := ⟨40, 42, 120, 124⟩
def ck205 : quarticRectangleCheck TrigTable.entry input rc205 = true := by decide +kernel
def rc206 : GridRectangle := ⟨42, 44, 120, 124⟩
def ck206 : quarticRectangleCheck TrigTable.entry input rc206 = true := by decide +kernel
def rc207 : GridRectangle := ⟨40, 42, 124, 128⟩
def ck207 : quarticRectangleCheck TrigTable.entry input rc207 = true := by decide +kernel
def rc208 : GridRectangle := ⟨42, 44, 124, 128⟩
def ck208 : quarticRectangleCheck TrigTable.entry input rc208 = true := by decide +kernel
def rc209 : GridRectangle := ⟨44, 46, 124, 128⟩
def ck209 : quarticRectangleCheck TrigTable.entry input rc209 = true := by decide +kernel
def rc210 : GridRectangle := ⟨46, 48, 124, 128⟩
def ck210 : quarticRectangleCheck TrigTable.entry input rc210 = true := by decide +kernel
def rc211 : GridRectangle := ⟨50, 52, 108, 112⟩
def ck211 : quarticRectangleCheck TrigTable.entry input rc211 = true := by decide +kernel
end EHP.QuarticCertificates.S2P000To008
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P000To008
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangleList : List GridRectangle :=
  [rc000, rc001, rc002, rc003, rc004, rc005, rc006, rc007, rc008, rc009, rc010, rc011, rc012, rc013, rc014, rc015, rc016, rc017, rc018, rc019, rc020, rc021, rc022, rc023, rc024, rc025, rc026, rc027, rc028, rc029, rc030, rc031, rc032, rc033, rc034, rc035, rc036, rc037, rc038, rc039, rc040, rc041, rc042, rc043, rc044, rc045, rc046, rc047, rc048, rc049, rc050, rc051, rc052, rc053, rc054, rc055, rc056, rc057, rc058, rc059, rc060, rc061, rc062, rc063, rc064, rc065, rc066, rc067, rc068, rc069, rc070, rc071, rc072, rc073, rc074, rc075, rc076, rc077, rc078, rc079, rc080, rc081, rc082, rc083, rc084, rc085, rc086, rc087, rc088, rc089, rc090, rc091, rc092, rc093, rc094, rc095, rc096, rc097, rc098, rc099, rc100, rc101, rc102, rc103, rc104, rc105, rc106, rc107, rc108, rc109, rc110, rc111, rc112, rc113, rc114, rc115, rc116, rc117, rc118, rc119, rc120, rc121, rc122, rc123, rc124, rc125, rc126, rc127, rc128, rc129, rc130, rc131, rc132, rc133, rc134, rc135, rc136, rc137, rc138, rc139, rc140, rc141, rc142, rc143, rc144, rc145, rc146, rc147, rc148, rc149, rc150, rc151, rc152, rc153, rc154, rc155, rc156, rc157, rc158, rc159, rc160, rc161, rc162, rc163, rc164, rc165, rc166, rc167, rc168, rc169, rc170, rc171, rc172, rc173, rc174, rc175, rc176, rc177, rc178, rc179, rc180, rc181, rc182, rc183, rc184, rc185, rc186, rc187, rc188, rc189, rc190, rc191, rc192, rc193, rc194, rc195, rc196, rc197, rc198, rc199, rc200, rc201, rc202, rc203, rc204, rc205, rc206, rc207, rc208, rc209, rc210, rc211]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles : Finset GridRectangle := rectangleList.toFinset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def list_valid : ∀ r ∈ rectangleList, r.valid := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def list_separated : rectangleList.Pairwise GridRectangle.separated := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def list_nodup : rectangleList.Nodup := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles_valid : ∀ r ∈ rectangles, r.valid := rectangleList_valid rectangleList list_valid
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles_separated : ∀ r ∈ rectangles, ∀ s ∈ rectangles, r ≠ s → r.separated s :=
  rectangleList_separated rectangleList list_separated
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def list_checked : ∀ r ∈ rectangleList, quarticRectangleCheck TrigTable.entry input r = true := by
  unfold rectangleList
  exact List.forall_mem_cons.mpr ⟨ck000, List.forall_mem_cons.mpr ⟨ck001, List.forall_mem_cons.mpr ⟨ck002, List.forall_mem_cons.mpr ⟨ck003, List.forall_mem_cons.mpr ⟨ck004, List.forall_mem_cons.mpr ⟨ck005, List.forall_mem_cons.mpr ⟨ck006, List.forall_mem_cons.mpr ⟨ck007, List.forall_mem_cons.mpr ⟨ck008, List.forall_mem_cons.mpr ⟨ck009, List.forall_mem_cons.mpr ⟨ck010, List.forall_mem_cons.mpr ⟨ck011, List.forall_mem_cons.mpr ⟨ck012, List.forall_mem_cons.mpr ⟨ck013, List.forall_mem_cons.mpr ⟨ck014, List.forall_mem_cons.mpr ⟨ck015, List.forall_mem_cons.mpr ⟨ck016, List.forall_mem_cons.mpr ⟨ck017, List.forall_mem_cons.mpr ⟨ck018, List.forall_mem_cons.mpr ⟨ck019, List.forall_mem_cons.mpr ⟨ck020, List.forall_mem_cons.mpr ⟨ck021, List.forall_mem_cons.mpr ⟨ck022, List.forall_mem_cons.mpr ⟨ck023, List.forall_mem_cons.mpr ⟨ck024, List.forall_mem_cons.mpr ⟨ck025, List.forall_mem_cons.mpr ⟨ck026, List.forall_mem_cons.mpr ⟨ck027, List.forall_mem_cons.mpr ⟨ck028, List.forall_mem_cons.mpr ⟨ck029, List.forall_mem_cons.mpr ⟨ck030, List.forall_mem_cons.mpr ⟨ck031, List.forall_mem_cons.mpr ⟨ck032, List.forall_mem_cons.mpr ⟨ck033, List.forall_mem_cons.mpr ⟨ck034, List.forall_mem_cons.mpr ⟨ck035, List.forall_mem_cons.mpr ⟨ck036, List.forall_mem_cons.mpr ⟨ck037, List.forall_mem_cons.mpr ⟨ck038, List.forall_mem_cons.mpr ⟨ck039, List.forall_mem_cons.mpr ⟨ck040, List.forall_mem_cons.mpr ⟨ck041, List.forall_mem_cons.mpr ⟨ck042, List.forall_mem_cons.mpr ⟨ck043, List.forall_mem_cons.mpr ⟨ck044, List.forall_mem_cons.mpr ⟨ck045, List.forall_mem_cons.mpr ⟨ck046, List.forall_mem_cons.mpr ⟨ck047, List.forall_mem_cons.mpr ⟨ck048, List.forall_mem_cons.mpr ⟨ck049, List.forall_mem_cons.mpr ⟨ck050, List.forall_mem_cons.mpr ⟨ck051, List.forall_mem_cons.mpr ⟨ck052, List.forall_mem_cons.mpr ⟨ck053, List.forall_mem_cons.mpr ⟨ck054, List.forall_mem_cons.mpr ⟨ck055, List.forall_mem_cons.mpr ⟨ck056, List.forall_mem_cons.mpr ⟨ck057, List.forall_mem_cons.mpr ⟨ck058, List.forall_mem_cons.mpr ⟨ck059, List.forall_mem_cons.mpr ⟨ck060, List.forall_mem_cons.mpr ⟨ck061, List.forall_mem_cons.mpr ⟨ck062, List.forall_mem_cons.mpr ⟨ck063, List.forall_mem_cons.mpr ⟨ck064, List.forall_mem_cons.mpr ⟨ck065, List.forall_mem_cons.mpr ⟨ck066, List.forall_mem_cons.mpr ⟨ck067, List.forall_mem_cons.mpr ⟨ck068, List.forall_mem_cons.mpr ⟨ck069, List.forall_mem_cons.mpr ⟨ck070, List.forall_mem_cons.mpr ⟨ck071, List.forall_mem_cons.mpr ⟨ck072, List.forall_mem_cons.mpr ⟨ck073, List.forall_mem_cons.mpr ⟨ck074, List.forall_mem_cons.mpr ⟨ck075, List.forall_mem_cons.mpr ⟨ck076, List.forall_mem_cons.mpr ⟨ck077, List.forall_mem_cons.mpr ⟨ck078, List.forall_mem_cons.mpr ⟨ck079, List.forall_mem_cons.mpr ⟨ck080, List.forall_mem_cons.mpr ⟨ck081, List.forall_mem_cons.mpr ⟨ck082, List.forall_mem_cons.mpr ⟨ck083, List.forall_mem_cons.mpr ⟨ck084, List.forall_mem_cons.mpr ⟨ck085, List.forall_mem_cons.mpr ⟨ck086, List.forall_mem_cons.mpr ⟨ck087, List.forall_mem_cons.mpr ⟨ck088, List.forall_mem_cons.mpr ⟨ck089, List.forall_mem_cons.mpr ⟨ck090, List.forall_mem_cons.mpr ⟨ck091, List.forall_mem_cons.mpr ⟨ck092, List.forall_mem_cons.mpr ⟨ck093, List.forall_mem_cons.mpr ⟨ck094, List.forall_mem_cons.mpr ⟨ck095, List.forall_mem_cons.mpr ⟨ck096, List.forall_mem_cons.mpr ⟨ck097, List.forall_mem_cons.mpr ⟨ck098, List.forall_mem_cons.mpr ⟨ck099, List.forall_mem_cons.mpr ⟨ck100, List.forall_mem_cons.mpr ⟨ck101, List.forall_mem_cons.mpr ⟨ck102, List.forall_mem_cons.mpr ⟨ck103, List.forall_mem_cons.mpr ⟨ck104, List.forall_mem_cons.mpr ⟨ck105, List.forall_mem_cons.mpr ⟨ck106, List.forall_mem_cons.mpr ⟨ck107, List.forall_mem_cons.mpr ⟨ck108, List.forall_mem_cons.mpr ⟨ck109, List.forall_mem_cons.mpr ⟨ck110, List.forall_mem_cons.mpr ⟨ck111, List.forall_mem_cons.mpr ⟨ck112, List.forall_mem_cons.mpr ⟨ck113, List.forall_mem_cons.mpr ⟨ck114, List.forall_mem_cons.mpr ⟨ck115, List.forall_mem_cons.mpr ⟨ck116, List.forall_mem_cons.mpr ⟨ck117, List.forall_mem_cons.mpr ⟨ck118, List.forall_mem_cons.mpr ⟨ck119, List.forall_mem_cons.mpr ⟨ck120, List.forall_mem_cons.mpr ⟨ck121, List.forall_mem_cons.mpr ⟨ck122, List.forall_mem_cons.mpr ⟨ck123, List.forall_mem_cons.mpr ⟨ck124, List.forall_mem_cons.mpr ⟨ck125, List.forall_mem_cons.mpr ⟨ck126, List.forall_mem_cons.mpr ⟨ck127, List.forall_mem_cons.mpr ⟨ck128, List.forall_mem_cons.mpr ⟨ck129, List.forall_mem_cons.mpr ⟨ck130, List.forall_mem_cons.mpr ⟨ck131, List.forall_mem_cons.mpr ⟨ck132, List.forall_mem_cons.mpr ⟨ck133, List.forall_mem_cons.mpr ⟨ck134, List.forall_mem_cons.mpr ⟨ck135, List.forall_mem_cons.mpr ⟨ck136, List.forall_mem_cons.mpr ⟨ck137, List.forall_mem_cons.mpr ⟨ck138, List.forall_mem_cons.mpr ⟨ck139, List.forall_mem_cons.mpr ⟨ck140, List.forall_mem_cons.mpr ⟨ck141, List.forall_mem_cons.mpr ⟨ck142, List.forall_mem_cons.mpr ⟨ck143, List.forall_mem_cons.mpr ⟨ck144, List.forall_mem_cons.mpr ⟨ck145, List.forall_mem_cons.mpr ⟨ck146, List.forall_mem_cons.mpr ⟨ck147, List.forall_mem_cons.mpr ⟨ck148, List.forall_mem_cons.mpr ⟨ck149, List.forall_mem_cons.mpr ⟨ck150, List.forall_mem_cons.mpr ⟨ck151, List.forall_mem_cons.mpr ⟨ck152, List.forall_mem_cons.mpr ⟨ck153, List.forall_mem_cons.mpr ⟨ck154, List.forall_mem_cons.mpr ⟨ck155, List.forall_mem_cons.mpr ⟨ck156, List.forall_mem_cons.mpr ⟨ck157, List.forall_mem_cons.mpr ⟨ck158, List.forall_mem_cons.mpr ⟨ck159, List.forall_mem_cons.mpr ⟨ck160, List.forall_mem_cons.mpr ⟨ck161, List.forall_mem_cons.mpr ⟨ck162, List.forall_mem_cons.mpr ⟨ck163, List.forall_mem_cons.mpr ⟨ck164, List.forall_mem_cons.mpr ⟨ck165, List.forall_mem_cons.mpr ⟨ck166, List.forall_mem_cons.mpr ⟨ck167, List.forall_mem_cons.mpr ⟨ck168, List.forall_mem_cons.mpr ⟨ck169, List.forall_mem_cons.mpr ⟨ck170, List.forall_mem_cons.mpr ⟨ck171, List.forall_mem_cons.mpr ⟨ck172, List.forall_mem_cons.mpr ⟨ck173, List.forall_mem_cons.mpr ⟨ck174, List.forall_mem_cons.mpr ⟨ck175, List.forall_mem_cons.mpr ⟨ck176, List.forall_mem_cons.mpr ⟨ck177, List.forall_mem_cons.mpr ⟨ck178, List.forall_mem_cons.mpr ⟨ck179, List.forall_mem_cons.mpr ⟨ck180, List.forall_mem_cons.mpr ⟨ck181, List.forall_mem_cons.mpr ⟨ck182, List.forall_mem_cons.mpr ⟨ck183, List.forall_mem_cons.mpr ⟨ck184, List.forall_mem_cons.mpr ⟨ck185, List.forall_mem_cons.mpr ⟨ck186, List.forall_mem_cons.mpr ⟨ck187, List.forall_mem_cons.mpr ⟨ck188, List.forall_mem_cons.mpr ⟨ck189, List.forall_mem_cons.mpr ⟨ck190, List.forall_mem_cons.mpr ⟨ck191, List.forall_mem_cons.mpr ⟨ck192, List.forall_mem_cons.mpr ⟨ck193, List.forall_mem_cons.mpr ⟨ck194, List.forall_mem_cons.mpr ⟨ck195, List.forall_mem_cons.mpr ⟨ck196, List.forall_mem_cons.mpr ⟨ck197, List.forall_mem_cons.mpr ⟨ck198, List.forall_mem_cons.mpr ⟨ck199, List.forall_mem_cons.mpr ⟨ck200, List.forall_mem_cons.mpr ⟨ck201, List.forall_mem_cons.mpr ⟨ck202, List.forall_mem_cons.mpr ⟨ck203, List.forall_mem_cons.mpr ⟨ck204, List.forall_mem_cons.mpr ⟨ck205, List.forall_mem_cons.mpr ⟨ck206, List.forall_mem_cons.mpr ⟨ck207, List.forall_mem_cons.mpr ⟨ck208, List.forall_mem_cons.mpr ⟨ck209, List.forall_mem_cons.mpr ⟨ck210, List.forall_mem_cons.mpr ⟨ck211, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles_checked : ∀ r ∈ rectangles, quarticRectangleCheck TrigTable.entry input r = true :=
  rectangleList_checked TrigTable.entry input rectangleList list_checked
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def total_area : (29 / 20 : ℚ) < input.gamma * (3 * (333 / 106) / 32768) *
    ∑ r ∈ rectangles, r.areaUnits := by
  rw [rectangles, rectangleList_sum rectangleList list_nodup]
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def deficit_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (ζ w₀ : ℂ) (hζ : parameterBox.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ :=
  quarticAdaptive_sound Δ hA0 hB0 TrigTable.entry TrigTable.valid parameterBox 60 input input_checked
    rectangles rectangles_valid rectangles_separated rectangles_checked total_area ζ w₀ hζ hζ0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def closed_parameter_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (t : ℝ)
    (ht : t ∈ Set.Icc ((0 : ℝ) / 128) ((8 : ℝ) / 128)) (w₀ : ℂ)
    (hζ0 : quarticChartValue 2 t ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖quarticChartValue 2 t‖))) *
      Δ (quarticChartValue 2 t) w₀ :=
  deficit_bound Δ hA0 hB0 _ w₀ (quarticChartBox_correct 2 (quarticParameterRange 0 8) 60 t
    (quarticParameterRange_correct 0 8 t (by norm_num at ht ⊢; exact ht))) hζ0
end EHP.QuarticCertificates.S2P000To008
end

end

noncomputable section
section
open Inclusion
namespace EHP.QuarticCertificates.S2P008To016
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 8 16) 60
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input : QuarticInput where
  E := ⟨(.Icc (dP (-3111211) 24) (dP (-1514802) 24)), (.Icc (dP (-16945856) 24) (dP (-16266811) 24))⟩
  J := ⟨(.Icc (dP 1737618 24) (dP 3621711 24)), (.Icc (dP 13598025 24) (dP 14447304 24))⟩
  C := ⟨(.Icc (dP 7676918 24) (dP 8377047 24)), (.Icc (dP (-704690) 24) (dP 921598 24))⟩
  Z := ⟨(.Icc (dP (-14345471) 24) (dP (-14206747) 24)), (.Icc (dP (-951884) 24) (dP (-469172) 24))⟩
  F := (14377017 / 16777216)
  G := (8158589 / 16777216)
  gamma := (7196757 / 8388608)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def input_checked : quarticInputCheck parameterBox 60 input = true := by decide +kernel
end EHP.QuarticCertificates.S2P008To016
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P008To016
def rc000 : GridRectangle := ⟨56, 64, 112, 120⟩
def ck000 : quarticRectangleCheck TrigTable.entry input rc000 = true := by decide +kernel
def rc001 : GridRectangle := ⟨88, 96, 88, 96⟩
def ck001 : quarticRectangleCheck TrigTable.entry input rc001 = true := by decide +kernel
def rc002 : GridRectangle := ⟨64, 72, 104, 112⟩
def ck002 : quarticRectangleCheck TrigTable.entry input rc002 = true := by decide +kernel
def rc003 : GridRectangle := ⟨72, 80, 96, 104⟩
def ck003 : quarticRectangleCheck TrigTable.entry input rc003 = true := by decide +kernel
def rc004 : GridRectangle := ⟨72, 80, 104, 112⟩
def ck004 : quarticRectangleCheck TrigTable.entry input rc004 = true := by decide +kernel
def rc005 : GridRectangle := ⟨64, 72, 112, 120⟩
def ck005 : quarticRectangleCheck TrigTable.entry input rc005 = true := by decide +kernel
def rc006 : GridRectangle := ⟨64, 72, 120, 128⟩
def ck006 : quarticRectangleCheck TrigTable.entry input rc006 = true := by decide +kernel
def rc007 : GridRectangle := ⟨72, 80, 112, 120⟩
def ck007 : quarticRectangleCheck TrigTable.entry input rc007 = true := by decide +kernel
def rc008 : GridRectangle := ⟨80, 88, 96, 104⟩
def ck008 : quarticRectangleCheck TrigTable.entry input rc008 = true := by decide +kernel
def rc009 : GridRectangle := ⟨80, 88, 104, 112⟩
def ck009 : quarticRectangleCheck TrigTable.entry input rc009 = true := by decide +kernel
def rc010 : GridRectangle := ⟨88, 96, 96, 104⟩
def ck010 : quarticRectangleCheck TrigTable.entry input rc010 = true := by decide +kernel
def rc011 : GridRectangle := ⟨96, 104, 88, 96⟩
def ck011 : quarticRectangleCheck TrigTable.entry input rc011 = true := by decide +kernel
def rc012 : GridRectangle := ⟨96, 104, 96, 104⟩
def ck012 : quarticRectangleCheck TrigTable.entry input rc012 = true := by decide +kernel
def rc013 : GridRectangle := ⟨104, 112, 96, 104⟩
def ck013 : quarticRectangleCheck TrigTable.entry input rc013 = true := by decide +kernel
def rc014 : GridRectangle := ⟨120, 128, 112, 120⟩
def ck014 : quarticRectangleCheck TrigTable.entry input rc014 = true := by decide +kernel
def rc015 : GridRectangle := ⟨120, 128, 120, 128⟩
def ck015 : quarticRectangleCheck TrigTable.entry input rc015 = true := by decide +kernel
def rc016 : GridRectangle := ⟨112, 120, 128, 136⟩
def ck016 : quarticRectangleCheck TrigTable.entry input rc016 = true := by decide +kernel
def rc017 : GridRectangle := ⟨120, 128, 128, 136⟩
def ck017 : quarticRectangleCheck TrigTable.entry input rc017 = true := by decide +kernel
def rc018 : GridRectangle := ⟨128, 136, 112, 120⟩
def ck018 : quarticRectangleCheck TrigTable.entry input rc018 = true := by decide +kernel
def rc019 : GridRectangle := ⟨128, 136, 120, 128⟩
def ck019 : quarticRectangleCheck TrigTable.entry input rc019 = true := by decide +kernel
def rc020 : GridRectangle := ⟨136, 144, 120, 128⟩
def ck020 : quarticRectangleCheck TrigTable.entry input rc020 = true := by decide +kernel
def rc021 : GridRectangle := ⟨128, 136, 128, 136⟩
def ck021 : quarticRectangleCheck TrigTable.entry input rc021 = true := by decide +kernel
def rc022 : GridRectangle := ⟨136, 144, 128, 136⟩
def ck022 : quarticRectangleCheck TrigTable.entry input rc022 = true := by decide +kernel
def rc023 : GridRectangle := ⟨168, 176, 152, 160⟩
def ck023 : quarticRectangleCheck TrigTable.entry input rc023 = true := by decide +kernel
def rc024 : GridRectangle := ⟨184, 192, 136, 144⟩
def ck024 : quarticRectangleCheck TrigTable.entry input rc024 = true := by decide +kernel
def rc025 : GridRectangle := ⟨176, 184, 144, 152⟩
def ck025 : quarticRectangleCheck TrigTable.entry input rc025 = true := by decide +kernel
def rc026 : GridRectangle := ⟨176, 184, 152, 160⟩
def ck026 : quarticRectangleCheck TrigTable.entry input rc026 = true := by decide +kernel
def rc027 : GridRectangle := ⟨184, 192, 144, 152⟩
def ck027 : quarticRectangleCheck TrigTable.entry input rc027 = true := by decide +kernel
def rc028 : GridRectangle := ⟨192, 200, 136, 144⟩
def ck028 : quarticRectangleCheck TrigTable.entry input rc028 = true := by decide +kernel
def rc029 : GridRectangle := ⟨192, 200, 144, 152⟩
def ck029 : quarticRectangleCheck TrigTable.entry input rc029 = true := by decide +kernel
def rc030 : GridRectangle := ⟨60, 64, 104, 112⟩
def ck030 : quarticRectangleCheck TrigTable.entry input rc030 = true := by decide +kernel
def rc031 : GridRectangle := ⟨52, 56, 112, 120⟩
def ck031 : quarticRectangleCheck TrigTable.entry input rc031 = true := by decide +kernel
def rc032 : GridRectangle := ⟨56, 60, 120, 128⟩
def ck032 : quarticRectangleCheck TrigTable.entry input rc032 = true := by decide +kernel
def rc033 : GridRectangle := ⟨60, 64, 120, 128⟩
def ck033 : quarticRectangleCheck TrigTable.entry input rc033 = true := by decide +kernel
def rc034 : GridRectangle := ⟨84, 88, 88, 96⟩
def ck034 : quarticRectangleCheck TrigTable.entry input rc034 = true := by decide +kernel
def rc035 : GridRectangle := ⟨68, 72, 96, 104⟩
def ck035 : quarticRectangleCheck TrigTable.entry input rc035 = true := by decide +kernel
def rc036 : GridRectangle := ⟨72, 76, 120, 128⟩
def ck036 : quarticRectangleCheck TrigTable.entry input rc036 = true := by decide +kernel
def rc037 : GridRectangle := ⟨76, 80, 120, 128⟩
def ck037 : quarticRectangleCheck TrigTable.entry input rc037 = true := by decide +kernel
def rc038 : GridRectangle := ⟨88, 92, 104, 112⟩
def ck038 : quarticRectangleCheck TrigTable.entry input rc038 = true := by decide +kernel
def rc039 : GridRectangle := ⟨92, 96, 104, 112⟩
def ck039 : quarticRectangleCheck TrigTable.entry input rc039 = true := by decide +kernel
def rc040 : GridRectangle := ⟨80, 84, 112, 120⟩
def ck040 : quarticRectangleCheck TrigTable.entry input rc040 = true := by decide +kernel
def rc041 : GridRectangle := ⟨84, 88, 112, 120⟩
def ck041 : quarticRectangleCheck TrigTable.entry input rc041 = true := by decide +kernel
def rc042 : GridRectangle := ⟨80, 84, 120, 128⟩
def ck042 : quarticRectangleCheck TrigTable.entry input rc042 = true := by decide +kernel
def rc043 : GridRectangle := ⟨104, 108, 88, 96⟩
def ck043 : quarticRectangleCheck TrigTable.entry input rc043 = true := by decide +kernel
def rc044 : GridRectangle := ⟨108, 112, 88, 96⟩
def ck044 : quarticRectangleCheck TrigTable.entry input rc044 = true := by decide +kernel
def rc045 : GridRectangle := ⟨112, 116, 96, 104⟩
def ck045 : quarticRectangleCheck TrigTable.entry input rc045 = true := by decide +kernel
def rc046 : GridRectangle := ⟨116, 120, 96, 104⟩
def ck046 : quarticRectangleCheck TrigTable.entry input rc046 = true := by decide +kernel
def rc047 : GridRectangle := ⟨120, 124, 96, 104⟩
def ck047 : quarticRectangleCheck TrigTable.entry input rc047 = true := by decide +kernel
def rc048 : GridRectangle := ⟨124, 128, 96, 104⟩
def ck048 : quarticRectangleCheck TrigTable.entry input rc048 = true := by decide +kernel
def rc049 : GridRectangle := ⟨120, 124, 104, 112⟩
def ck049 : quarticRectangleCheck TrigTable.entry input rc049 = true := by decide +kernel
def rc050 : GridRectangle := ⟨124, 128, 104, 112⟩
def ck050 : quarticRectangleCheck TrigTable.entry input rc050 = true := by decide +kernel
def rc051 : GridRectangle := ⟨116, 120, 112, 120⟩
def ck051 : quarticRectangleCheck TrigTable.entry input rc051 = true := by decide +kernel
def rc052 : GridRectangle := ⟨112, 116, 120, 128⟩
def ck052 : quarticRectangleCheck TrigTable.entry input rc052 = true := by decide +kernel
def rc053 : GridRectangle := ⟨116, 120, 120, 128⟩
def ck053 : quarticRectangleCheck TrigTable.entry input rc053 = true := by decide +kernel
def rc054 : GridRectangle := ⟨120, 124, 136, 144⟩
def ck054 : quarticRectangleCheck TrigTable.entry input rc054 = true := by decide +kernel
def rc055 : GridRectangle := ⟨124, 128, 136, 144⟩
def ck055 : quarticRectangleCheck TrigTable.entry input rc055 = true := by decide +kernel
def rc056 : GridRectangle := ⟨128, 132, 104, 112⟩
def ck056 : quarticRectangleCheck TrigTable.entry input rc056 = true := by decide +kernel
def rc057 : GridRectangle := ⟨132, 136, 104, 112⟩
def ck057 : quarticRectangleCheck TrigTable.entry input rc057 = true := by decide +kernel
def rc058 : GridRectangle := ⟨136, 140, 112, 120⟩
def ck058 : quarticRectangleCheck TrigTable.entry input rc058 = true := by decide +kernel
def rc059 : GridRectangle := ⟨140, 144, 112, 120⟩
def ck059 : quarticRectangleCheck TrigTable.entry input rc059 = true := by decide +kernel
def rc060 : GridRectangle := ⟨144, 148, 120, 128⟩
def ck060 : quarticRectangleCheck TrigTable.entry input rc060 = true := by decide +kernel
def rc061 : GridRectangle := ⟨148, 152, 120, 128⟩
def ck061 : quarticRectangleCheck TrigTable.entry input rc061 = true := by decide +kernel
def rc062 : GridRectangle := ⟨128, 132, 136, 144⟩
def ck062 : quarticRectangleCheck TrigTable.entry input rc062 = true := by decide +kernel
def rc063 : GridRectangle := ⟨132, 136, 136, 144⟩
def ck063 : quarticRectangleCheck TrigTable.entry input rc063 = true := by decide +kernel
end EHP.QuarticCertificates.S2P008To016
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P008To016
def rc064 : GridRectangle := ⟨136, 140, 136, 144⟩
def ck064 : quarticRectangleCheck TrigTable.entry input rc064 = true := by decide +kernel
def rc065 : GridRectangle := ⟨144, 148, 128, 136⟩
def ck065 : quarticRectangleCheck TrigTable.entry input rc065 = true := by decide +kernel
def rc066 : GridRectangle := ⟨156, 160, 152, 160⟩
def ck066 : quarticRectangleCheck TrigTable.entry input rc066 = true := by decide +kernel
def rc067 : GridRectangle := ⟨160, 164, 152, 160⟩
def ck067 : quarticRectangleCheck TrigTable.entry input rc067 = true := by decide +kernel
def rc068 : GridRectangle := ⟨164, 168, 152, 160⟩
def ck068 : quarticRectangleCheck TrigTable.entry input rc068 = true := by decide +kernel
def rc069 : GridRectangle := ⟨168, 172, 144, 152⟩
def ck069 : quarticRectangleCheck TrigTable.entry input rc069 = true := by decide +kernel
def rc070 : GridRectangle := ⟨172, 176, 144, 152⟩
def ck070 : quarticRectangleCheck TrigTable.entry input rc070 = true := by decide +kernel
def rc071 : GridRectangle := ⟨180, 184, 128, 136⟩
def ck071 : quarticRectangleCheck TrigTable.entry input rc071 = true := by decide +kernel
def rc072 : GridRectangle := ⟨176, 180, 136, 144⟩
def ck072 : quarticRectangleCheck TrigTable.entry input rc072 = true := by decide +kernel
def rc073 : GridRectangle := ⟨180, 184, 136, 144⟩
def ck073 : quarticRectangleCheck TrigTable.entry input rc073 = true := by decide +kernel
def rc074 : GridRectangle := ⟨184, 188, 128, 136⟩
def ck074 : quarticRectangleCheck TrigTable.entry input rc074 = true := by decide +kernel
def rc075 : GridRectangle := ⟨188, 192, 128, 136⟩
def ck075 : quarticRectangleCheck TrigTable.entry input rc075 = true := by decide +kernel
def rc076 : GridRectangle := ⟨184, 188, 152, 160⟩
def ck076 : quarticRectangleCheck TrigTable.entry input rc076 = true := by decide +kernel
def rc077 : GridRectangle := ⟨192, 196, 128, 136⟩
def ck077 : quarticRectangleCheck TrigTable.entry input rc077 = true := by decide +kernel
def rc078 : GridRectangle := ⟨196, 200, 128, 136⟩
def ck078 : quarticRectangleCheck TrigTable.entry input rc078 = true := by decide +kernel
def rc079 : GridRectangle := ⟨200, 204, 128, 136⟩
def ck079 : quarticRectangleCheck TrigTable.entry input rc079 = true := by decide +kernel
def rc080 : GridRectangle := ⟨200, 204, 136, 144⟩
def ck080 : quarticRectangleCheck TrigTable.entry input rc080 = true := by decide +kernel
def rc081 : GridRectangle := ⟨204, 208, 136, 144⟩
def ck081 : quarticRectangleCheck TrigTable.entry input rc081 = true := by decide +kernel
def rc082 : GridRectangle := ⟨44, 48, 120, 124⟩
def ck082 : quarticRectangleCheck TrigTable.entry input rc082 = true := by decide +kernel
def rc083 : GridRectangle := ⟨52, 56, 108, 112⟩
def ck083 : quarticRectangleCheck TrigTable.entry input rc083 = true := by decide +kernel
def rc084 : GridRectangle := ⟨60, 64, 100, 104⟩
def ck084 : quarticRectangleCheck TrigTable.entry input rc084 = true := by decide +kernel
def rc085 : GridRectangle := ⟨56, 60, 104, 108⟩
def ck085 : quarticRectangleCheck TrigTable.entry input rc085 = true := by decide +kernel
def rc086 : GridRectangle := ⟨56, 60, 108, 112⟩
def ck086 : quarticRectangleCheck TrigTable.entry input rc086 = true := by decide +kernel
def rc087 : GridRectangle := ⟨48, 52, 112, 116⟩
def ck087 : quarticRectangleCheck TrigTable.entry input rc087 = true := by decide +kernel
def rc088 : GridRectangle := ⟨48, 52, 116, 120⟩
def ck088 : quarticRectangleCheck TrigTable.entry input rc088 = true := by decide +kernel
def rc089 : GridRectangle := ⟨48, 52, 120, 124⟩
def ck089 : quarticRectangleCheck TrigTable.entry input rc089 = true := by decide +kernel
def rc090 : GridRectangle := ⟨48, 52, 124, 128⟩
def ck090 : quarticRectangleCheck TrigTable.entry input rc090 = true := by decide +kernel
def rc091 : GridRectangle := ⟨52, 56, 120, 124⟩
def ck091 : quarticRectangleCheck TrigTable.entry input rc091 = true := by decide +kernel
def rc092 : GridRectangle := ⟨52, 56, 124, 128⟩
def ck092 : quarticRectangleCheck TrigTable.entry input rc092 = true := by decide +kernel
def rc093 : GridRectangle := ⟨72, 76, 92, 96⟩
def ck093 : quarticRectangleCheck TrigTable.entry input rc093 = true := by decide +kernel
def rc094 : GridRectangle := ⟨76, 80, 92, 96⟩
def ck094 : quarticRectangleCheck TrigTable.entry input rc094 = true := by decide +kernel
def rc095 : GridRectangle := ⟨80, 84, 92, 96⟩
def ck095 : quarticRectangleCheck TrigTable.entry input rc095 = true := by decide +kernel
def rc096 : GridRectangle := ⟨64, 68, 100, 104⟩
def ck096 : quarticRectangleCheck TrigTable.entry input rc096 = true := by decide +kernel
def rc097 : GridRectangle := ⟨84, 88, 120, 124⟩
def ck097 : quarticRectangleCheck TrigTable.entry input rc097 = true := by decide +kernel
def rc098 : GridRectangle := ⟨84, 88, 124, 128⟩
def ck098 : quarticRectangleCheck TrigTable.entry input rc098 = true := by decide +kernel
def rc099 : GridRectangle := ⟨88, 92, 112, 116⟩
def ck099 : quarticRectangleCheck TrigTable.entry input rc099 = true := by decide +kernel
def rc100 : GridRectangle := ⟨88, 92, 116, 120⟩
def ck100 : quarticRectangleCheck TrigTable.entry input rc100 = true := by decide +kernel
def rc101 : GridRectangle := ⟨92, 96, 112, 116⟩
def ck101 : quarticRectangleCheck TrigTable.entry input rc101 = true := by decide +kernel
def rc102 : GridRectangle := ⟨88, 92, 120, 124⟩
def ck102 : quarticRectangleCheck TrigTable.entry input rc102 = true := by decide +kernel
def rc103 : GridRectangle := ⟨112, 116, 92, 96⟩
def ck103 : quarticRectangleCheck TrigTable.entry input rc103 = true := by decide +kernel
def rc104 : GridRectangle := ⟨116, 120, 92, 96⟩
def ck104 : quarticRectangleCheck TrigTable.entry input rc104 = true := by decide +kernel
def rc105 : GridRectangle := ⟨120, 124, 92, 96⟩
def ck105 : quarticRectangleCheck TrigTable.entry input rc105 = true := by decide +kernel
def rc106 : GridRectangle := ⟨96, 100, 104, 108⟩
def ck106 : quarticRectangleCheck TrigTable.entry input rc106 = true := by decide +kernel
def rc107 : GridRectangle := ⟨96, 100, 108, 112⟩
def ck107 : quarticRectangleCheck TrigTable.entry input rc107 = true := by decide +kernel
def rc108 : GridRectangle := ⟨100, 104, 104, 108⟩
def ck108 : quarticRectangleCheck TrigTable.entry input rc108 = true := by decide +kernel
def rc109 : GridRectangle := ⟨100, 104, 108, 112⟩
def ck109 : quarticRectangleCheck TrigTable.entry input rc109 = true := by decide +kernel
def rc110 : GridRectangle := ⟨104, 108, 104, 108⟩
def ck110 : quarticRectangleCheck TrigTable.entry input rc110 = true := by decide +kernel
def rc111 : GridRectangle := ⟨104, 108, 108, 112⟩
def ck111 : quarticRectangleCheck TrigTable.entry input rc111 = true := by decide +kernel
def rc112 : GridRectangle := ⟨108, 112, 104, 108⟩
def ck112 : quarticRectangleCheck TrigTable.entry input rc112 = true := by decide +kernel
def rc113 : GridRectangle := ⟨108, 112, 108, 112⟩
def ck113 : quarticRectangleCheck TrigTable.entry input rc113 = true := by decide +kernel
def rc114 : GridRectangle := ⟨108, 112, 124, 128⟩
def ck114 : quarticRectangleCheck TrigTable.entry input rc114 = true := by decide +kernel
def rc115 : GridRectangle := ⟨112, 116, 104, 108⟩
def ck115 : quarticRectangleCheck TrigTable.entry input rc115 = true := by decide +kernel
def rc116 : GridRectangle := ⟨112, 116, 108, 112⟩
def ck116 : quarticRectangleCheck TrigTable.entry input rc116 = true := by decide +kernel
def rc117 : GridRectangle := ⟨116, 120, 104, 108⟩
def ck117 : quarticRectangleCheck TrigTable.entry input rc117 = true := by decide +kernel
def rc118 : GridRectangle := ⟨116, 120, 108, 112⟩
def ck118 : quarticRectangleCheck TrigTable.entry input rc118 = true := by decide +kernel
def rc119 : GridRectangle := ⟨112, 116, 112, 116⟩
def ck119 : quarticRectangleCheck TrigTable.entry input rc119 = true := by decide +kernel
def rc120 : GridRectangle := ⟨112, 116, 116, 120⟩
def ck120 : quarticRectangleCheck TrigTable.entry input rc120 = true := by decide +kernel
def rc121 : GridRectangle := ⟨56, 60, 128, 132⟩
def ck121 : quarticRectangleCheck TrigTable.entry input rc121 = true := by decide +kernel
def rc122 : GridRectangle := ⟨60, 64, 128, 132⟩
def ck122 : quarticRectangleCheck TrigTable.entry input rc122 = true := by decide +kernel
def rc123 : GridRectangle := ⟨64, 68, 128, 132⟩
def ck123 : quarticRectangleCheck TrigTable.entry input rc123 = true := by decide +kernel
def rc124 : GridRectangle := ⟨68, 72, 128, 132⟩
def ck124 : quarticRectangleCheck TrigTable.entry input rc124 = true := by decide +kernel
def rc125 : GridRectangle := ⟨68, 72, 132, 136⟩
def ck125 : quarticRectangleCheck TrigTable.entry input rc125 = true := by decide +kernel
def rc126 : GridRectangle := ⟨72, 76, 128, 132⟩
def ck126 : quarticRectangleCheck TrigTable.entry input rc126 = true := by decide +kernel
def rc127 : GridRectangle := ⟨76, 80, 128, 132⟩
def ck127 : quarticRectangleCheck TrigTable.entry input rc127 = true := by decide +kernel
end EHP.QuarticCertificates.S2P008To016
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P008To016
def rc128 : GridRectangle := ⟨80, 84, 128, 132⟩
def ck128 : quarticRectangleCheck TrigTable.entry input rc128 = true := by decide +kernel
def rc129 : GridRectangle := ⟨108, 112, 128, 132⟩
def ck129 : quarticRectangleCheck TrigTable.entry input rc129 = true := by decide +kernel
def rc130 : GridRectangle := ⟨108, 112, 132, 136⟩
def ck130 : quarticRectangleCheck TrigTable.entry input rc130 = true := by decide +kernel
def rc131 : GridRectangle := ⟨112, 116, 136, 140⟩
def ck131 : quarticRectangleCheck TrigTable.entry input rc131 = true := by decide +kernel
def rc132 : GridRectangle := ⟨116, 120, 136, 140⟩
def ck132 : quarticRectangleCheck TrigTable.entry input rc132 = true := by decide +kernel
def rc133 : GridRectangle := ⟨116, 120, 140, 144⟩
def ck133 : quarticRectangleCheck TrigTable.entry input rc133 = true := by decide +kernel
def rc134 : GridRectangle := ⟨120, 124, 144, 148⟩
def ck134 : quarticRectangleCheck TrigTable.entry input rc134 = true := by decide +kernel
def rc135 : GridRectangle := ⟨124, 128, 144, 148⟩
def ck135 : quarticRectangleCheck TrigTable.entry input rc135 = true := by decide +kernel
def rc136 : GridRectangle := ⟨128, 132, 100, 104⟩
def ck136 : quarticRectangleCheck TrigTable.entry input rc136 = true := by decide +kernel
def rc137 : GridRectangle := ⟨136, 140, 108, 112⟩
def ck137 : quarticRectangleCheck TrigTable.entry input rc137 = true := by decide +kernel
def rc138 : GridRectangle := ⟨140, 144, 108, 112⟩
def ck138 : quarticRectangleCheck TrigTable.entry input rc138 = true := by decide +kernel
def rc139 : GridRectangle := ⟨144, 148, 112, 116⟩
def ck139 : quarticRectangleCheck TrigTable.entry input rc139 = true := by decide +kernel
def rc140 : GridRectangle := ⟨144, 148, 116, 120⟩
def ck140 : quarticRectangleCheck TrigTable.entry input rc140 = true := by decide +kernel
def rc141 : GridRectangle := ⟨148, 152, 116, 120⟩
def ck141 : quarticRectangleCheck TrigTable.entry input rc141 = true := by decide +kernel
def rc142 : GridRectangle := ⟨152, 156, 120, 124⟩
def ck142 : quarticRectangleCheck TrigTable.entry input rc142 = true := by decide +kernel
def rc143 : GridRectangle := ⟨152, 156, 124, 128⟩
def ck143 : quarticRectangleCheck TrigTable.entry input rc143 = true := by decide +kernel
def rc144 : GridRectangle := ⟨184, 188, 124, 128⟩
def ck144 : quarticRectangleCheck TrigTable.entry input rc144 = true := by decide +kernel
def rc145 : GridRectangle := ⟨188, 192, 124, 128⟩
def ck145 : quarticRectangleCheck TrigTable.entry input rc145 = true := by decide +kernel
def rc146 : GridRectangle := ⟨192, 196, 124, 128⟩
def ck146 : quarticRectangleCheck TrigTable.entry input rc146 = true := by decide +kernel
def rc147 : GridRectangle := ⟨196, 200, 124, 128⟩
def ck147 : quarticRectangleCheck TrigTable.entry input rc147 = true := by decide +kernel
def rc148 : GridRectangle := ⟨140, 144, 136, 140⟩
def ck148 : quarticRectangleCheck TrigTable.entry input rc148 = true := by decide +kernel
def rc149 : GridRectangle := ⟨140, 144, 140, 144⟩
def ck149 : quarticRectangleCheck TrigTable.entry input rc149 = true := by decide +kernel
def rc150 : GridRectangle := ⟨128, 132, 144, 148⟩
def ck150 : quarticRectangleCheck TrigTable.entry input rc150 = true := by decide +kernel
def rc151 : GridRectangle := ⟨128, 132, 148, 152⟩
def ck151 : quarticRectangleCheck TrigTable.entry input rc151 = true := by decide +kernel
def rc152 : GridRectangle := ⟨132, 136, 144, 148⟩
def ck152 : quarticRectangleCheck TrigTable.entry input rc152 = true := by decide +kernel
def rc153 : GridRectangle := ⟨132, 136, 148, 152⟩
def ck153 : quarticRectangleCheck TrigTable.entry input rc153 = true := by decide +kernel
def rc154 : GridRectangle := ⟨132, 136, 152, 156⟩
def ck154 : quarticRectangleCheck TrigTable.entry input rc154 = true := by decide +kernel
def rc155 : GridRectangle := ⟨136, 140, 144, 148⟩
def ck155 : quarticRectangleCheck TrigTable.entry input rc155 = true := by decide +kernel
def rc156 : GridRectangle := ⟨136, 140, 148, 152⟩
def ck156 : quarticRectangleCheck TrigTable.entry input rc156 = true := by decide +kernel
def rc157 : GridRectangle := ⟨140, 144, 144, 148⟩
def ck157 : quarticRectangleCheck TrigTable.entry input rc157 = true := by decide +kernel
def rc158 : GridRectangle := ⟨140, 144, 148, 152⟩
def ck158 : quarticRectangleCheck TrigTable.entry input rc158 = true := by decide +kernel
def rc159 : GridRectangle := ⟨136, 140, 152, 156⟩
def ck159 : quarticRectangleCheck TrigTable.entry input rc159 = true := by decide +kernel
def rc160 : GridRectangle := ⟨140, 144, 152, 156⟩
def ck160 : quarticRectangleCheck TrigTable.entry input rc160 = true := by decide +kernel
def rc161 : GridRectangle := ⟨140, 144, 156, 160⟩
def ck161 : quarticRectangleCheck TrigTable.entry input rc161 = true := by decide +kernel
def rc162 : GridRectangle := ⟨148, 152, 128, 132⟩
def ck162 : quarticRectangleCheck TrigTable.entry input rc162 = true := by decide +kernel
def rc163 : GridRectangle := ⟨144, 148, 136, 140⟩
def ck163 : quarticRectangleCheck TrigTable.entry input rc163 = true := by decide +kernel
def rc164 : GridRectangle := ⟨144, 148, 148, 152⟩
def ck164 : quarticRectangleCheck TrigTable.entry input rc164 = true := by decide +kernel
def rc165 : GridRectangle := ⟨148, 152, 148, 152⟩
def ck165 : quarticRectangleCheck TrigTable.entry input rc165 = true := by decide +kernel
def rc166 : GridRectangle := ⟨144, 148, 152, 156⟩
def ck166 : quarticRectangleCheck TrigTable.entry input rc166 = true := by decide +kernel
def rc167 : GridRectangle := ⟨144, 148, 156, 160⟩
def ck167 : quarticRectangleCheck TrigTable.entry input rc167 = true := by decide +kernel
def rc168 : GridRectangle := ⟨148, 152, 152, 156⟩
def ck168 : quarticRectangleCheck TrigTable.entry input rc168 = true := by decide +kernel
def rc169 : GridRectangle := ⟨148, 152, 156, 160⟩
def ck169 : quarticRectangleCheck TrigTable.entry input rc169 = true := by decide +kernel
def rc170 : GridRectangle := ⟨152, 156, 148, 152⟩
def ck170 : quarticRectangleCheck TrigTable.entry input rc170 = true := by decide +kernel
def rc171 : GridRectangle := ⟨156, 160, 148, 152⟩
def ck171 : quarticRectangleCheck TrigTable.entry input rc171 = true := by decide +kernel
def rc172 : GridRectangle := ⟨152, 156, 152, 156⟩
def ck172 : quarticRectangleCheck TrigTable.entry input rc172 = true := by decide +kernel
def rc173 : GridRectangle := ⟨152, 156, 156, 160⟩
def ck173 : quarticRectangleCheck TrigTable.entry input rc173 = true := by decide +kernel
def rc174 : GridRectangle := ⟨148, 152, 160, 164⟩
def ck174 : quarticRectangleCheck TrigTable.entry input rc174 = true := by decide +kernel
def rc175 : GridRectangle := ⟨152, 156, 160, 164⟩
def ck175 : quarticRectangleCheck TrigTable.entry input rc175 = true := by decide +kernel
def rc176 : GridRectangle := ⟨156, 160, 160, 164⟩
def ck176 : quarticRectangleCheck TrigTable.entry input rc176 = true := by decide +kernel
def rc177 : GridRectangle := ⟨172, 176, 132, 136⟩
def ck177 : quarticRectangleCheck TrigTable.entry input rc177 = true := by decide +kernel
def rc178 : GridRectangle := ⟨168, 172, 140, 144⟩
def ck178 : quarticRectangleCheck TrigTable.entry input rc178 = true := by decide +kernel
def rc179 : GridRectangle := ⟨172, 176, 136, 140⟩
def ck179 : quarticRectangleCheck TrigTable.entry input rc179 = true := by decide +kernel
def rc180 : GridRectangle := ⟨172, 176, 140, 144⟩
def ck180 : quarticRectangleCheck TrigTable.entry input rc180 = true := by decide +kernel
def rc181 : GridRectangle := ⟨160, 164, 148, 152⟩
def ck181 : quarticRectangleCheck TrigTable.entry input rc181 = true := by decide +kernel
def rc182 : GridRectangle := ⟨164, 168, 144, 148⟩
def ck182 : quarticRectangleCheck TrigTable.entry input rc182 = true := by decide +kernel
def rc183 : GridRectangle := ⟨164, 168, 148, 152⟩
def ck183 : quarticRectangleCheck TrigTable.entry input rc183 = true := by decide +kernel
def rc184 : GridRectangle := ⟨176, 180, 128, 132⟩
def ck184 : quarticRectangleCheck TrigTable.entry input rc184 = true := by decide +kernel
def rc185 : GridRectangle := ⟨176, 180, 132, 136⟩
def ck185 : quarticRectangleCheck TrigTable.entry input rc185 = true := by decide +kernel
def rc186 : GridRectangle := ⟨188, 192, 152, 156⟩
def ck186 : quarticRectangleCheck TrigTable.entry input rc186 = true := by decide +kernel
def rc187 : GridRectangle := ⟨188, 192, 156, 160⟩
def ck187 : quarticRectangleCheck TrigTable.entry input rc187 = true := by decide +kernel
def rc188 : GridRectangle := ⟨160, 164, 160, 164⟩
def ck188 : quarticRectangleCheck TrigTable.entry input rc188 = true := by decide +kernel
def rc189 : GridRectangle := ⟨164, 168, 160, 164⟩
def ck189 : quarticRectangleCheck TrigTable.entry input rc189 = true := by decide +kernel
def rc190 : GridRectangle := ⟨168, 172, 160, 164⟩
def ck190 : quarticRectangleCheck TrigTable.entry input rc190 = true := by decide +kernel
def rc191 : GridRectangle := ⟨172, 176, 160, 164⟩
def ck191 : quarticRectangleCheck TrigTable.entry input rc191 = true := by decide +kernel
end EHP.QuarticCertificates.S2P008To016
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P008To016
def rc192 : GridRectangle := ⟨176, 180, 160, 164⟩
def ck192 : quarticRectangleCheck TrigTable.entry input rc192 = true := by decide +kernel
def rc193 : GridRectangle := ⟨204, 208, 128, 132⟩
def ck193 : quarticRectangleCheck TrigTable.entry input rc193 = true := by decide +kernel
def rc194 : GridRectangle := ⟨204, 208, 132, 136⟩
def ck194 : quarticRectangleCheck TrigTable.entry input rc194 = true := by decide +kernel
def rc195 : GridRectangle := ⟨192, 196, 152, 156⟩
def ck195 : quarticRectangleCheck TrigTable.entry input rc195 = true := by decide +kernel
def rc196 : GridRectangle := ⟨200, 204, 144, 148⟩
def ck196 : quarticRectangleCheck TrigTable.entry input rc196 = true := by decide +kernel
def rc197 : GridRectangle := ⟨200, 204, 148, 152⟩
def ck197 : quarticRectangleCheck TrigTable.entry input rc197 = true := by decide +kernel
def rc198 : GridRectangle := ⟨204, 208, 144, 148⟩
def ck198 : quarticRectangleCheck TrigTable.entry input rc198 = true := by decide +kernel
def rc199 : GridRectangle := ⟨208, 212, 132, 136⟩
def ck199 : quarticRectangleCheck TrigTable.entry input rc199 = true := by decide +kernel
def rc200 : GridRectangle := ⟨208, 212, 136, 140⟩
def ck200 : quarticRectangleCheck TrigTable.entry input rc200 = true := by decide +kernel
def rc201 : GridRectangle := ⟨208, 212, 140, 144⟩
def ck201 : quarticRectangleCheck TrigTable.entry input rc201 = true := by decide +kernel
def rc202 : GridRectangle := ⟨44, 46, 116, 120⟩
def ck202 : quarticRectangleCheck TrigTable.entry input rc202 = true := by decide +kernel
def rc203 : GridRectangle := ⟨46, 48, 116, 120⟩
def ck203 : quarticRectangleCheck TrigTable.entry input rc203 = true := by decide +kernel
def rc204 : GridRectangle := ⟨42, 44, 120, 124⟩
def ck204 : quarticRectangleCheck TrigTable.entry input rc204 = true := by decide +kernel
def rc205 : GridRectangle := ⟨42, 44, 124, 128⟩
def ck205 : quarticRectangleCheck TrigTable.entry input rc205 = true := by decide +kernel
def rc206 : GridRectangle := ⟨44, 46, 124, 128⟩
def ck206 : quarticRectangleCheck TrigTable.entry input rc206 = true := by decide +kernel
def rc207 : GridRectangle := ⟨46, 48, 124, 128⟩
def ck207 : quarticRectangleCheck TrigTable.entry input rc207 = true := by decide +kernel
def rc208 : GridRectangle := ⟨82, 84, 88, 92⟩
def ck208 : quarticRectangleCheck TrigTable.entry input rc208 = true := by decide +kernel
def rc209 : GridRectangle := ⟨66, 68, 96, 100⟩
def ck209 : quarticRectangleCheck TrigTable.entry input rc209 = true := by decide +kernel
def rc210 : GridRectangle := ⟨92, 94, 116, 120⟩
def ck210 : quarticRectangleCheck TrigTable.entry input rc210 = true := by decide +kernel
def rc211 : GridRectangle := ⟨94, 96, 116, 120⟩
def ck211 : quarticRectangleCheck TrigTable.entry input rc211 = true := by decide +kernel
def rc212 : GridRectangle := ⟨88, 90, 124, 128⟩
def ck212 : quarticRectangleCheck TrigTable.entry input rc212 = true := by decide +kernel
def rc213 : GridRectangle := ⟨90, 92, 124, 128⟩
def ck213 : quarticRectangleCheck TrigTable.entry input rc213 = true := by decide +kernel
def rc214 : GridRectangle := ⟨92, 94, 120, 124⟩
def ck214 : quarticRectangleCheck TrigTable.entry input rc214 = true := by decide +kernel
def rc215 : GridRectangle := ⟨112, 114, 88, 92⟩
def ck215 : quarticRectangleCheck TrigTable.entry input rc215 = true := by decide +kernel
def rc216 : GridRectangle := ⟨114, 116, 88, 92⟩
def ck216 : quarticRectangleCheck TrigTable.entry input rc216 = true := by decide +kernel
def rc217 : GridRectangle := ⟨124, 126, 92, 96⟩
def ck217 : quarticRectangleCheck TrigTable.entry input rc217 = true := by decide +kernel
def rc218 : GridRectangle := ⟨96, 98, 112, 116⟩
def ck218 : quarticRectangleCheck TrigTable.entry input rc218 = true := by decide +kernel
def rc219 : GridRectangle := ⟨98, 100, 112, 116⟩
def ck219 : quarticRectangleCheck TrigTable.entry input rc219 = true := by decide +kernel
def rc220 : GridRectangle := ⟨110, 112, 112, 116⟩
def ck220 : quarticRectangleCheck TrigTable.entry input rc220 = true := by decide +kernel
def rc221 : GridRectangle := ⟨110, 112, 116, 120⟩
def ck221 : quarticRectangleCheck TrigTable.entry input rc221 = true := by decide +kernel
def rc222 : GridRectangle := ⟨106, 108, 124, 128⟩
def ck222 : quarticRectangleCheck TrigTable.entry input rc222 = true := by decide +kernel
def rc223 : GridRectangle := ⟨108, 110, 120, 124⟩
def ck223 : quarticRectangleCheck TrigTable.entry input rc223 = true := by decide +kernel
def rc224 : GridRectangle := ⟨110, 112, 120, 124⟩
def ck224 : quarticRectangleCheck TrigTable.entry input rc224 = true := by decide +kernel
def rc225 : GridRectangle := ⟨50, 52, 128, 132⟩
def ck225 : quarticRectangleCheck TrigTable.entry input rc225 = true := by decide +kernel
def rc226 : GridRectangle := ⟨52, 54, 128, 132⟩
def ck226 : quarticRectangleCheck TrigTable.entry input rc226 = true := by decide +kernel
def rc227 : GridRectangle := ⟨54, 56, 128, 132⟩
def ck227 : quarticRectangleCheck TrigTable.entry input rc227 = true := by decide +kernel
def rc228 : GridRectangle := ⟨62, 64, 132, 136⟩
def ck228 : quarticRectangleCheck TrigTable.entry input rc228 = true := by decide +kernel
def rc229 : GridRectangle := ⟨64, 66, 132, 136⟩
def ck229 : quarticRectangleCheck TrigTable.entry input rc229 = true := by decide +kernel
def rc230 : GridRectangle := ⟨66, 68, 132, 136⟩
def ck230 : quarticRectangleCheck TrigTable.entry input rc230 = true := by decide +kernel
def rc231 : GridRectangle := ⟨72, 74, 132, 136⟩
def ck231 : quarticRectangleCheck TrigTable.entry input rc231 = true := by decide +kernel
def rc232 : GridRectangle := ⟨74, 76, 132, 136⟩
def ck232 : quarticRectangleCheck TrigTable.entry input rc232 = true := by decide +kernel
def rc233 : GridRectangle := ⟨76, 78, 132, 136⟩
def ck233 : quarticRectangleCheck TrigTable.entry input rc233 = true := by decide +kernel
def rc234 : GridRectangle := ⟨84, 86, 128, 132⟩
def ck234 : quarticRectangleCheck TrigTable.entry input rc234 = true := by decide +kernel
def rc235 : GridRectangle := ⟨104, 106, 128, 132⟩
def ck235 : quarticRectangleCheck TrigTable.entry input rc235 = true := by decide +kernel
def rc236 : GridRectangle := ⟨106, 108, 128, 132⟩
def ck236 : quarticRectangleCheck TrigTable.entry input rc236 = true := by decide +kernel
def rc237 : GridRectangle := ⟨106, 108, 132, 136⟩
def ck237 : quarticRectangleCheck TrigTable.entry input rc237 = true := by decide +kernel
def rc238 : GridRectangle := ⟨110, 112, 136, 140⟩
def ck238 : quarticRectangleCheck TrigTable.entry input rc238 = true := by decide +kernel
def rc239 : GridRectangle := ⟨114, 116, 140, 144⟩
def ck239 : quarticRectangleCheck TrigTable.entry input rc239 = true := by decide +kernel
def rc240 : GridRectangle := ⟨124, 126, 148, 152⟩
def ck240 : quarticRectangleCheck TrigTable.entry input rc240 = true := by decide +kernel
def rc241 : GridRectangle := ⟨126, 128, 148, 152⟩
def ck241 : quarticRectangleCheck TrigTable.entry input rc241 = true := by decide +kernel
def rc242 : GridRectangle := ⟨128, 130, 96, 100⟩
def ck242 : quarticRectangleCheck TrigTable.entry input rc242 = true := by decide +kernel
def rc243 : GridRectangle := ⟨130, 132, 96, 100⟩
def ck243 : quarticRectangleCheck TrigTable.entry input rc243 = true := by decide +kernel
def rc244 : GridRectangle := ⟨132, 134, 100, 104⟩
def ck244 : quarticRectangleCheck TrigTable.entry input rc244 = true := by decide +kernel
def rc245 : GridRectangle := ⟨134, 136, 100, 104⟩
def ck245 : quarticRectangleCheck TrigTable.entry input rc245 = true := by decide +kernel
def rc246 : GridRectangle := ⟨136, 138, 104, 108⟩
def ck246 : quarticRectangleCheck TrigTable.entry input rc246 = true := by decide +kernel
def rc247 : GridRectangle := ⟨138, 140, 104, 108⟩
def ck247 : quarticRectangleCheck TrigTable.entry input rc247 = true := by decide +kernel
def rc248 : GridRectangle := ⟨152, 154, 116, 120⟩
def ck248 : quarticRectangleCheck TrigTable.entry input rc248 = true := by decide +kernel
def rc249 : GridRectangle := ⟨156, 158, 124, 128⟩
def ck249 : quarticRectangleCheck TrigTable.entry input rc249 = true := by decide +kernel
def rc250 : GridRectangle := ⟨180, 182, 124, 128⟩
def ck250 : quarticRectangleCheck TrigTable.entry input rc250 = true := by decide +kernel
def rc251 : GridRectangle := ⟨182, 184, 124, 128⟩
def ck251 : quarticRectangleCheck TrigTable.entry input rc251 = true := by decide +kernel
def rc252 : GridRectangle := ⟨200, 202, 124, 128⟩
def ck252 : quarticRectangleCheck TrigTable.entry input rc252 = true := by decide +kernel
def rc253 : GridRectangle := ⟨202, 204, 124, 128⟩
def ck253 : quarticRectangleCheck TrigTable.entry input rc253 = true := by decide +kernel
def rc254 : GridRectangle := ⟨204, 206, 124, 128⟩
def ck254 : quarticRectangleCheck TrigTable.entry input rc254 = true := by decide +kernel
def rc255 : GridRectangle := ⟨206, 208, 124, 128⟩
def ck255 : quarticRectangleCheck TrigTable.entry input rc255 = true := by decide +kernel
end EHP.QuarticCertificates.S2P008To016
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P008To016
def rc256 : GridRectangle := ⟨130, 132, 152, 156⟩
def ck256 : quarticRectangleCheck TrigTable.entry input rc256 = true := by decide +kernel
def rc257 : GridRectangle := ⟨136, 138, 156, 160⟩
def ck257 : quarticRectangleCheck TrigTable.entry input rc257 = true := by decide +kernel
def rc258 : GridRectangle := ⟨138, 140, 156, 160⟩
def ck258 : quarticRectangleCheck TrigTable.entry input rc258 = true := by decide +kernel
end EHP.QuarticCertificates.S2P008To016
end
section
open Inclusion
namespace EHP.QuarticCertificates.S2P008To016
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangleList : List GridRectangle :=
  [rc000, rc001, rc002, rc003, rc004, rc005, rc006, rc007, rc008, rc009, rc010, rc011, rc012, rc013, rc014, rc015, rc016, rc017, rc018, rc019, rc020, rc021, rc022, rc023, rc024, rc025, rc026, rc027, rc028, rc029, rc030, rc031, rc032, rc033, rc034, rc035, rc036, rc037, rc038, rc039, rc040, rc041, rc042, rc043, rc044, rc045, rc046, rc047, rc048, rc049, rc050, rc051, rc052, rc053, rc054, rc055, rc056, rc057, rc058, rc059, rc060, rc061, rc062, rc063, rc064, rc065, rc066, rc067, rc068, rc069, rc070, rc071, rc072, rc073, rc074, rc075, rc076, rc077, rc078, rc079, rc080, rc081, rc082, rc083, rc084, rc085, rc086, rc087, rc088, rc089, rc090, rc091, rc092, rc093, rc094, rc095, rc096, rc097, rc098, rc099, rc100, rc101, rc102, rc103, rc104, rc105, rc106, rc107, rc108, rc109, rc110, rc111, rc112, rc113, rc114, rc115, rc116, rc117, rc118, rc119, rc120, rc121, rc122, rc123, rc124, rc125, rc126, rc127, rc128, rc129, rc130, rc131, rc132, rc133, rc134, rc135, rc136, rc137, rc138, rc139, rc140, rc141, rc142, rc143, rc144, rc145, rc146, rc147, rc148, rc149, rc150, rc151, rc152, rc153, rc154, rc155, rc156, rc157, rc158, rc159, rc160, rc161, rc162, rc163, rc164, rc165, rc166, rc167, rc168, rc169, rc170, rc171, rc172, rc173, rc174, rc175, rc176, rc177, rc178, rc179, rc180, rc181, rc182, rc183, rc184, rc185, rc186, rc187, rc188, rc189, rc190, rc191, rc192, rc193, rc194, rc195, rc196, rc197, rc198, rc199, rc200, rc201, rc202, rc203, rc204, rc205, rc206, rc207, rc208, rc209, rc210, rc211, rc212, rc213, rc214, rc215, rc216, rc217, rc218, rc219, rc220, rc221, rc222, rc223, rc224, rc225, rc226, rc227, rc228, rc229, rc230, rc231, rc232, rc233, rc234, rc235, rc236, rc237, rc238, rc239, rc240, rc241, rc242, rc243, rc244, rc245, rc246, rc247, rc248, rc249, rc250, rc251, rc252, rc253, rc254, rc255, rc256, rc257, rc258]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles : Finset GridRectangle := rectangleList.toFinset
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def list_valid : ∀ r ∈ rectangleList, r.valid := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def list_separated : rectangleList.Pairwise GridRectangle.separated := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def list_nodup : rectangleList.Nodup := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles_valid : ∀ r ∈ rectangles, r.valid := rectangleList_valid rectangleList list_valid
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles_separated : ∀ r ∈ rectangles, ∀ s ∈ rectangles, r ≠ s → r.separated s :=
  rectangleList_separated rectangleList list_separated
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def list_checked : ∀ r ∈ rectangleList, quarticRectangleCheck TrigTable.entry input r = true := by
  unfold rectangleList
  exact List.forall_mem_cons.mpr ⟨ck000, List.forall_mem_cons.mpr ⟨ck001, List.forall_mem_cons.mpr ⟨ck002, List.forall_mem_cons.mpr ⟨ck003, List.forall_mem_cons.mpr ⟨ck004, List.forall_mem_cons.mpr ⟨ck005, List.forall_mem_cons.mpr ⟨ck006, List.forall_mem_cons.mpr ⟨ck007, List.forall_mem_cons.mpr ⟨ck008, List.forall_mem_cons.mpr ⟨ck009, List.forall_mem_cons.mpr ⟨ck010, List.forall_mem_cons.mpr ⟨ck011, List.forall_mem_cons.mpr ⟨ck012, List.forall_mem_cons.mpr ⟨ck013, List.forall_mem_cons.mpr ⟨ck014, List.forall_mem_cons.mpr ⟨ck015, List.forall_mem_cons.mpr ⟨ck016, List.forall_mem_cons.mpr ⟨ck017, List.forall_mem_cons.mpr ⟨ck018, List.forall_mem_cons.mpr ⟨ck019, List.forall_mem_cons.mpr ⟨ck020, List.forall_mem_cons.mpr ⟨ck021, List.forall_mem_cons.mpr ⟨ck022, List.forall_mem_cons.mpr ⟨ck023, List.forall_mem_cons.mpr ⟨ck024, List.forall_mem_cons.mpr ⟨ck025, List.forall_mem_cons.mpr ⟨ck026, List.forall_mem_cons.mpr ⟨ck027, List.forall_mem_cons.mpr ⟨ck028, List.forall_mem_cons.mpr ⟨ck029, List.forall_mem_cons.mpr ⟨ck030, List.forall_mem_cons.mpr ⟨ck031, List.forall_mem_cons.mpr ⟨ck032, List.forall_mem_cons.mpr ⟨ck033, List.forall_mem_cons.mpr ⟨ck034, List.forall_mem_cons.mpr ⟨ck035, List.forall_mem_cons.mpr ⟨ck036, List.forall_mem_cons.mpr ⟨ck037, List.forall_mem_cons.mpr ⟨ck038, List.forall_mem_cons.mpr ⟨ck039, List.forall_mem_cons.mpr ⟨ck040, List.forall_mem_cons.mpr ⟨ck041, List.forall_mem_cons.mpr ⟨ck042, List.forall_mem_cons.mpr ⟨ck043, List.forall_mem_cons.mpr ⟨ck044, List.forall_mem_cons.mpr ⟨ck045, List.forall_mem_cons.mpr ⟨ck046, List.forall_mem_cons.mpr ⟨ck047, List.forall_mem_cons.mpr ⟨ck048, List.forall_mem_cons.mpr ⟨ck049, List.forall_mem_cons.mpr ⟨ck050, List.forall_mem_cons.mpr ⟨ck051, List.forall_mem_cons.mpr ⟨ck052, List.forall_mem_cons.mpr ⟨ck053, List.forall_mem_cons.mpr ⟨ck054, List.forall_mem_cons.mpr ⟨ck055, List.forall_mem_cons.mpr ⟨ck056, List.forall_mem_cons.mpr ⟨ck057, List.forall_mem_cons.mpr ⟨ck058, List.forall_mem_cons.mpr ⟨ck059, List.forall_mem_cons.mpr ⟨ck060, List.forall_mem_cons.mpr ⟨ck061, List.forall_mem_cons.mpr ⟨ck062, List.forall_mem_cons.mpr ⟨ck063, List.forall_mem_cons.mpr ⟨ck064, List.forall_mem_cons.mpr ⟨ck065, List.forall_mem_cons.mpr ⟨ck066, List.forall_mem_cons.mpr ⟨ck067, List.forall_mem_cons.mpr ⟨ck068, List.forall_mem_cons.mpr ⟨ck069, List.forall_mem_cons.mpr ⟨ck070, List.forall_mem_cons.mpr ⟨ck071, List.forall_mem_cons.mpr ⟨ck072, List.forall_mem_cons.mpr ⟨ck073, List.forall_mem_cons.mpr ⟨ck074, List.forall_mem_cons.mpr ⟨ck075, List.forall_mem_cons.mpr ⟨ck076, List.forall_mem_cons.mpr ⟨ck077, List.forall_mem_cons.mpr ⟨ck078, List.forall_mem_cons.mpr ⟨ck079, List.forall_mem_cons.mpr ⟨ck080, List.forall_mem_cons.mpr ⟨ck081, List.forall_mem_cons.mpr ⟨ck082, List.forall_mem_cons.mpr ⟨ck083, List.forall_mem_cons.mpr ⟨ck084, List.forall_mem_cons.mpr ⟨ck085, List.forall_mem_cons.mpr ⟨ck086, List.forall_mem_cons.mpr ⟨ck087, List.forall_mem_cons.mpr ⟨ck088, List.forall_mem_cons.mpr ⟨ck089, List.forall_mem_cons.mpr ⟨ck090, List.forall_mem_cons.mpr ⟨ck091, List.forall_mem_cons.mpr ⟨ck092, List.forall_mem_cons.mpr ⟨ck093, List.forall_mem_cons.mpr ⟨ck094, List.forall_mem_cons.mpr ⟨ck095, List.forall_mem_cons.mpr ⟨ck096, List.forall_mem_cons.mpr ⟨ck097, List.forall_mem_cons.mpr ⟨ck098, List.forall_mem_cons.mpr ⟨ck099, List.forall_mem_cons.mpr ⟨ck100, List.forall_mem_cons.mpr ⟨ck101, List.forall_mem_cons.mpr ⟨ck102, List.forall_mem_cons.mpr ⟨ck103, List.forall_mem_cons.mpr ⟨ck104, List.forall_mem_cons.mpr ⟨ck105, List.forall_mem_cons.mpr ⟨ck106, List.forall_mem_cons.mpr ⟨ck107, List.forall_mem_cons.mpr ⟨ck108, List.forall_mem_cons.mpr ⟨ck109, List.forall_mem_cons.mpr ⟨ck110, List.forall_mem_cons.mpr ⟨ck111, List.forall_mem_cons.mpr ⟨ck112, List.forall_mem_cons.mpr ⟨ck113, List.forall_mem_cons.mpr ⟨ck114, List.forall_mem_cons.mpr ⟨ck115, List.forall_mem_cons.mpr ⟨ck116, List.forall_mem_cons.mpr ⟨ck117, List.forall_mem_cons.mpr ⟨ck118, List.forall_mem_cons.mpr ⟨ck119, List.forall_mem_cons.mpr ⟨ck120, List.forall_mem_cons.mpr ⟨ck121, List.forall_mem_cons.mpr ⟨ck122, List.forall_mem_cons.mpr ⟨ck123, List.forall_mem_cons.mpr ⟨ck124, List.forall_mem_cons.mpr ⟨ck125, List.forall_mem_cons.mpr ⟨ck126, List.forall_mem_cons.mpr ⟨ck127, List.forall_mem_cons.mpr ⟨ck128, List.forall_mem_cons.mpr ⟨ck129, List.forall_mem_cons.mpr ⟨ck130, List.forall_mem_cons.mpr ⟨ck131, List.forall_mem_cons.mpr ⟨ck132, List.forall_mem_cons.mpr ⟨ck133, List.forall_mem_cons.mpr ⟨ck134, List.forall_mem_cons.mpr ⟨ck135, List.forall_mem_cons.mpr ⟨ck136, List.forall_mem_cons.mpr ⟨ck137, List.forall_mem_cons.mpr ⟨ck138, List.forall_mem_cons.mpr ⟨ck139, List.forall_mem_cons.mpr ⟨ck140, List.forall_mem_cons.mpr ⟨ck141, List.forall_mem_cons.mpr ⟨ck142, List.forall_mem_cons.mpr ⟨ck143, List.forall_mem_cons.mpr ⟨ck144, List.forall_mem_cons.mpr ⟨ck145, List.forall_mem_cons.mpr ⟨ck146, List.forall_mem_cons.mpr ⟨ck147, List.forall_mem_cons.mpr ⟨ck148, List.forall_mem_cons.mpr ⟨ck149, List.forall_mem_cons.mpr ⟨ck150, List.forall_mem_cons.mpr ⟨ck151, List.forall_mem_cons.mpr ⟨ck152, List.forall_mem_cons.mpr ⟨ck153, List.forall_mem_cons.mpr ⟨ck154, List.forall_mem_cons.mpr ⟨ck155, List.forall_mem_cons.mpr ⟨ck156, List.forall_mem_cons.mpr ⟨ck157, List.forall_mem_cons.mpr ⟨ck158, List.forall_mem_cons.mpr ⟨ck159, List.forall_mem_cons.mpr ⟨ck160, List.forall_mem_cons.mpr ⟨ck161, List.forall_mem_cons.mpr ⟨ck162, List.forall_mem_cons.mpr ⟨ck163, List.forall_mem_cons.mpr ⟨ck164, List.forall_mem_cons.mpr ⟨ck165, List.forall_mem_cons.mpr ⟨ck166, List.forall_mem_cons.mpr ⟨ck167, List.forall_mem_cons.mpr ⟨ck168, List.forall_mem_cons.mpr ⟨ck169, List.forall_mem_cons.mpr ⟨ck170, List.forall_mem_cons.mpr ⟨ck171, List.forall_mem_cons.mpr ⟨ck172, List.forall_mem_cons.mpr ⟨ck173, List.forall_mem_cons.mpr ⟨ck174, List.forall_mem_cons.mpr ⟨ck175, List.forall_mem_cons.mpr ⟨ck176, List.forall_mem_cons.mpr ⟨ck177, List.forall_mem_cons.mpr ⟨ck178, List.forall_mem_cons.mpr ⟨ck179, List.forall_mem_cons.mpr ⟨ck180, List.forall_mem_cons.mpr ⟨ck181, List.forall_mem_cons.mpr ⟨ck182, List.forall_mem_cons.mpr ⟨ck183, List.forall_mem_cons.mpr ⟨ck184, List.forall_mem_cons.mpr ⟨ck185, List.forall_mem_cons.mpr ⟨ck186, List.forall_mem_cons.mpr ⟨ck187, List.forall_mem_cons.mpr ⟨ck188, List.forall_mem_cons.mpr ⟨ck189, List.forall_mem_cons.mpr ⟨ck190, List.forall_mem_cons.mpr ⟨ck191, List.forall_mem_cons.mpr ⟨ck192, List.forall_mem_cons.mpr ⟨ck193, List.forall_mem_cons.mpr ⟨ck194, List.forall_mem_cons.mpr ⟨ck195, List.forall_mem_cons.mpr ⟨ck196, List.forall_mem_cons.mpr ⟨ck197, List.forall_mem_cons.mpr ⟨ck198, List.forall_mem_cons.mpr ⟨ck199, List.forall_mem_cons.mpr ⟨ck200, List.forall_mem_cons.mpr ⟨ck201, List.forall_mem_cons.mpr ⟨ck202, List.forall_mem_cons.mpr ⟨ck203, List.forall_mem_cons.mpr ⟨ck204, List.forall_mem_cons.mpr ⟨ck205, List.forall_mem_cons.mpr ⟨ck206, List.forall_mem_cons.mpr ⟨ck207, List.forall_mem_cons.mpr ⟨ck208, List.forall_mem_cons.mpr ⟨ck209, List.forall_mem_cons.mpr ⟨ck210, List.forall_mem_cons.mpr ⟨ck211, List.forall_mem_cons.mpr ⟨ck212, List.forall_mem_cons.mpr ⟨ck213, List.forall_mem_cons.mpr ⟨ck214, List.forall_mem_cons.mpr ⟨ck215, List.forall_mem_cons.mpr ⟨ck216, List.forall_mem_cons.mpr ⟨ck217, List.forall_mem_cons.mpr ⟨ck218, List.forall_mem_cons.mpr ⟨ck219, List.forall_mem_cons.mpr ⟨ck220, List.forall_mem_cons.mpr ⟨ck221, List.forall_mem_cons.mpr ⟨ck222, List.forall_mem_cons.mpr ⟨ck223, List.forall_mem_cons.mpr ⟨ck224, List.forall_mem_cons.mpr ⟨ck225, List.forall_mem_cons.mpr ⟨ck226, List.forall_mem_cons.mpr ⟨ck227, List.forall_mem_cons.mpr ⟨ck228, List.forall_mem_cons.mpr ⟨ck229, List.forall_mem_cons.mpr ⟨ck230, List.forall_mem_cons.mpr ⟨ck231, List.forall_mem_cons.mpr ⟨ck232, List.forall_mem_cons.mpr ⟨ck233, List.forall_mem_cons.mpr ⟨ck234, List.forall_mem_cons.mpr ⟨ck235, List.forall_mem_cons.mpr ⟨ck236, List.forall_mem_cons.mpr ⟨ck237, List.forall_mem_cons.mpr ⟨ck238, List.forall_mem_cons.mpr ⟨ck239, List.forall_mem_cons.mpr ⟨ck240, List.forall_mem_cons.mpr ⟨ck241, List.forall_mem_cons.mpr ⟨ck242, List.forall_mem_cons.mpr ⟨ck243, List.forall_mem_cons.mpr ⟨ck244, List.forall_mem_cons.mpr ⟨ck245, List.forall_mem_cons.mpr ⟨ck246, List.forall_mem_cons.mpr ⟨ck247, List.forall_mem_cons.mpr ⟨ck248, List.forall_mem_cons.mpr ⟨ck249, List.forall_mem_cons.mpr ⟨ck250, List.forall_mem_cons.mpr ⟨ck251, List.forall_mem_cons.mpr ⟨ck252, List.forall_mem_cons.mpr ⟨ck253, List.forall_mem_cons.mpr ⟨ck254, List.forall_mem_cons.mpr ⟨ck255, List.forall_mem_cons.mpr ⟨ck256, List.forall_mem_cons.mpr ⟨ck257, List.forall_mem_cons.mpr ⟨ck258, (by simp)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def rectangles_checked : ∀ r ∈ rectangles, quarticRectangleCheck TrigTable.entry input r = true :=
  rectangleList_checked TrigTable.entry input rectangleList list_checked
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def total_area : (29 / 20 : ℚ) < input.gamma * (3 * (333 / 106) / 32768) *
    ∑ r ∈ rectangles, r.areaUnits := by
  rw [rectangles, rectangleList_sum rectangleList list_nodup]
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def deficit_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (ζ w₀ : ℂ) (hζ : parameterBox.Contains ζ) (hζ0 : ζ ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      Δ ζ w₀ :=
  quarticAdaptive_sound Δ hA0 hB0 TrigTable.entry TrigTable.valid parameterBox 60 input input_checked
    rectangles rectangles_valid rectangles_separated rectangles_checked total_area ζ w₀ hζ hζ0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
def closed_parameter_bound (Δ : ℂ → ℂ → ℝ) (hA0 : HA Δ) (hB0 : HB Δ) (t : ℝ)
    (ht : t ∈ Set.Icc ((8 : ℝ) / 128) ((16 : ℝ) / 128)) (w₀ : ℂ)
    (hζ0 : quarticChartValue 2 t ≠ 0) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖quarticChartValue 2 t‖))) *
      Δ (quarticChartValue 2 t) w₀ :=
  deficit_bound Δ hA0 hB0 _ w₀ (quarticChartBox_correct 2 (quarticParameterRange 8 16) 60 t
    (quarticParameterRange_correct 8 16 t (by norm_num at ht ⊢; exact ht))) hζ0
end EHP.QuarticCertificates.S2P008To016
end

end

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1
  intro Δ hA hB t ht w₀ h0
  rcases le_total t ((8 : ℝ) / 128) with hleft | hright
  · exact EHP.QuarticCertificates.S2P000To008.closed_parameter_bound Δ hA hB t ⟨ht.1, hleft⟩ w₀ h0
  · exact EHP.QuarticCertificates.S2P008To016.closed_parameter_bound Δ hA hB t ⟨hright, ht.2⟩ w₀ h0
