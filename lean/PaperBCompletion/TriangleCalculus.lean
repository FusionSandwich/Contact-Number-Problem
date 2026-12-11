import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Actual continuous corner payment

The payment is the actual trigonometric formula with t=arccos(1/3) and
E0=3t-pi. Derivative, derivative bounds, monotonicity, concavity, and the
normalization at zero are proved here, with no analytic property supplied
as a premise. The actual spherical triangle area formula and the joint
three-corner geometric inequality remain separate obligations.

Reuse: derivative/continuity-to-concavity proof patterns are adapted from
the recovered PaperBFaceScalar and PaperBLensEvaluation sources. This
module deliberately uses the already-qualified Mathlib 4.14 environment.
-/

namespace Erdos1084.PaperBCompletion

open Set

noncomputable def triangleThreshold : ℝ := Real.arccos (1/3 : ℝ)
noncomputable def triangleBaseArea : ℝ := 3 * triangleThreshold - Real.pi
noncomputable def isoCornerArea (a : ℝ) : ℝ :=
  2 * Real.arctan (Real.sin a / (3 + Real.cos a))
noncomputable def isoCornerSlope (a : ℝ) : ℝ :=
  (1 + 3 * Real.cos a) / (5 + 3 * Real.cos a)
noncomputable def cornerPayment (q : ℝ) : ℝ :=
  isoCornerArea (triangleThreshold + q) - triangleBaseArea
noncomputable def cornerPaymentDomain : Set ℝ :=
  Icc 0 (Real.pi / 2 - triangleThreshold)

theorem triangleThreshold_cos : Real.cos triangleThreshold = (1/3 : ℝ) := by
  exact Real.cos_arccos (by norm_num) (by norm_num)

theorem triangleThreshold_bounds :
    Real.pi / 3 < triangleThreshold ∧ triangleThreshold < Real.pi / 2 := by
  have hlo : Real.pi / 3 < triangleThreshold := by
    by_contra hn
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg (1/3 : ℝ))
      (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi) (le_of_not_gt hn)
    change Real.cos (Real.pi/3) ≤ Real.cos triangleThreshold at hh
    rw [triangleThreshold_cos, Real.cos_pi_div_three] at hh
    norm_num at hh
  exact ⟨hlo, Real.arccos_lt_pi_div_two.mpr (by norm_num)⟩

theorem isoCornerArea_den_pos (a : ℝ) : 0 < 3 + Real.cos a := by
  linarith [Real.neg_one_le_cos a]

theorem isoCornerSlope_den_pos (a : ℝ) : 0 < 5 + 3 * Real.cos a := by
  linarith [Real.neg_one_le_cos a]

/-- Actual derivative, valid globally; all rational simplifications are proved. -/
theorem isoCornerArea_hasDerivAt (a : ℝ) :
    HasDerivAt isoCornerArea (isoCornerSlope a) a := by
  have hd := (hasDerivAt_const a (3 : ℝ)).add (Real.hasDerivAt_cos a)
  have hquot := (Real.hasDerivAt_sin a).div hd (isoCornerArea_den_pos a).ne'
  have ha := hquot.arctan.const_mul 2
  have hnum : Real.cos a * (3 + Real.cos a) + Real.sin a * Real.sin a =
      1 + 3 * Real.cos a := by nlinarith [Real.sin_sq_add_cos_sq a]
  have hden : (3 + Real.cos a)^2 + (Real.sin a)^2 = 2 * (5 + 3 * Real.cos a) := by
    nlinarith [Real.sin_sq_add_cos_sq a]
  convert! ha using 1 <;> try rfl
  norm_num [isoCornerSlope,Pi.add_apply]
  rw [hnum]
  have hbig : (3 + Real.cos a)^2 + (Real.sin a)^2 ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (by norm_num) (isoCornerSlope_den_pos a).ne'
  have hArc : 1 + (Real.sin a / (3 + Real.cos a))^2 ≠ 0 := by positivity
  have hInv : (1 + (Real.sin a / (3 + Real.cos a))^2)⁻¹ =
      (3 + Real.cos a)^2 / ((3 + Real.cos a)^2 + (Real.sin a)^2) := by
    field_simp [(isoCornerArea_den_pos a).ne', hbig, hArc] <;> ring
  rw [hInv,hden]
  field_simp [(isoCornerArea_den_pos a).ne', (isoCornerSlope_den_pos a).ne'] <;> ring

theorem cornerPayment_hasDerivAt (q : ℝ) :
    HasDerivAt cornerPayment (isoCornerSlope (triangleThreshold + q)) q := by
  have hs := (hasDerivAt_const q triangleThreshold).add (hasDerivAt_id q)
  have hh := ((isoCornerArea_hasDerivAt (triangleThreshold + q)).comp q hs).sub_const triangleBaseArea
  simpa only [cornerPayment,Function.comp_apply,Pi.add_apply,id_eq,zero_add,mul_one] using! hh

theorem cornerPayment_cos_bounds (q : ℝ) (hq : q ∈ cornerPaymentDomain) :
    0 ≤ Real.cos (triangleThreshold + q) ∧
      Real.cos (triangleThreshold + q) ≤ (1/3 : ℝ) := by
  change q ∈ Icc 0 (Real.pi / 2 - triangleThreshold) at hq
  have ht0 : 0 ≤ triangleThreshold := Real.arccos_nonneg _
  constructor
  · apply Real.cos_nonneg_of_mem_Icc
    exact ⟨by linarith [hq.1, Real.pi_pos], by linarith [hq.2]⟩
  · have hh := Real.cos_le_cos_of_nonneg_of_le_pi ht0
      (by linarith [hq.2, Real.pi_pos] : triangleThreshold + q ≤ Real.pi)
      (by linarith [hq.1] : triangleThreshold ≤ triangleThreshold + q)
    simpa [triangleThreshold_cos] using hh

theorem cornerPayment_derivative_bounds (q : ℝ) (hq : q ∈ cornerPaymentDomain) :
    0 ≤ deriv cornerPayment q ∧ deriv cornerPayment q ≤ (1/3 : ℝ) := by
  rw [(cornerPayment_hasDerivAt q).deriv]
  rcases cornerPayment_cos_bounds q hq with ⟨hc0, hc1⟩
  unfold isoCornerSlope
  constructor
  · exact div_nonneg (by linarith) (isoCornerSlope_den_pos _).le
  · apply (div_le_iff₀ (isoCornerSlope_den_pos _)).2
    linarith

theorem cornerPayment_slope_antitone :
    AntitoneOn (fun q => isoCornerSlope (triangleThreshold + q)) cornerPaymentDomain := by
  intro x hx y hy hxy
  have ht0 : 0 ≤ triangleThreshold := Real.arccos_nonneg _
  change y ∈ Icc 0 (Real.pi / 2 - triangleThreshold) at hy
  change x ∈ Icc 0 (Real.pi / 2 - triangleThreshold) at hx
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [hx.1] : 0 ≤ triangleThreshold + x)
    (by linarith [hy.2, Real.pi_pos] : triangleThreshold + y ≤ Real.pi)
    (by linarith : triangleThreshold + x ≤ triangleThreshold + y)
  unfold isoCornerSlope
  apply (div_le_div_iff₀ (isoCornerSlope_den_pos _) (isoCornerSlope_den_pos _)).2
  nlinarith

/-- Actual concavity, without a supplied derivative or concavity hypothesis. -/
theorem cornerPayment_concave : ConcaveOn ℝ cornerPaymentDomain cornerPayment := by
  have hanti : AntitoneOn (deriv cornerPayment) (interior cornerPaymentDomain) := by
    intro x hx y hy hxy
    rw [(cornerPayment_hasDerivAt x).deriv, (cornerPayment_hasDerivAt y).deriv]
    exact cornerPayment_slope_antitone (interior_subset hx) (interior_subset hy) hxy
  exact hanti.concaveOn_of_deriv (convex_Icc _ _)
    (fun x hx => (cornerPayment_hasDerivAt x).continuousAt.continuousWithinAt)
    (fun x hx => (cornerPayment_hasDerivAt x).differentiableAt.differentiableWithinAt)

theorem cornerPayment_monotone : MonotoneOn cornerPayment cornerPaymentDomain := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (cornerPayment_hasDerivAt x).continuousAt.continuousWithinAt)
  · exact fun x hx => (cornerPayment_hasDerivAt x).differentiableAt.differentiableWithinAt
  · exact fun x hx => (cornerPayment_derivative_bounds x (interior_subset hx)).1

/-- Exact equilateral normalization, proved by injectivity of cosine on [0,pi]. -/
theorem isoCornerArea_threshold : isoCornerArea triangleThreshold = triangleBaseArea := by
  let r := Real.sin triangleThreshold / (3 + Real.cos triangleThreshold)
  have ht := triangleThreshold_bounds
  have ht0 : 0 ≤ triangleThreshold := Real.arccos_nonneg _
  have hs : 0 ≤ Real.sin triangleThreshold :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])
  have hr : 0 ≤ r := div_nonneg hs (isoCornerArea_den_pos _).le
  have hat : 0 ≤ Real.arctan r := by
    have hh := Real.arctan_strictMono.monotone hr
    simpa using hh
  have hat1 := Real.arctan_lt_pi_div_two r
  have heq : Real.sin triangleThreshold ^ 2 = (8/9 : ℝ) := by
    nlinarith [Real.sin_sq_add_cos_sq triangleThreshold, triangleThreshold_cos]
  have hr2 : r^2 = (2/25 : ℝ) := by
    dsimp [r]
    rw [div_pow, triangleThreshold_cos, heq]
    norm_num
  have hcosarea : Real.cos (2 * Real.arctan r) = (23/27 : ℝ) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan, hr2]
    norm_num
  have hcosbase : Real.cos triangleBaseArea = (23/27 : ℝ) := by
    unfold triangleBaseArea
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_three_mul, triangleThreshold_cos]
    norm_num
  apply Real.injOn_cos
    (show isoCornerArea triangleThreshold ∈ Icc 0 Real.pi from
      ⟨by change 0 ≤ 2 * Real.arctan r; linarith,
       by change 2 * Real.arctan r ≤ Real.pi; linarith⟩)
    (show triangleBaseArea ∈ Icc 0 Real.pi from
      ⟨by unfold triangleBaseArea; linarith,
       by unfold triangleBaseArea; linarith [Real.pi_pos]⟩)
  exact hcosarea.trans hcosbase.symm

theorem cornerPayment_zero : cornerPayment 0 = 0 := by
  simp [cornerPayment, isoCornerArea_threshold]

theorem cornerPayment_nonneg (q : ℝ) (hq : q ∈ cornerPaymentDomain) :
    0 ≤ cornerPayment q := by
  have hzero : (0 : ℝ) ∈ cornerPaymentDomain := by
    constructor
    · rfl
    · linarith [triangleThreshold_bounds.2]
  have hh := cornerPayment_monotone hzero hq hq.1
  simpa [cornerPayment_zero] using hh

/-- The actual h(q) <= q/3 bound used in the three-high-angle case. -/
theorem cornerPayment_le_third (q : ℝ) (hq : q ∈ cornerPaymentDomain) :
    cornerPayment q ≤ q / 3 := by
  have hd (x : ℝ) : HasDerivAt (fun z => z / 3 - cornerPayment z)
      (1 / 3 - isoCornerSlope (triangleThreshold + x)) x := by
    exact ((hasDerivAt_id x).div_const 3).sub (cornerPayment_hasDerivAt x)
  have hm : MonotoneOn (fun z => z / 3 - cornerPayment z) cornerPaymentDomain := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x).continuousAt.continuousWithinAt)
    · exact fun x hx => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      have hb := (cornerPayment_derivative_bounds x (interior_subset hx)).2
      rw [(cornerPayment_hasDerivAt x).deriv] at hb
      linarith
  have hzero : (0 : ℝ) ∈ cornerPaymentDomain := by
    constructor
    · rfl
    · linarith [triangleThreshold_bounds.2]
  have hh := hm hzero hq hq.1
  change (0 : ℝ) / 3 - cornerPayment 0 ≤ q / 3 - cornerPayment q at hh
  rw [cornerPayment_zero] at hh
  linarith

#print axioms isoCornerArea_hasDerivAt
#print axioms cornerPayment_hasDerivAt
#print axioms cornerPayment_derivative_bounds
#print axioms cornerPayment_concave
#print axioms cornerPayment_monotone
#print axioms isoCornerArea_threshold
#print axioms cornerPayment_zero
#print axioms cornerPayment_nonneg
#print axioms cornerPayment_le_third

end Erdos1084.PaperBCompletion
