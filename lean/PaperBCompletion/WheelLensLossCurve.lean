import PaperBCompletion.WheelLensLossScalar
import PaperBCompletion.WheelLensLossParameters
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.LinearCombination

/-! Actual continuous wheel rim-loss curve. Derivative and shape are derived. -/
namespace Erdos1084.PaperBCompletion
open Set

noncomputable def wheelLossCurve (x : ℝ) : ℝ :=
  wheelLensClosed (1/2)-wheelLensClosed (wheelRimProduct x)
noncomputable def wheelLossSlope (b : ℝ) : ℝ :=
  Real.sqrt ((2/3)*((1+2*b)*(3*b-1)))/(1+b)

theorem wheelLossSlope_nonneg {b : ℝ} (hb : (1/3 : ℝ) ≤ b) :
    0 ≤ wheelLossSlope b := by
  exact div_nonneg (Real.sqrt_nonneg _) (by linarith)

theorem wheelLossSlope_sq {b : ℝ} (hb : (1/3 : ℝ) ≤ b) :
    wheelLossSlope b ^ 2 = (2/3)*((1+2*b)*(3*b-1))/(1+b)^2 := by
  have h3 : 0≤3*b-1 := by linarith
  have h2 : 0≤1+2*b := by linarith
  dsimp [wheelLossSlope]
  rw [div_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (mul_nonneg h2 h3))]

theorem wheelLossSlope_monotone : MonotoneOn wheelLossSlope (Icc (1/3 : ℝ) (1/2)) := by
  intro p hp q hq hpq
  have hdp : 0 < 1+p := by linarith [hp.1]
  have hdq : 0 < 1+q := by linarith [hq.1]
  have hp0 : 0≤p := by linarith [hp.1]
  have hq0 : 0≤q := by linarith [hq.1]
  have hpoly : (1+2*p)*(3*p-1)*(1+q)^2 ≤ (1+2*q)*(3*q-1)*(1+p)^2 := by
    have he : (1+2*q)*(3*q-1)*(1+p)^2-(1+2*p)*(3*p-1)*(1+q)^2 =
        (q-p)*(7*(q+p)+3+11*p*q) := by ring
    have hnn : 0 ≤ (q-p)*(7*(q+p)+3+11*p*q) := mul_nonneg (by linarith) (by positivity)
    linarith only [he,hnn]
  have hs : wheelLossSlope p ^2 ≤ wheelLossSlope q ^2 := by
    rw [wheelLossSlope_sq hp.1, wheelLossSlope_sq hq.1]
    apply (div_le_div_iff₀ (sq_pos_of_pos hdp) (sq_pos_of_pos hdq)).2
    nlinarith only [hpoly]
  have hp0 := wheelLossSlope_nonneg hp.1
  have hq0 := wheelLossSlope_nonneg hq.1
  nlinarith only [hs,hp0,hq0]

theorem wheelRimProduct_hasDerivAt (x : ℝ) :
    HasDerivAt wheelRimProduct (-(3/4)*Real.sin (triangleThreshold+x)) x := by
  have ht := (hasDerivAt_const x triangleThreshold).add (hasDerivAt_id x)
  have hh := ((hasDerivAt_const x (1 : ℝ)).add
    (((Real.hasDerivAt_cos (triangleThreshold+x)).comp x ht).const_mul 3)).div_const 4
  convert hh using 1
  · funext y; simp only [wheelRimProduct, id_eq, Pi.add_apply, Function.comp]
  · ring

theorem wheelLoss_slope_identity {x : ℝ} (hx : x ∈ Ioo 0 wheelLossMax) :
    (3/4)*Real.sin (triangleThreshold+x)*wheelLensDensity (wheelRimProduct x) =
      wheelLossSlope (wheelRimProduct x) := by
  let b := wheelRimProduct x
  have hb := wheelRimProduct_strict_bounds hx
  change (1/3 : ℝ)<b ∧ b<(1/2 : ℝ) at hb
  have h1 : 0 < 1-b := by linarith [hb.2]
  have h3 : 0 < 3*b-1 := by linarith [hb.1]
  have hp : 0 < 1+b := by linarith [hb.1]
  have hroot3 : (Real.sqrt (3 : ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hrootb : (Real.sqrt (3*b-1))^2=3*b-1 := Real.sq_sqrt h3.le
  have hroot1 : (Real.sqrt (1-b))^2=1-b := Real.sq_sqrt h1.le
  have hsin : Real.sin (triangleThreshold+x)^2 = (8/9)*(1-b)*(1+2*b) := by
    have hc : Real.cos (triangleThreshold+x) = (4*b-1)/3 := by dsimp [b,wheelRimProduct]; ring
    have hh := Real.sin_sq_add_cos_sq (triangleThreshold+x)
    rw [hc] at hh
    nlinarith only [hh]
  have hsq : ((3/4)*Real.sin (triangleThreshold+x)*wheelLensDensity b)^2 = wheelLossSlope b^2 := by
    rw [wheelLossSlope_sq hb.1.le]
    dsimp [wheelLensDensity]
    simp only [mul_pow,div_pow,hsin,hroot3,hrootb,hroot1]
    field_simp [hp.ne',h1.ne']
    <;> ring
  have hsnon : 0 ≤ Real.sin (triangleThreshold+x) :=
    Real.sin_nonneg_of_mem_Icc (wheel_angle_bounds ⟨hx.1.le,hx.2.le⟩)
  have hdnon : 0 ≤ wheelLensDensity b := by dsimp [wheelLensDensity]; positivity
  have hl : 0 ≤ (3/4)*Real.sin (triangleThreshold+x)*wheelLensDensity b := by positivity
  have hr := wheelLossSlope_nonneg hb.1.le
  nlinarith only [hsq,hl,hr]

theorem wheelLossCurve_hasDerivAt {x : ℝ} (hx : x ∈ Ioo 0 wheelLossMax) :
    HasDerivAt wheelLossCurve (wheelLossSlope (wheelRimProduct x)) x := by
  have hb := wheelRimProduct_strict_bounds hx
  have hd := (hasDerivAt_const x (wheelLensClosed (1/2))).sub
    ((wheelLensClosed_hasDerivAt _ hb.1 hb.2).comp x (wheelRimProduct_hasDerivAt x))
  have hd' : (0 : ℝ) - wheelLensDensity (wheelRimProduct x) *
        (-(3/4) * Real.sin (triangleThreshold+x)) =
      (3/4) * Real.sin (triangleThreshold+x) * wheelLensDensity (wheelRimProduct x) := by ring
  rw [hd', wheelLoss_slope_identity hx] at hd
  exact hd

theorem wheelLossCurve_continuousOn : ContinuousOn wheelLossCurve wheelLossDomain := by
  have hr : Continuous wheelRimProduct := by
    exact ((continuous_const.add (continuous_const.mul (Real.continuous_cos.comp (continuous_const.add continuous_id)))).div_const 4)
  exact continuousOn_const.sub (wheelLensClosed_continuousOn.comp hr.continuousOn
    (fun x hx => wheelRimProduct_bounds hx))

theorem wheelLossCurve_concave : ConcaveOn ℝ wheelLossDomain wheelLossCurve := by
  have hanti : AntitoneOn (deriv wheelLossCurve) (interior wheelLossDomain) := by
    dsimp [wheelLossDomain]
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(wheelLossCurve_hasDerivAt hx).deriv,(wheelLossCurve_hasDerivAt hy).deriv]
    exact wheelLossSlope_monotone (wheelRimProduct_bounds ⟨hy.1.le,hy.2.le⟩)
      (wheelRimProduct_bounds ⟨hx.1.le,hx.2.le⟩)
      (wheelRimProduct_antitone ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩ hxy)
  apply hanti.concaveOn_of_deriv (convex_Icc _ _) wheelLossCurve_continuousOn
  rw [interior_Icc]
  exact fun x hx => (wheelLossCurve_hasDerivAt hx).differentiableAt.differentiableWithinAt

theorem wheelLossCurve_monotone : MonotoneOn wheelLossCurve wheelLossDomain := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) wheelLossCurve_continuousOn
  · rw [interior_Icc]
    exact fun x hx => (wheelLossCurve_hasDerivAt hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(wheelLossCurve_hasDerivAt hx).deriv]
    exact wheelLossSlope_nonneg (wheelRimProduct_bounds ⟨hx.1.le,hx.2.le⟩).1

theorem wheelLossCurve_zero : wheelLossCurve 0=0 := by rw [wheelLossCurve,wheelRimProduct_zero]; ring

theorem wheelLossCurve_eta :
    wheelLossCurve wheelLossEta=wheelLensClosed (1/2)-wheelLensClosed (11/27) := by
  rw [wheelLossCurve,wheelRimProduct_eta]

theorem wheelLossCurve_nonneg {x : ℝ} (hx : x ∈ wheelLossDomain) : 0 ≤ wheelLossCurve x := by
  have hh := wheelLossCurve_monotone (show (0 : ℝ) ∈ wheelLossDomain from ⟨le_rfl,wheelLossMax_pos.le⟩) hx hx.1
  rwa [wheelLossCurve_zero] at hh

#print axioms wheelLossCurve_hasDerivAt
#print axioms wheelLossCurve_concave
#print axioms wheelLossCurve_monotone
end Erdos1084.PaperBCompletion
