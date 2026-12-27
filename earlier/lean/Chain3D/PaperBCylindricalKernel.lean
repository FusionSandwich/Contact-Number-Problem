import Chain3D.PaperBCapConeCore
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Selected exact endpoint-safe radial integral from the earlier LensCylindrical development.
The nonnegative polar change-of-variables wrapper is proved from the installed
Mathlib Jacobian theorem and existing polar derivative, not assumed. -/
namespace Erdos1084.Chain3D.PaperB
open Set MeasureTheory Real
open scoped ENNReal Interval RealInnerProductSpace Topology

theorem cylinder_outer_primitive (x : ℝ) (hx : -1 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => -(2/3 : ℝ)*(1-t^2)*Real.sqrt (1-t^2))
      (2*x*Real.sqrt (1-x^2)) x := by
  have hp : 0 < 1-x^2 := by nlinarith
  have hs : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.mpr hp
  have hd : HasDerivAt (fun t : ℝ => 1-t^2) (-2*x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2) using 1
    · funext t
      simp
    · simp
  have h := ((hd.mul ((Real.hasDerivAt_sqrt hp.ne').comp x hd)).const_mul (-(2/3 : ℝ)))
  convert h using 1
  · funext t
    dsimp
    ring
  · dsimp
    have he := Real.sq_sqrt hp.le
    field_simp
    nlinarith

theorem cylinder_outer_integral (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫ x in c..(1 : ℝ), 2*x*Real.sqrt (1-x^2)) =
      (2/3 : ℝ)*(1-c^2)*Real.sqrt (1-c^2) := by
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc1
    (f := fun t : ℝ => -(2/3 : ℝ)*(1-t^2)*Real.sqrt (1-t^2))
    (f' := fun t : ℝ => 2*t*Real.sqrt (1-t^2))
    (by fun_prop)
    (fun t ht => cylinder_outer_primitive t (by linarith [ht.1]) ht.2)
    (by exact (by fun_prop : Continuous (fun t : ℝ => 2*t*Real.sqrt (1-t^2))).intervalIntegrable _ _)
  simpa using H


theorem lintegral_comp_polarCoord_symm (f : ℝ × ℝ → ℝ≥0∞) :
    (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1*f (polarCoord.symm p)) = ∫⁻ p, f p := by
  let B : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun p =>
    LinearMap.toContinuousLinearMap (Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      !![cos p.2,-p.1*sin p.2; sin p.2,p.1*cos p.2])
  have hder : ∀ p ∈ polarCoord.symm.source, HasFDerivAt polarCoord.symm (B p) p :=
    fun p _hp => hasFDerivAt_polarCoord_symm p
  have hdet : ∀ p, (B p).det = p.1 := by
    intro p
    conv_rhs => rw [← one_mul p.1,← cos_sq_add_sin_sq p.2]
    simp only [B,neg_mul,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,
      Matrix.det_fin_two_of,sub_neg_eq_add]
    ring
  have himage : polarCoord.symm '' polarCoord.target = polarCoord.source :=
    PartialEquiv.image_source_eq_target polarCoord.symm.toPartialEquiv
  symm
  calc
    (∫⁻ p, f p) = ∫⁻ p in polarCoord.source, f p := by
      rw [Measure.restrict_congr_set polarCoord_source_ae_eq_univ,Measure.restrict_univ]
    _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal |(B p).det| * f (polarCoord.symm p) := by
      rw [← himage]
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        polarCoord.symm.open_source.measurableSet
        (fun p hp => (hder p hp).hasFDerivWithinAt) polarCoord.symm.injOn f
    _ = _ := by
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      dsimp only
      rw [hdet,abs_of_pos hp.1]

#print axioms cylinder_outer_integral
#print axioms lintegral_comp_polarCoord_symm

end Erdos1084.Chain3D.PaperB
