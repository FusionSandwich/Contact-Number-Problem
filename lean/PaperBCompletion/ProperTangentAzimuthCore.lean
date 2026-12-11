import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual closed planar wedge in principal-argument coordinates.
Zero and both boundary rays are included explicitly. -/
namespace Erdos1084.PaperBCompletion
open Set
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 2048

def properTangentAzimuthAngle (C S : ℝ) : ℝ := Complex.arg (⟨C,S⟩:ℂ)

theorem properTangentAzimuthAngle_range (C S : ℝ) (hS : 0<S) :
    0<properTangentAzimuthAngle C S ∧ properTangentAzimuthAngle C S<Real.pi := by
  have h0 : 0≤Complex.arg (⟨C,S⟩:ℂ) := Complex.arg_nonneg_iff.mpr hS.le
  constructor
  · by_contra H
    have he : Complex.arg (⟨C,S⟩:ℂ)=0 := le_antisymm (le_of_not_gt H) h0
    have hz : S=0 := (Complex.arg_eq_zero_iff.mp he).2
    linarith
  · exact Complex.arg_lt_pi_iff.mpr (Or.inr hS.ne')

theorem properTangentAzimuth_determinant (C S : ℝ) (z : ℂ) :
    S*z.re-C*z.im=norm (⟨C,S⟩:ℂ)*norm z*
      Real.sin (properTangentAzimuthAngle C S-Complex.arg z) := by
  rw [Real.sin_sub]
  calc
    _=(norm (⟨C,S⟩:ℂ)*Real.sin (Complex.arg (⟨C,S⟩:ℂ)))*
        (norm z*Real.cos (Complex.arg z))-
      (norm (⟨C,S⟩:ℂ)*Real.cos (Complex.arg (⟨C,S⟩:ℂ)))*
        (norm z*Real.sin (Complex.arg z)) := by
      rw [Complex.norm_mul_sin_arg,Complex.norm_mul_cos_arg,
        Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
    _=_ := by unfold properTangentAzimuthAngle;ring

theorem properTangentAzimuth_arg_iff (C S : ℝ) (hS : 0<S) (z : ℂ) :
    Complex.arg z∈Icc 0 (properTangentAzimuthAngle C S) ↔
      0≤z.im ∧ 0≤S*z.re-C*z.im := by
  obtain ⟨hphi0,hphi1⟩ := properTangentAzimuthAngle_range C S hS
  by_cases hz : z=0
  · simp [hz,hphi0.le]
  have hw : (⟨C,S⟩:ℂ)≠0 := by
    intro he
    have H := congrArg Complex.im he
    change S=0 at H
    linarith
  constructor
  · rintro ⟨ht0,ht1⟩
    refine ⟨Complex.arg_nonneg_iff.mp ht0,?_⟩
    rw [properTangentAzimuth_determinant]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht1) (by linarith))
  · rintro ⟨hy,hdet⟩
    have ht0 : 0≤Complex.arg z := Complex.arg_nonneg_iff.mpr hy
    refine ⟨ht0,?_⟩
    by_contra H
    have hs : Real.sin (properTangentAzimuthAngle C S-Complex.arg z)<0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr (lt_of_not_ge H))
        (by linarith [Complex.arg_le_pi z])
    have hn := mul_neg_of_pos_of_neg
      (mul_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hz)) hs
    rw [←properTangentAzimuth_determinant C S z] at hn
    linarith

/-- Literal x+iy form, with zero still included. -/
theorem properTangentAzimuth_coordinates_iff (C S x y : ℝ) (hS : 0<S) :
    Complex.arg (⟨x,y⟩:ℂ)∈Icc 0 (properTangentAzimuthAngle C S) ↔
      0≤y ∧0≤S*x-C*y := properTangentAzimuth_arg_iff C S hS ⟨x,y⟩

#print axioms properTangentAzimuthAngle_range
#print axioms properTangentAzimuth_determinant
#print axioms properTangentAzimuth_arg_iff
end
end Erdos1084.PaperBCompletion
