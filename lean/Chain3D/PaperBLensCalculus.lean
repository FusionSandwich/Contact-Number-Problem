import Chain3D.PaperBLensIntegral
import PaperBCompletion.WheelLensLossScalar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Reuse the already-checked exact pure lens calculus.
The integral proof is retained from PaperBLensCalculus; the
renamed derivative and continuity proofs are imported rather than repeated.
This module does not assume identification with measured cap lenses. -/
namespace Erdos1084.Chain3D.PaperB

open MeasureTheory Set Erdos1084.PaperBCompletion
open scoped Interval

noncomputable abbrev lensClosed := wheelLensClosed
noncomputable abbrev lensDensity := wheelLensDensity

theorem lensClosed_tangent : lensClosed (1/3) = 0 := wheelLensClosed_tangent

theorem lensClosed_hasDerivAt (b : ℝ) (hb : 1/3 < b) (hb1 : b < 1/2) :
    HasDerivAt lensClosed (lensDensity b) b := wheelLensClosed_hasDerivAt b hb hb1

theorem lensClosed_continuousOn : ContinuousOn lensClosed (Icc (1/3 : ℝ) (1/2)) :=
  wheelLensClosed_continuousOn

theorem lensDensity_continuousOn : ContinuousOn lensDensity (Icc (1/3 : ℝ) (1/2)) :=
  wheelLensDensity_continuousOn

/-- Exact FTC; actual cap-lens evaluation is proved in a subsequent module. -/
theorem lensClosed_density_integral (b : ℝ) (hb : 1/3 ≤ b) (hb1 : b ≤ 1/2) :
    (∫ t in (1/3 : ℝ)..b, lensDensity t) = lensClosed b := by
  have hsub : Icc (1/3 : ℝ) b ⊆ Icc (1/3 : ℝ) (1/2) :=
    fun _ hx => ⟨hx.1,hx.2.trans hb1⟩
  have hc := lensClosed_continuousOn.mono hsub
  have hd := lensDensity_continuousOn.mono hsub
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hc
    (fun t ht => lensClosed_hasDerivAt t ht.1 (ht.2.trans_le hb1))
    (hd.intervalIntegrable_of_Icc hb)
  simpa only [lensClosed_tangent,sub_zero] using H

#print axioms lensClosed_hasDerivAt
#print axioms lensClosed_density_integral

end Erdos1084.Chain3D.PaperB
