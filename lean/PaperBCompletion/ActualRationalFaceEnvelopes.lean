import PaperBCompletion.ActualFaceEnvelopeIntercepts
import Chain3D.PaperBFaceNumerics

/-! Actual original facial geometry supplies the EXACT rational envelopes
used by the recovered PR scalar rows. No actual price, favorable area or
numerical-envelope inequality is assumed. Shared row budgets are separate. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actualWholeWalk_Rfree_rational_envelopes (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o)
    (hm4 : 4≤actualWholeWalkLength hX F) (hm7 : actualWholeWalkLength hX F≤7) :
    solidAngle.real (F.val∩actualRFree X o)≤
      min (rationalFaceEnvelope (12757759077/15625000000)
          (actualFaceAffineIntercept (actualWholeWalkLength hX F)) 0 (solidAngle.real F.val))
        (rationalFaceEnvelope (12757759077/15625000000)
          (actualFaceCurvedIntercept (actualWholeWalkLength hX F))
          (229228166653/1000000000000) (solidAngle.real F.val)) := by
  have Hcoarse := actualWholeWalk_Rfree_coarse_upper hX hconn F
  have Hcurved := (actualWholeWalk_Rfree_affine_curved_upper hOuter hX hconn F).2
  have HC := faceEnvelope_intercepts_enclose_actual (actualWholeWalkLength hX F) hm4 hm7
  have HA : 0≤solidAngle.real F.val := ENNReal.toReal_nonneg
  have Hg : Real.sqrt (2/3)≤(12757759077/15625000000:ℝ) :=
    faceEnvelope_gamma_bounds.2.trans (by norm_num)
  have Hga := mul_le_mul_of_nonneg_right Hg HA
  have Hk : (229228166653/1000000000000:ℝ)≤actualWholeWalkLensSlope :=
    (by norm_num : (229228166653/1000000000000:ℝ)≤229228166653573/10^15).trans
      faceEnvelope_lens_slope_bounds.1
  have Hka := mul_le_mul_of_nonneg_right Hk
    (Real.sqrt_nonneg (solidAngle.real F.val*(4*Real.pi-solidAngle.real F.val)))
  apply le_min
  · unfold rationalFaceEnvelope
    simp only [zero_mul,sub_zero]
    linarith only [Hcoarse,HC.1,Hga]
  · unfold rationalFaceEnvelope sphericalPerimeterProfile
    linarith only [Hcurved,HC.2,Hga,Hka]

#print axioms actualWholeWalk_Rfree_rational_envelopes
end
end Erdos1084.PaperBCompletion
