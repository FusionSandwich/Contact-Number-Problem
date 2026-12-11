import PaperBCompletion.ActualFaceAreaFloorNumerics
import PaperBCompletion.ActualFourDartArea

/-! Actual genuine original-walk regions meet the exact lower endpoints
in the recovered PR price rows. The length4 case uses the true-region quad
floor; long walks use NONNEGATIVE actual R-free area and the original bank. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actualWholeWalk_long_area_rational_floor (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o)
    (hm5 : 5≤actualWholeWalkLength hX F) (hm7 : actualWholeWalkLength hX F≤7) :
    actualFaceAreaFloor (actualWholeWalkLength hX F)≤solidAngle.real F.val := by
  have Hfree := actualWholeWalk_Rfree_coarse_upper hX hconn F
  have HZ : 0≤solidAngle.real (F.val∩actualRFree X o) := ENNReal.toReal_nonneg
  have HA : 0≤solidAngle.real F.val := ENNReal.toReal_nonneg
  have HG := mul_le_mul_of_nonneg_right faceEnvelope_gamma_bounds.2 HA
  have hmR : (5:ℝ)≤(actualWholeWalkLength hX F:ℝ) := by exact_mod_cast hm5
  have HC := mul_le_mul_of_nonneg_left faceEnvelope_cap_product_lower
    (show 0≤(actualWholeWalkLength hX F:ℝ)-2 by linarith only [hmR])
  have HL := mul_le_mul_of_nonneg_left faceEnvelope_contact_lens_bounds.2
    (Nat.cast_nonneg (actualWholeWalkLength hX F) : (0:ℝ)≤actualWholeWalkLength hX F)
  have Hnum := faceAreaFloor_long_numerical (actualWholeWalkLength hX F) hm5 hm7
  nlinarith only [Hfree,HZ,HG,HC,HL,Hnum]

theorem actualWholeWalk_area_rational_floor (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (hfive : 5≤Fintype.card (ContactStarVertex X o)) (F : ActualComplementaryFace X o)
    (hm4 : 4≤actualWholeWalkLength hX F) (hm7 : actualWholeWalkLength hX F≤7) :
    actualFaceAreaFloor (actualWholeWalkLength hX F)≤solidAngle.real F.val := by
  by_cases hm : actualWholeWalkLength hX F=4
  · let E := actualDartOrbitRegionEquiv hX hconn
    have Hlen : actualDartOrbitLength hX (E.symm F)=4 :=
      (actualWholeWalkLength_eq_orbitLength hX hconn F).symm.trans hm
    have H := actual_length_four_region_area_floor hX hconn hfive (E.symm F) Hlen
    have Hreg : actualDartOrbitRegion hX (E.symm F)=F := E.apply_symm_apply F
    rw [Hreg] at H
    simpa only [hm,actualFaceAreaFloor] using faceAreaFloor_quad_numerical.trans H
  · exact actualWholeWalk_long_area_rational_floor hX hconn F (by omega) hm7

#print axioms actualWholeWalk_long_area_rational_floor
#print axioms actualWholeWalk_area_rational_floor
end
end Erdos1084.PaperBCompletion
