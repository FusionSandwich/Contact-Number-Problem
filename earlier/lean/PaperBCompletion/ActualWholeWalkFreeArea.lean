import PaperBCompletion.ActualWholeWalkGaussBonnet
import PaperBCompletion.ActualSmallCapCornerBank

/-! Exact original R-cap sector subtraction and whole-walk free area.
This strengthens the earlier unconditional envelope inequality to equality
for a connected nontrivial actual original drawing. All actual half-lens
side incomes remain the original retained-contact accounting. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actualWholeWalk_original_Rcap_exact (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (u : ContactStarVertex X o) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRCap u)=
      (1-Real.sqrt (2/3))*(∑i : DartAngleIndex u,(dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
        (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0)) := by
  have hγ : Real.sqrt (2/3:ℝ)≤1 := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have hn := Real.sqrt_nonneg (2/3:ℝ)
    nlinarith only [hs,hn]
  obtain ⟨v,hvu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil=>exact False.elim (hvu rfl)
  | cons h p=>exact actual_small_cap_region_corner_bank hX u ⟨_,h⟩ F _ le_rfl hγ

theorem actualWholeWalk_original_Rcap_sum_exact (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    (∑i : ActualRCapIndex X o,solidAngle.real (F.val∩actualRCap (actualRCapEnumeration X o i)))=
      (1-Real.sqrt (2/3))*actualRegionCornerAngleSum hX F := by
  unfold actualRegionCornerAngleSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _=>actualWholeWalk_original_Rcap_exact hX hconn _ F)

theorem actualWholeWalk_Rfree_eq_envelope (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRFree X o)=actualRegionGeometricEnvelope hX F := by
  unfold actualRegionGeometricEnvelope
  rw [actual_region_R_free_side_identity hX F,actualWholeWalk_original_Rcap_sum_exact hX hconn F]

theorem actualWholeWalk_Rfree_exact (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRFree X o)=Real.sqrt (2/3)*solidAngle.real F.val-
      ((actualWholeWalkLength hX F:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+
      actualRegionRShortSideIncome hX F := by
  have HG := actualWholeWalk_gaussBonnet_orbit hX hconn F
  rw [←actualWholeWalkLength_eq_orbitLength hX hconn F] at HG
  have Hangle : actualRegionCornerAngleSum hX F=solidAngle.real F.val+
      ((actualWholeWalkLength hX F:ℝ)-2)*Real.pi := by linarith only [HG]
  rw [actualWholeWalk_Rfree_eq_envelope hX hconn F,actualRegionGeometricEnvelope,Hangle]
  ring

theorem actualWholeWalk_Rfree_orbit_exact (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRFree X o)=Real.sqrt (2/3)*solidAngle.real F.val-
      ((actualDartOrbitLength hX ((actualDartOrbitRegionEquiv hX hconn).symm F):ℝ)-2)*Real.pi*
        (1-Real.sqrt (2/3))+actualRegionRShortSideIncome hX F := by
  rw [←actualWholeWalkLength_eq_orbitLength hX hconn F]
  exact actualWholeWalk_Rfree_exact hX hconn F

#print axioms actualWholeWalk_original_Rcap_sum_exact
#print axioms actualWholeWalk_Rfree_eq_envelope
#print axioms actualWholeWalk_Rfree_exact
#print axioms actualWholeWalk_Rfree_orbit_exact
end
end Erdos1084.PaperBCompletion
