import PaperBCompletion.ActualRegionalWeightedSubdivisionCorners
import PaperBCompletion.ActualRegionalWeightedSubdivisionEdges
import PaperBCompletion.ActualRegionalGirard

/-! True ORIGINAL whole-walk Gauss--Bonnet. All inserted refinement
corners cancel against the corresponding inserted edge-side occurrences.
The original walk length is proved to be its actual dart-orbit length,
including repeated vertices, slit returns, and both banks of bridges. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

theorem actualWholeWalk_boundary_real_decomposition (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    (actualRegionalBoundaryIncidence hX (actualComplementaryFaceAuxLabel hX F):ℝ)=
      (∑e : ActualSubdivisionOriginalEdge X o,
        (actualWholeWalkInsertedCount hX e:ℝ)*(actualWholeWalkEdgeWeight hX e F:ℝ))+
      (actualWholeWalkLength hX F:ℝ) := by
  have H : actualRegionalBoundaryIncidence hX (actualComplementaryFaceAuxLabel hX F)=
      (∑e : ActualSubdivisionOriginalEdge X o,
        actualWholeWalkInsertedCount hX e*actualWholeWalkEdgeWeight hX e F)+actualWholeWalkLength hX F := by
    rw [actualRegional_weighted_subdivision_boundary hX hconn F]
    simp only [add_mul,one_mul,Finset.sum_add_distrib,actualWholeWalkLength]
  exact_mod_cast H

theorem actualWholeWalk_gaussBonnet (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    solidAngle.real F.val=actualRegionCornerAngleSum hX F-
      ((actualWholeWalkLength hX F:ℝ)-2)*Real.pi := by
  have HG := actualRegional_girard_genuineFace hX hconn F
  have HC := actualRegional_weighted_subdivision_corner_bank hX hconn F
  have HB := actualWholeWalk_boundary_real_decomposition hX hconn F
  rw [HC,HB] at HG
  nlinarith only [HG]

theorem actualWholeWalk_gaussBonnet_orbit (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    solidAngle.real F.val=actualRegionCornerAngleSum hX F-
      ((actualDartOrbitLength hX ((actualDartOrbitRegionEquiv hX hconn).symm F):ℝ)-2)*Real.pi := by
  letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
  rw [←actualWholeWalkLength_eq_orbitLength hX hconn F]
  exact actualWholeWalk_gaussBonnet hX hconn F

#print axioms actualWholeWalk_boundary_real_decomposition
#print axioms actualWholeWalk_gaussBonnet
#print axioms actualWholeWalk_gaussBonnet_orbit
end
end Erdos1084.PaperBCompletion
