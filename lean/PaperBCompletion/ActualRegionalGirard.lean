import PaperBCompletion.ActualRegionalGirardAngles
import PaperBCompletion.ActualRegionalEulerEquality

/-! Actual regional Girard with every trace corner and boundary-edge
occurrence retained. Regional chi=1 is a DERIVED geometric theorem. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

theorem actualRegional_girard (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (D : ActualAuxDualComponent (o:=o) hX) :
    solidAngle.real (actualAuxFreeCell hX D)=actualRegionalTraceCornerBank hX D-
      ((actualRegionalBoundaryIncidence hX D:ℝ)-2)*Real.pi := by
  have Harea := actualRegional_area_corner_decomposition hX D
  have Hchi : (Fintype.card (ActualRegionalMeshFacet hX D):ℝ)+
      ((actualRegionalFreeVertexFinset hX D).card:ℝ)=((actualRegionalAuxEdgeFinset hX D).card:ℝ)+1 := by
    exact_mod_cast actualRegionalMesh_chi_eq_one hX hconn D
  have Hb : (3:ℝ)*(Fintype.card (ActualRegionalMeshFacet hX D):ℝ)=
      2*((actualRegionalAuxEdgeFinset hX D).card:ℝ)+(actualRegionalBoundaryIncidence hX D:ℝ) := by
    exact_mod_cast actualRegional_boundary_incidence_count hX D
  have Hcoef : 2*((actualRegionalFreeVertexFinset hX D).card:ℝ)-
      (Fintype.card (ActualRegionalMeshFacet hX D):ℝ)=2-(actualRegionalBoundaryIncidence hX D:ℝ) := by
    linarith only [Hchi,Hb]
  calc
    _=actualRegionalTraceCornerBank hX D+
        (2*((actualRegionalFreeVertexFinset hX D).card:ℝ)-
          (Fintype.card (ActualRegionalMeshFacet hX D):ℝ))*Real.pi := by rw [Harea];ring
    _=actualRegionalTraceCornerBank hX D+(2-(actualRegionalBoundaryIncidence hX D:ℝ))*Real.pi := by rw [Hcoef]
    _=_ := by ring

theorem actualRegional_girard_genuineFace (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    solidAngle.real F.val=
      actualRegionalTraceCornerBank hX (actualComplementaryFaceAuxLabel hX F)-
      ((actualRegionalBoundaryIncidence hX (actualComplementaryFaceAuxLabel hX F):ℝ)-2)*Real.pi := by
  rw [actualComplementaryFace_eq_auxFreeCell hX hconn F]
  exact actualRegional_girard hX hconn _

#print axioms actualRegional_girard
#print axioms actualRegional_girard_genuineFace
end
end Erdos1084.PaperBCompletion
