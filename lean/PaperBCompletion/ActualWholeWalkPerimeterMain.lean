import PaperBCompletion.ActualWholeWalkPerimeterBounds

/-! Actual original whole-walk perimeter from an explicit UNIVERSAL
classical input, after DERIVING the actual full frontier cover. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actual_whole_walk_perimeter_isoperimetry (hOuter : GeneralSphericalOuterIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    Real.sqrt (solidAngle.real F.val*(4*Real.pi-solidAngle.real F.val))≤actualWholeWalkPerimeter hX F := by
  apply hOuter F.val (actualComplementaryFace_isOpen F)
    (fun d : ActualWholeWalkFaceDart hX F=>contactStarRay d.val.fst)
    (fun d : ActualWholeWalkFaceDart hX F=>contactStarRay d.val.snd)
    (fun d=>contactStarRay_norm d.val.fst) (fun d=>contactStarRay_norm d.val.snd)
    (fun d=>actual_original_dart_nonantipodal d.val)
  exact actual_original_face_frontier_cover hX hconn F

theorem actual_whole_walk_perimeter_strict_length (hOuter : GeneralSphericalOuterIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    Real.sqrt (solidAngle.real F.val*(4*Real.pi-solidAngle.real F.val))<
      (actualWholeWalkLength hX F:ℝ)*Real.arccos (1/3) :=
  (actual_whole_walk_perimeter_isoperimetry hOuter hX hconn F).trans_lt
    (actual_whole_walk_perimeter_strict_upper hX hconn F)

#print axioms actual_whole_walk_perimeter_isoperimetry
#print axioms actual_whole_walk_perimeter_strict_length
end
end Erdos1084.PaperBCompletion
