import PaperBCompletion.ActualRegionalMeshData
import PaperBCompletion.ActualRegionAuxCellEquality
import PaperBCompletion.FiniteProperMeshAnglesNullity

/-! Exact regional measure from actual closed refinement facets. The full
original trace is removed only by its PROVED null measure. Distinct regional
facets have derived actual null overlaps; no area/additivity/registration
premise is supplied. All cap and face boundaries remain in the sets. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

theorem actualRegional_closedCell_union (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX) :
    actualAuxComponentClosedCell hX D=⋃i : ActualRegionalMeshFacet hX D,
      sphericalMinorTriangle (actualRegionalMeshTriple hX D i).1
        (actualRegionalMeshTriple hX D i).2.1 (actualRegionalMeshTriple hX D i).2.2 := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,hpi⟩ := (actualAuxClosedCell_mem hX D p).mp hp
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hpi⟩
  · intro hp
    obtain ⟨i,hpi⟩ := Set.mem_iUnion.mp hp
    exact (actualAuxClosedCell_mem hX D p).mpr ⟨i.val,i.property,hpi⟩

theorem actualRegional_triangle_inter_null (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX)
    (i j : ActualRegionalMeshFacet hX D) (hij : i≠j) :
    solidAngle (sphericalMinorTriangle (actualRegionalMeshTriple hX D i).1
      (actualRegionalMeshTriple hX D i).2.1 (actualRegionalMeshTriple hX D i).2.2 ∩
      sphericalMinorTriangle (actualRegionalMeshTriple hX D j).1
      (actualRegionalMeshTriple hX D j).2.1 (actualRegionalMeshTriple hX D j).2.2)=0 := by
  have hval : i.val≠j.val := fun h=>hij (Subtype.ext h)
  exact finiteMesh_distinct_triangle_inter_null _ _ _ _ _ _
    (actualRegionalMeshTriple_proper hX D i) (actualRegionalMeshTriple_proper hX D j)
    (actualMeshFacetTriple_distinct _ i.val j.val hval)
    (actualMeshFacetTriple_conforming _ i.val j.val)

theorem actualRegional_solidAngle_inter_freeCell (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX)
    (Q : Set UnitDirections) (hQ : MeasurableSet Q) :
    solidAngle (Q∩actualAuxFreeCell hX D)=∑i : ActualRegionalMeshFacet hX D,
      solidAngle (Q∩sphericalMinorTriangle (actualRegionalMeshTriple hX D i).1
        (actualRegionalMeshTriple hX D i).2.1 (actualRegionalMeshTriple hX D i).2.2) := by
  classical
  have hsets : Q∩actualAuxFreeCell hX D=(Q∩actualAuxComponentClosedCell hX D)\actualSphericalTrace X o := by
    ext p
    simp only [actualAuxFreeCell,actualComplement,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_diff]
    tauto
  rw [hsets,measure_diff_null (actualSphericalTrace_solidAngle_zero hX),actualRegional_closedCell_union hX D,
    Set.inter_iUnion]
  have ha : Pairwise (fun i j : ActualRegionalMeshFacet hX D=>AEDisjoint solidAngle
      (Q∩sphericalMinorTriangle (actualRegionalMeshTriple hX D i).1
        (actualRegionalMeshTriple hX D i).2.1 (actualRegionalMeshTriple hX D i).2.2)
      (Q∩sphericalMinorTriangle (actualRegionalMeshTriple hX D j).1
        (actualRegionalMeshTriple hX D j).2.1 (actualRegionalMeshTriple hX D j).2.2)) := by
    intro i j hij
    apply measure_mono_null _ (actualRegional_triangle_inter_null hX D i j hij)
    intro p hp
    exact ⟨hp.1.2,hp.2.2⟩
  rw [measure_iUnion₀ ha (fun i=>(hQ.inter
    (actual_proper_triangle_isClosed (actualRegionalMeshTriple_proper hX D i)).measurableSet).nullMeasurableSet),
    tsum_fintype]

theorem actualRegional_real_inter_freeCell (hX : UnitSeparated X) (D : ActualAuxDualComponent (o:=o) hX)
    (Q : Set UnitDirections) (hQ : MeasurableSet Q) :
    solidAngle.real (Q∩actualAuxFreeCell hX D)=∑i : ActualRegionalMeshFacet hX D,
      solidAngle.real (Q∩sphericalMinorTriangle (actualRegionalMeshTriple hX D i).1
        (actualRegionalMeshTriple hX D i).2.1 (actualRegionalMeshTriple hX D i).2.2) := by
  change (solidAngle (Q∩actualAuxFreeCell hX D)).toReal=∑i : ActualRegionalMeshFacet hX D,
    (solidAngle (Q∩sphericalMinorTriangle (actualRegionalMeshTriple hX D i).1
      (actualRegionalMeshTriple hX D i).2.1 (actualRegionalMeshTriple hX D i).2.2)).toReal
  rw [actualRegional_solidAngle_inter_freeCell hX D Q hQ,
    ENNReal.toReal_sum (fun i _=>measure_ne_top solidAngle _)]

theorem actualRegional_solidAngle_inter_genuineFace (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) (Q : Set UnitDirections) (hQ : MeasurableSet Q) :
    solidAngle (Q∩F.val)=∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
      solidAngle (Q∩sphericalMinorTriangle (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).1
        (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).2.1
        (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).2.2) := by
  rw [actualComplementaryFace_eq_auxFreeCell hX hconn F]
  exact actualRegional_solidAngle_inter_freeCell hX _ Q hQ

theorem actualRegional_real_inter_genuineFace (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) (Q : Set UnitDirections) (hQ : MeasurableSet Q) :
    solidAngle.real (Q∩F.val)=∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
      solidAngle.real (Q∩sphericalMinorTriangle (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).1
        (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).2.1
        (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).2.2) := by
  rw [actualComplementaryFace_eq_auxFreeCell hX hconn F]
  exact actualRegional_real_inter_freeCell hX _ Q hQ

#print axioms actualRegional_solidAngle_inter_freeCell
#print axioms actualRegional_real_inter_freeCell
#print axioms actualRegional_solidAngle_inter_genuineFace
#print axioms actualRegional_real_inter_genuineFace
end
end Erdos1084.PaperBCompletion
