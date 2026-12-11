import PaperBCompletion.ActualRegionalCornerBank
import PaperBCompletion.ActualAuxiliaryTraceCapMain

/-! Regional refinement-angle banks at genuine strict ORIGINAL arc points.
The two actual half-region labels come from trace clearance and can agree.
Only actual mesh-vertex membership is required for the refinement corner
calculation; no local half-plane, area or angle-bank premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem actualRegional_auxiliary_corner_bank {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected)
    (d : ActualStarDart X o) (p : UnitDirections)
    (hp : (p:Pt)∈contactShortArc d.fst d.snd)
    (hp0 : (p:Pt)≠contactStarRay d.fst) (hp1 : (p:Pt)≠contactStarRay d.snd)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (hpV : (p:Pt)∈finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX))) :
    ∃c0 : ℝ,∃Fp Fn : ActualComplementaryFace X o,0<c0 ∧ c0<1 ∧
      auxiliaryCapStrictPos p.val (complementaryEdgeNormal hX d) c0⊆Fp.val ∧
      auxiliaryCapStrictNeg p.val (complementaryEdgeNormal hX d) c0⊆Fn.val ∧
      ∀F : ActualComplementaryFace X o,
        (∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
          finiteMeshIncidentAngle p.val
            (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))=
        Real.pi*((if F=Fp then (1:ℝ) else 0)+(if F=Fn then (1:ℝ) else 0)) := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  have hu : ∃i : ActualOriginalMeshFacet (o:=o) hX,
      (p:Pt)∈finiteMeshTripleVertices (T i) := (finiteMesh_vertexFinset_mem T _).mp hpV
  obtain ⟨c1,hc10,hc11,Hmesh⟩ := finiteProperMesh_uniform_corner_cap_area T
    (actualMeshFacetTriple_proper C) (actualMeshFacetTriple_conforming C) p.val hu
  obtain ⟨c0,Fp,Fn,hc00,hc01,_,⟨hpos,hneg⟩,Hcap⟩ :=
    actual_auxiliary_trace_cap_account hX d p hp hp0 hp1
  refine ⟨c0,Fp,Fn,hc00,hc01,hpos,hneg,?_⟩
  intro F
  let c : ℝ := (1+max c0 c1)/2
  have hmax : max c0 c1<1 := max_lt hc01 hc11
  have hc : c<1 := by dsimp only [c];linarith only [hmax]
  have hmaxc : max c0 c1≤c := by dsimp only [c];linarith only [hmax]
  have hc0c : c0≤c := (le_max_left _ _).trans hmaxc
  have hc1c : c1≤c := (le_max_right _ _).trans hmaxc
  have HA := actualRegional_real_inter_genuineFace hX hconn F
    (unitCap p.val c) (unitCap_isClosed _ _).measurableSet
  have HB := Hcap c hc0c hc.le F
  rw [Set.inter_comm] at HB
  have HE :
      (1-c)*(∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
        finiteMeshIncidentAngle p.val
          (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))=
      (1-c)*(Real.pi*((if F=Fp then (1:ℝ) else 0)+(if F=Fn then (1:ℝ) else 0))) := by
    calc
      _=∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
        (1-c)*finiteMeshIncidentAngle p.val
          (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i) :=
        Finset.mul_sum _ _ _
      _=∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
        solidAngle.real (unitCap p.val c∩
          sphericalMinorTriangle (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).1
            (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).2.1
            (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i).2.2) :=
        Finset.sum_congr rfl (fun i _=>(Hmesh c hc1c hc.le i.val).symm)
      _=solidAngle.real (unitCap p.val c∩F.val) := HA.symm
      _=(1-c)*Real.pi*((if F=Fp then (1:ℝ) else 0)+(if F=Fn then (1:ℝ) else 0)) := HB
      _=_ := by ring
  exact mul_left_cancel₀ (sub_pos.mpr hc).ne' HE

#print axioms actualRegional_auxiliary_corner_bank
end
end Erdos1084.PaperBCompletion
