import PaperBCompletion.ActualDartRegionInjectiveTraceSubcomplex
import PaperBCompletion.FiniteProperMeshAngleCounting

/-! Actual finite mesh vertices and exact original minor-arc parameters.
No subdivision, consecutive-edge or count premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

def actualSubdivisionMeshVertices {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) : Finset Pt := by
  let C := actualOriginalPlaneMesh (o:=o) hX
  letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
  exact finiteMeshVertexFinset (actualMeshFacetTriple C)

def actualOriginalArcParameter {X : Finset Pt} {o : Pt} (_hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : Pt) : ComplementaryArcInterval := by
  classical
  exact if hp : p∈contactShortArc d.fst d.snd then
    Classical.choose ((Set.ext_iff.mp (complementaryArcPoint_range (contactStarRay d.fst) (contactStarRay d.snd)) p).mpr hp)
  else ⟨0,by norm_num⟩

theorem actualOriginalArcParameter_point {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : Pt) (hp : p∈contactShortArc d.fst d.snd) :
    complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) (actualOriginalArcParameter hX d p)=p := by
  unfold actualOriginalArcParameter
  rw [dif_pos hp]
  exact Classical.choose_spec ((Set.ext_iff.mp (complementaryArcPoint_range (contactStarRay d.fst) (contactStarRay d.snd)) p).mpr hp)

theorem actualOriginalArcParameter_left_inverse {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (t : ComplementaryArcInterval) :
    actualOriginalArcParameter hX d (complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t)=t := by
  apply complementaryArcPoint_injective _ _ (contactStarRay_norm _) (contactStarRay_norm _)
    d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1)
  exact actualOriginalArcParameter_point hX d _ ((complementaryArcPoint_range _ _).subset ⟨t,rfl⟩)

theorem actualTraceSubdivision_original_vertex {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) : contactStarRay u∈actualSubdivisionMeshVertices (o:=o) hX := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
  change contactStarRay u∈finiteMeshVertexFinset (actualMeshFacetTriple C)
  apply (finiteMesh_vertexFinset_mem _ _).mpr
  obtain ⟨S,hS,hu⟩ := actualOriginalVertex_constructedMesh_vertex hX u
  refine ⟨⟨S,hS⟩,?_⟩
  change contactStarRay u∈actualFacetVertices (actualFacetRepresentative S)
  rw [(actualFacetRepresentative_spec S (C.proper S hS)).2]
  exact hu

theorem actualTraceSubdivision_vertex_norm {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (p : Pt) (hp : p∈actualSubdivisionMeshVertices (o:=o) hX) : ‖p‖=1 := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
  change p∈finiteMeshVertexFinset (actualMeshFacetTriple C) at hp
  exact finiteMesh_vertex_norm _ (actualMeshFacetTriple_proper C) p ((finiteMesh_vertexFinset_mem _ _).mp hp)

def actualArcMeshVertices {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : Finset Pt :=
  (actualSubdivisionMeshVertices (o:=o) hX).filter (fun p=>p∈contactShortArc d.fst d.snd)

def actualArcMeshParameters {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : Finset ComplementaryArcInterval :=
  (actualArcMeshVertices hX d).image (actualOriginalArcParameter hX d)

theorem actualArcMeshParameters_card {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : (actualArcMeshParameters hX d).card=(actualArcMeshVertices hX d).card := by
  unfold actualArcMeshParameters
  apply Finset.card_image_iff.mpr
  intro p hp q hq he
  unfold actualArcMeshVertices at hp hq
  have hpA := (Finset.mem_filter.mp hp).2
  have hqA := (Finset.mem_filter.mp hq).2
  have H := congrArg (complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd)) he
  rwa [actualOriginalArcParameter_point hX d p hpA,actualOriginalArcParameter_point hX d q hqA] at H

theorem actualArcMeshVertices_start {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : contactStarRay d.fst∈actualArcMeshVertices hX d := by
  unfold actualArcMeshVertices
  apply Finset.mem_filter.mpr
  refine ⟨actualTraceSubdivision_original_vertex hX d.fst,?_⟩
  rw [←complementaryArcPoint_zero (contactStarRay d.fst) (contactStarRay d.snd) (contactStarRay_norm d.fst)]
  exact (complementaryArcPoint_range _ _).subset ⟨_,rfl⟩

theorem actualArcMeshVertices_end {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : contactStarRay d.snd∈actualArcMeshVertices hX d := by
  unfold actualArcMeshVertices
  apply Finset.mem_filter.mpr
  refine ⟨actualTraceSubdivision_original_vertex hX d.snd,?_⟩
  rw [←complementaryArcPoint_one (contactStarRay d.fst) (contactStarRay d.snd) (contactStarRay_norm d.snd)]
  exact (complementaryArcPoint_range _ _).subset ⟨_,rfl⟩

theorem actualArcMeshParameters_zero {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : (⟨0,by norm_num⟩:ComplementaryArcInterval)∈actualArcMeshParameters hX d := by
  apply Finset.mem_image.mpr
  refine ⟨contactStarRay d.fst,actualArcMeshVertices_start hX d,?_⟩
  rw [←complementaryArcPoint_zero (contactStarRay d.fst) (contactStarRay d.snd) (contactStarRay_norm d.fst)]
  exact actualOriginalArcParameter_left_inverse hX d _

theorem actualArcMeshParameters_one {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : (⟨1,by norm_num⟩:ComplementaryArcInterval)∈actualArcMeshParameters hX d := by
  apply Finset.mem_image.mpr
  refine ⟨contactStarRay d.snd,actualArcMeshVertices_end hX d,?_⟩
  rw [←complementaryArcPoint_one (contactStarRay d.fst) (contactStarRay d.snd) (contactStarRay_norm d.snd)]
  exact actualOriginalArcParameter_left_inverse hX d _

#print axioms actualOriginalArcParameter_point
#print axioms actualOriginalArcParameter_left_inverse
#print axioms actualTraceSubdivision_original_vertex
#print axioms actualTraceSubdivision_vertex_norm
#print axioms actualArcMeshParameters_card
#print axioms actualArcMeshParameters_zero
#print axioms actualArcMeshParameters_one
end
end Erdos1084.PaperBCompletion
