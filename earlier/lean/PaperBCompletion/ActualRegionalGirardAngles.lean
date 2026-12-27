import PaperBCompletion.ActualRegionalMeasure
import PaperBCompletion.ActualRegionalBoundaryIncidence

/-! All actual triangle corner occurrences split into original-trace and
free mesh vertices. Free vertices cancel by derived full angular closure. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualRegionalTraceCornerBank (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) : ℝ :=
  ∑q∈(finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX))).filter
      (fun q=>q∈Subtype.val '' actualSphericalTrace X o),
    ∑i : ActualRegionalMeshFacet hX D,finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i)

theorem actualRegional_free_vertex_angle_closure (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX)
    (q : Pt) (hq : q∈actualRegionalFreeVertexFinset hX D) :
    (∑i : ActualRegionalMeshFacet hX D,finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i))=
      2*Real.pi := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  have Hsum : (∑i : ActualOriginalMeshFacet (o:=o) hX,finiteMeshIncidentAngle q (T i))=
      ∑i : ActualRegionalMeshFacet hX D,finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i) := by
    let I := (Finset.univ : Finset (ActualOriginalMeshFacet (o:=o) hX)).filter
      (fun i=>(actualAuxDualGraph hX).connectedComponentMk i=D)
    have Hsub : (∑i∈I,finiteMeshIncidentAngle q (T i))=
        ∑i : ActualRegionalMeshFacet hX D,finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i) :=
      Finset.sum_subtype (F:=actualRegionalMeshFacet_fintype hX D) I
        (fun i=>by simp only [I,Finset.mem_filter,Finset.mem_univ,true_and])
        (fun i=>finiteMeshIncidentAngle q (T i))
    have Hall : (∑i∈I,finiteMeshIncidentAngle q (T i))=
        ∑i : ActualOriginalMeshFacet (o:=o) hX,finiteMeshIncidentAngle q (T i) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hn
      have hnD : (actualAuxDualGraph hX).connectedComponentMk i≠D := by
        simpa only [I,Finset.mem_filter,Finset.mem_univ,true_and] using hn
      have hni : q∉finiteMeshTripleVertices (T i) := by
        intro hqi
        apply hnD
        have hkey : finiteMeshTripleVertices (T i)=i.val := actualRegionalMesh_global_vertices hX i
        exact actualRegionalMesh_free_vertex_facet_component hX D q hq i (by rw [←hkey];exact hqi)
      simp only [finiteMeshIncidentAngle,if_neg hni]
    exact Hall.symm.trans Hsub
  have hqV := actualRegionalMesh_free_vertices_subset hX D hq
  exact Hsum.symm.trans (finiteProperMesh_actual_angle_closure T
    (actualMeshFacetTriple_proper C)
    (fun i j hij=>by simpa only [finiteMeshTripleVertices,actualFacetVertices] using actualMeshFacetTriple_distinct C i j hij)
    (actualMeshFacetTriple_conforming C) (actualMeshFacetTriple_sphere_cover C) q
    ((finiteMesh_vertexFinset_mem T q).mp hqV))

theorem actualRegional_free_corner_bank (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    (∑q∈(finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX))).filter
      (fun q=>q∉Subtype.val '' actualSphericalTrace X o),
      ∑i : ActualRegionalMeshFacet hX D,finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i))=
      ((actualRegionalFreeVertexFinset hX D).card:ℝ)*(2*Real.pi) := by
  classical
  let V := finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX))
  let W := V.filter (fun q=>q∉Subtype.val '' actualSphericalTrace X o)
  let U := actualRegionalFreeVertexFinset hX D
  let g := fun q=>∑i : ActualRegionalMeshFacet hX D,
    finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i)
  have hsub : U⊆W := by
    intro q hq
    exact (Finset.mem_filter.mp hq).1
  have Hsub : (∑q∈U,g q)=∑q∈W,g q := by
    apply Finset.sum_subset hsub
    intro q hq hn
    apply Finset.sum_eq_zero
    intro i _
    have hni : q∉finiteMeshTripleVertices (actualRegionalMeshTriple hX D i) := by
      intro hqi
      apply hn
      exact Finset.mem_filter.mpr ⟨hq,i.val,
        by simpa only [actualRegionalMeshTriple,actualRegionalMesh_global_vertices] using hqi,i.property⟩
    simp only [finiteMeshIncidentAngle,if_neg hni]
  calc
    _=∑q∈U,g q := Hsub.symm
    _=∑q∈U,(2*Real.pi) := Finset.sum_congr rfl
      (fun q hq=>actualRegional_free_vertex_angle_closure hX D q hq)
    _=_ := by simp [U]

theorem actualRegional_all_corner_bank (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    (∑i : ActualRegionalMeshFacet hX D,
      ∑q∈finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)),
        finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i))=
      actualRegionalTraceCornerBank hX D+
        ((actualRegionalFreeVertexFinset hX D).card:ℝ)*(2*Real.pi) := by
  classical
  rw [Finset.sum_comm]
  have H := Finset.sum_filter_add_sum_filter_not
    (finiteMeshVertexFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)))
    (fun q=>q∈Subtype.val '' actualSphericalTrace X o)
    (fun q=>∑i : ActualRegionalMeshFacet hX D,finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i))
  rw [actualRegional_free_corner_bank hX D] at H
  exact H.symm

theorem actualRegional_area_corner_decomposition (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (D : ActualAuxDualComponent (o:=o) hX) :
    solidAngle.real (actualAuxFreeCell hX D)=actualRegionalTraceCornerBank hX D+
      ((actualRegionalFreeVertexFinset hX D).card:ℝ)*(2*Real.pi)-
      (Fintype.card (ActualRegionalMeshFacet hX D):ℝ)*Real.pi := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  have Harea := actualRegional_real_inter_freeCell hX D Set.univ MeasurableSet.univ
  simp only [Set.univ_inter] at Harea
  have Hfacet (i : ActualRegionalMeshFacet hX D) :
      solidAngle.real (sphericalMinorTriangle (actualRegionalMeshTriple hX D i).1
        (actualRegionalMeshTriple hX D i).2.1 (actualRegionalMeshTriple hX D i).2.2)=
      (∑q∈finiteMeshVertexFinset T,finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i))-Real.pi := by
    change solidAngle.real (sphericalMinorTriangle (T i.val).1 (T i.val).2.1 (T i.val).2.2)=
      (∑q∈finiteMeshVertexFinset T,finiteMeshIncidentAngle q (T i.val))-Real.pi
    rw [finiteMesh_sum_facet_incident_angles T i.val (actualMeshFacetTriple_proper C i.val)]
    exact actual_proper_triangle_intrinsic_girard (actualMeshFacetTriple_proper C i.val)
  calc
    _=∑i : ActualRegionalMeshFacet hX D,
      ((∑q∈finiteMeshVertexFinset T,finiteMeshIncidentAngle q (actualRegionalMeshTriple hX D i))-Real.pi) :=
      Harea.trans (Finset.sum_congr rfl (fun i _=>Hfacet i))
    _=_ := by
      rw [Finset.sum_sub_distrib,actualRegional_all_corner_bank hX D]
      simp

#print axioms actualRegional_free_vertex_angle_closure
#print axioms actualRegional_free_corner_bank
#print axioms actualRegional_all_corner_bank
#print axioms actualRegional_area_corner_decomposition
end
end Erdos1084.PaperBCompletion
