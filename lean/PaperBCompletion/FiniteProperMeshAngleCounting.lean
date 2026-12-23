import PaperBCompletion.FiniteProperMeshAngles

/-! Actual area and angle double counts in a finite proper conforming
spherical cover. No Euler identity or edge-incidence count is assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def finiteMeshVertexFinset {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) : Finset Pt := by
  classical
  exact Finset.univ.biUnion (fun i=>{(T i).1,(T i).2.1,(T i).2.2})

theorem finiteMesh_vertexFinset_mem {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) (u : Pt) :
    u∈finiteMeshVertexFinset T ↔ ∃i,u∈finiteMeshTripleVertices (T i) := by
  classical
  simp [finiteMeshVertexFinset,finiteMeshTripleVertices]

theorem finiteMesh_sum_facet_incident_angles {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt) (i : ι)
    (hi : ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2) :
    (∑u∈finiteMeshVertexFinset T,finiteMeshIncidentAngle u (T i))=
      actualTriangleAngle (T i).1 (T i).2.1 (T i).2.2+
      actualTriangleAngle (T i).2.1 (T i).1 (T i).2.2+
      actualTriangleAngle (T i).2.2 (T i).1 (T i).2.1 := by
  classical
  let a := (T i).1
  let b := (T i).2.1
  let c := (T i).2.2
  have hproper : ActualProperConeTriangle a b c := hi
  obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct a b c hproper.independent
  have hsub : ({a,b,c}:Finset Pt)⊆finiteMeshVertexFinset T := by
    intro u hu
    apply (finiteMesh_vertexFinset_mem T u).mpr
    exact ⟨i,by simpa only [finiteMeshTripleVertices,Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] using hu⟩
  have H : (∑u∈({a,b,c}:Finset Pt),finiteMeshIncidentAngle u (T i))=
      ∑u∈finiteMeshVertexFinset T,finiteMeshIncidentAngle u (T i) := by
    apply Finset.sum_subset hsub
    intro u hu hn
    have hn' : u∉finiteMeshTripleVertices (T i) := by
      simpa only [finiteMeshTripleVertices,Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] using hn
    simp only [finiteMeshIncidentAngle,if_neg hn']
  rw [←H]
  change (∑u∈({a,b,c}:Finset Pt),finiteMeshIncidentAngle u (a,b,c))=_
  simp [finiteMeshIncidentAngle,finiteMeshFacetAngle,finiteMeshTripleVertices,
    hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,add_assoc]
  rfl

theorem finiteProperMesh_actual_total_area {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hdistinct : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ) :
    (∑i,solidAngle.real (sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2))=4*Real.pi := by
  have H := finiteMesh_real_area_iUnion
    (fun i=>sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)
    (fun i=>(actual_proper_triangle_isClosed (hT i)).measurableSet)
    (fun i j hij=>finiteMesh_distinct_triangle_inter_null _ _ _ _ _ _ (hT i) (hT j)
      (hdistinct i j hij) (hconf i j))
  rw [hcover,solidAngle_real_univ] at H
  exact H.symm

theorem finiteProperMesh_vertex_facet_count {ι : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hdistinct : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ) :
    (2:ℝ)*(finiteMeshVertexFinset T).card=(Fintype.card ι:ℝ)+4 := by
  classical
  have Hangles : (∑i,∑u∈finiteMeshVertexFinset T,finiteMeshIncidentAngle u (T i))=
      ((finiteMeshVertexFinset T).card:ℝ)*(2*Real.pi) := by
    rw [Finset.sum_comm]
    calc
      _=∑u∈finiteMeshVertexFinset T,(2*Real.pi) := by
        apply Finset.sum_congr rfl
        intro u hu
        exact finiteProperMesh_actual_angle_closure T hT hdistinct hconf hcover u
          ((finiteMesh_vertexFinset_mem T u).mp hu)
      _=_ := by simp
  have Hfacet (i : ι) : (∑u∈finiteMeshVertexFinset T,finiteMeshIncidentAngle u (T i))=
      solidAngle.real (sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)+Real.pi := by
    rw [finiteMesh_sum_facet_incident_angles T i (hT i),actual_proper_triangle_intrinsic_girard (hT i)]
    ring
  have Htotal := finiteProperMesh_actual_total_area T hT hdistinct hconf hcover
  have H : ((finiteMeshVertexFinset T).card:ℝ)*(2*Real.pi)=
      4*Real.pi+(Fintype.card ι:ℝ)*Real.pi := by
    calc
      _=∑i,∑u∈finiteMeshVertexFinset T,finiteMeshIncidentAngle u (T i) := Hangles.symm
      _=∑i,(solidAngle.real (sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)+Real.pi) :=
        Finset.sum_congr rfl (fun i _=>Hfacet i)
      _=_ := by rw [Finset.sum_add_distrib,Htotal];simp
  nlinarith only [H,Real.pi_pos]

#print axioms finiteMesh_vertexFinset_mem
#print axioms finiteMesh_sum_facet_incident_angles
#print axioms finiteProperMesh_actual_total_area
#print axioms finiteProperMesh_vertex_facet_count
end
end Erdos1084.PaperBCompletion
