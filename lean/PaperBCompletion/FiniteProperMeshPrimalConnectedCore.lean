import PaperBCompletion.FiniteProperMeshCommonFace
import PaperBCompletion.FiniteProperMeshVertexLinkFinite
import Mathlib.Analysis.Normed.Module.Connected

/-! Actual finite facet-nerve connectivity on the whole unit sphere.
Every overlap is converted to a literal shared original mesh vertex. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def finiteMeshFacetVertexMeet {ι : Type*} (T : ι → Pt×Pt×Pt) (i j : ι) : Prop :=
  ∃u : Pt,u∈finiteMeshTripleVertices (T i) ∧ u∈finiteMeshTripleVertices (T j)

theorem finiteMesh_unitDirections_preconnected : IsPreconnected (univ:Set UnitDirections) := by
  have hr : (1:Cardinal)<Module.rank ℝ Pt := by
    rw [←Module.finrank_eq_rank]
    norm_num [finrank_euclideanSpace_fin]
  letI : ConnectedSpace UnitDirections := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hr (0:Pt) (by norm_num : (0:ℝ)≤1))
  exact isPreconnected_univ

theorem finiteMesh_facet_vertex_meet_of_overlap {ι : Type*} (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (i j : ι) (p : UnitDirections)
    (hpi : p∈sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hpj : p∈sphericalMinorTriangle (T j).1 (T j).2.1 (T j).2.2) :
    finiteMeshFacetVertexMeet T i j := by
  by_cases hij : i=j
  · subst j
    exact ⟨(T i).1,by simp [finiteMeshTripleVertices],by simp [finiteMeshTripleVertices]⟩
  have H := finiteProperMesh_distinct_common_point _ _ _ _ _ _ (hT i) (hT j)
    (hd i j hij) (hc i j) p hpi hpj
  rcases H with ⟨u,hui,huj,he⟩|⟨u,v,huv,hui,huj,hvi,hvj,hp⟩
  · exact ⟨u,hui,huj⟩
  · exact ⟨u,hui,huj⟩

theorem finiteMesh_facet_nerve_connected {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ) :
    ∀i j,Relation.EqvGen (finiteMeshFacetVertexMeet T) i j := by
  apply finiteVertexLink_closed_cover_connected (univ:Set UnitDirections)
    (fun i=>sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)
    (finiteMeshFacetVertexMeet T) finiteMesh_unitDirections_preconnected
    (fun i=>actual_proper_triangle_isClosed (hT i))
  · rw [hcover]
  · intro i
    let p : UnitDirections := ⟨(T i).1,by
      simpa only [Metric.mem_sphere,dist_zero_right] using (hT i).norm_a⟩
    refine ⟨p,by trivial,?_⟩
    exact faceSupport_generator_mem _ _ _ _ (Or.inr (Or.inl rfl))
  · intro i j p hp hpi hpj
    exact finiteMesh_facet_vertex_meet_of_overlap T hT hd hc i j p hpi hpj

theorem finiteMesh_index_nonempty {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ) : Nonempty ι := by
  let p : UnitDirections := ⟨quadCoord 1 0 0,by
    simpa only [Metric.mem_sphere,dist_zero_right] using quad_base_norm⟩
  have hp : p∈⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2 := by rw [hcover];trivial
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
  exact ⟨i⟩

#print axioms finiteMesh_unitDirections_preconnected
#print axioms finiteMesh_facet_nerve_connected
#print axioms finiteMesh_index_nonempty
end
end Erdos1084.PaperBCompletion
