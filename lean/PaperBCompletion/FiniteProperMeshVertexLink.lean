import PaperBCompletion.FiniteProperMeshVertexLinkFinite
import PaperBCompletion.FiniteProperMeshVertexLinkMeets

/-! Genuine finite proper mesh VERTEX-LINK connectivity. No local-link,
angle closure, edge incidence or Euler premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace
noncomputable section

theorem finiteProperMesh_vertex_link_connected {I : Type*} [Fintype I]
    (T : I→Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (_hdistinct : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hconf : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (u : Pt) (hu : ∃i,u∈finiteMeshTripleVertices (T i))
    (i j : FiniteMeshVertexIncident T u) : Relation.EqvGen (finiteMeshVertexLinkRel T u) i j := by
  classical
  have HI (k : I) : ∃c : ℝ,0<c ∧ c<1 ∧ ∀p:UnitDirections,c≤⟪(p:Pt),u⟫ →
      p∈sphericalMinorTriangle (T k).1 (T k).2.1 (T k).2.2 → u∈finiteMeshTripleVertices (T k) := by
    by_cases hk : u∈finiteMeshTripleVertices (T k)
    · exact ⟨1/2,by norm_num,by norm_num,fun _ _ _=>hk⟩
    · obtain ⟨c,hc0,hc1,H⟩ := finiteMesh_nonincident_cap_avoid T hT hconf u hu k hk
      exact ⟨c,hc0,hc1,fun p hp hpk=>False.elim (H p hp hpk)⟩
  choose ci hci0 hci1 hci using HI
  obtain ⟨C,hC0,hC1,hC⟩ := finiteMesh_uniform_threshold (Finset.univ:Finset I) ci (fun k _=>hci1 k)
  have hun := finiteMesh_vertex_norm T hT u hu
  let δ := (1-C)/4
  have hδ0 : 0<δ := div_pos (sub_pos.mpr hC1) (by norm_num)
  have hδhalf : δ≤(1/2:ℝ) := by dsimp [δ];linarith only [hC0]
  have hδC : δ≤1-C := by dsimp [δ];linarith only [hC1]
  let K := meshVertexLinkPatch u hun δ hδhalf
  let F : FiniteMeshVertexIncident T u→Set UnitDirections :=
    fun k=>sphericalMinorTriangle (T k.val).1 (T k.val).2.1 (T k.val).2.2
  have hK : IsPreconnected K := meshVertexLinkPatch_isPreconnected u hun δ hδhalf
  have hclosed : ∀k,IsClosed (F k) := fun k=>actual_proper_triangle_isClosed (hT k.val)
  have hcov : K⊆⋃k,F k := by
    intro p hp
    have hpC : C≤⟪(p:Pt),u⟫ := meshVertexLinkPatch_cap u hun δ C hδhalf hC0.le hC1.le hδC p hp
    have hpAll : p∈⋃k,sphericalMinorTriangle (T k).1 (T k).2.1 (T k).2.2 := by rw [hcover];trivial
    obtain ⟨k,hpk⟩ := Set.mem_iUnion.mp hpAll
    have hk : u∈finiteMeshTripleVertices (T k) := hci k p ((hC k (Finset.mem_univ _)).trans hpC) hpk
    exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩,hpk⟩
  have hmeet : ∀k,(K∩F k).Nonempty := fun k=>
    finiteVertexLink_incident_facet_meets (T k.val) (hT k.val) u hun k.property δ hδ0 hδhalf
  have hoverlap : ∀k l p,p∈K → p∈F k → p∈F l → finiteMeshVertexLinkRel T u k l := by
    intro k l p hp hpk hpl
    exact finiteVertexLink_intersection_other_vertex (T k.val) (T l.val) (hconf k.val l.val)
      u hun k.property l.property p (meshVertexLinkPatch_ne_vertex u hun δ hδhalf p hp) hpk hpl
  exact finiteVertexLink_closed_cover_connected K F (finiteMeshVertexLinkRel T u) hK hclosed hcov hmeet hoverlap i j

#print axioms finiteProperMesh_vertex_link_connected
end
end Erdos1084.PaperBCompletion
