import PaperBCompletion.ActualMeshAuxDual
import PaperBCompletion.FiniteProperMeshEdgeCountingCore

/-! Exact unordered-edge compatibility for the actual auxiliary dual graph.
Excluded edges have BOTH actual endpoints in the original trace. This is the
concrete boundary fact used by finite auxiliary-star independence arguments. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def actualMeshAuxEdge (X : Finset Pt) (o : Pt) (e : Finset Pt) : Prop :=
  rayPoint (∑v∈e,v)∉Subtype.val '' actualSphericalTrace X o

theorem actualMeshAuxEdge_pair (X : Finset Pt) (o : Pt) (a b : Pt) (hab : a≠b) :
    actualMeshAuxEdge X o {a,b} ↔ actualAuxMidpointFree X o a b := by
  classical
  simp [actualMeshAuxEdge,actualAuxMidpointFree,hab]

theorem actualNonAuxPair_endpoints_trace {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (S : Set Pt) (hS : S∈(actualOriginalPlaneMesh (o:=o) hX).facets)
    (a b : Pt) (ha : a∈S) (hb : b∈S) (hab : a≠b) (hn : ¬actualAuxMidpointFree X o a b) :
    a∈Subtype.val '' actualSphericalTrace X o ∧ b∈Subtype.val '' actualSphericalTrace X o := by
  classical
  constructor
  · by_contra hfree
    exact hn (actualAuxMidpointFree_of_free_endpoint hX S hS a b ha hb hab hfree)
  · by_contra hfree
    have H := actualAuxMidpointFree_of_free_endpoint hX S hS b a hb ha hab.symm hfree
    exact hn (by simpa only [actualAuxMidpointFree,add_comm] using H)

theorem actualMeshAuxEdge_excluded_endpoints {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (e : Finset Pt)
    (he : e∈finiteMeshEdgeFinset (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)))
    (hn : ¬actualMeshAuxEdge X o e) : ∀q∈e,q∈Subtype.val '' actualSphericalTrace X o := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  obtain ⟨a,b,hab,heq,i,hai,hbi⟩ := finiteMesh_edge_endpoints (actualMeshFacetTriple C)
    (actualMeshFacetTriple_proper C) e he
  have hkey := (actualFacetRepresentative_spec i.val (C.proper i.val i.property)).2
  have ha : a∈i.val := by rw [←hkey];exact hai
  have hb : b∈i.val := by rw [←hkey];exact hbi
  have hnp : ¬actualAuxMidpointFree X o a b := by
    rw [heq] at hn
    exact fun H=>hn ((actualMeshAuxEdge_pair X o a b hab).mpr H)
  obtain ⟨haT,hbT⟩ := actualNonAuxPair_endpoints_trace hX i.val i.property a b ha hb hab hnp
  intro q hq
  rw [heq] at hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl
  · exact haT
  · exact hbT

theorem actualAuxDual_adj_iff_unordered_edge {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (i j : ActualOriginalMeshFacet (o:=o) hX) :
    (actualAuxDualGraph hX).Adj i j ↔ i≠j ∧ ∃e∈finiteMeshEdgeFinset
      (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX)),actualMeshAuxEdge X o e ∧
        e∈finiteMeshFacetEdges (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i) ∧
        e∈finiteMeshFacetEdges (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) j) := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  have hkey (k : ActualOriginalMeshFacet (o:=o) hX) : finiteMeshTripleVertices (T k)=k.val :=
    (actualFacetRepresentative_spec k.val (C.proper k.val k.property)).2
  constructor
  · rintro ⟨hij,a,b,hab,hai,hbi,haj,hbj,hfree⟩
    have hEi : ({a,b}:Finset Pt)∈finiteMeshFacetEdges (T i) :=
      (finiteMesh_pair_mem_facet_edges (T i) a b hab).mpr ⟨by rw [hkey];exact hai,by rw [hkey];exact hbi⟩
    have hEj : ({a,b}:Finset Pt)∈finiteMeshFacetEdges (T j) :=
      (finiteMesh_pair_mem_facet_edges (T j) a b hab).mpr ⟨by rw [hkey];exact haj,by rw [hkey];exact hbj⟩
    exact ⟨hij,{a,b},(finiteMesh_edgeFinset_mem T _).mpr ⟨i,hEi⟩,
      (actualMeshAuxEdge_pair X o a b hab).mpr hfree,hEi,hEj⟩
  · rintro ⟨hij,e,he,hfree,hEi,hEj⟩
    obtain ⟨a,b,hab,heq,k,hak,hbk⟩ := finiteMesh_edge_endpoints T (actualMeshFacetTriple_proper C) e he
    rw [heq] at hfree hEi hEj
    obtain ⟨hai,hbi⟩ := (finiteMesh_pair_mem_facet_edges (T i) a b hab).mp hEi
    obtain ⟨haj,hbj⟩ := (finiteMesh_pair_mem_facet_edges (T j) a b hab).mp hEj
    exact ⟨hij,a,b,hab,by rw [←hkey];exact hai,by rw [←hkey];exact hbi,
      by rw [←hkey];exact haj,by rw [←hkey];exact hbj,
      (actualMeshAuxEdge_pair X o a b hab).mp hfree⟩

#print axioms actualMeshAuxEdge_excluded_endpoints
#print axioms actualAuxDual_adj_iff_unordered_edge
end
end Erdos1084.PaperBCompletion
