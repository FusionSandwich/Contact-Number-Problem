import PaperBCompletion.FiniteProperMeshPrimalConnectedCore
import PaperBCompletion.FiniteProperMeshEdgeCounting
import PaperBCompletion.FiniteProperMeshAngleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Actual mesh primal graph connectivity, plus the exact edge API used
for vertex coefficient propagation. No graph connectedness is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

abbrev FiniteMeshPrimalVertex {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) :=
  {u : Pt // u∈finiteMeshVertexFinset T}

instance finiteMeshPrimalVertex_finite {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) :
    Finite (FiniteMeshPrimalVertex T) := by
  classical
  infer_instance

def finiteMeshPrimalGraph {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) :
    SimpleGraph (FiniteMeshPrimalVertex T) where
  Adj u v := u≠v ∧ ∃i,(u:Pt)∈finiteMeshTripleVertices (T i) ∧ (v:Pt)∈finiteMeshTripleVertices (T i)
  symm := by
    constructor
    rintro u v ⟨hne,i,hu,hv⟩
    exact ⟨Ne.symm hne,i,hv,hu⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def finiteMeshPrimalVertexOfFacet {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt)
    (i : ι) (u : Pt) (hu : u∈finiteMeshTripleVertices (T i)) : FiniteMeshPrimalVertex T :=
  ⟨u,(finiteMesh_vertexFinset_mem T u).mpr ⟨i,hu⟩⟩

def finiteMeshPrimalFacetAnchor {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) (i : ι) :
    FiniteMeshPrimalVertex T := finiteMeshPrimalVertexOfFacet T i (T i).1 (by simp [finiteMeshTripleVertices])

theorem finiteMeshPrimalFacetAnchor_mem {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt) (i : ι) :
    (finiteMeshPrimalFacetAnchor T i:Pt)∈finiteMeshTripleVertices (T i) := by
  simp [finiteMeshPrimalFacetAnchor,finiteMeshPrimalVertexOfFacet,finiteMeshTripleVertices]

theorem finiteMeshPrimalGraph_adj_iff_edge {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt)
    (u v : FiniteMeshPrimalVertex T) :
    (finiteMeshPrimalGraph T).Adj u v ↔ (u:Pt)≠(v:Pt) ∧
      ({(u:Pt),(v:Pt)}:Finset Pt)∈finiteMeshEdgeFinset T := by
  classical
  constructor
  · rintro ⟨hne,i,hu,hv⟩
    have huv : (u:Pt)≠(v:Pt) := by intro he;exact hne (Subtype.ext he)
    exact ⟨huv,(finiteMesh_edgeFinset_mem T _).mpr ⟨i,
      (finiteMesh_pair_mem_facet_edges (T i) (u:Pt) (v:Pt) huv).mpr ⟨hu,hv⟩⟩⟩
  · rintro ⟨hne,he⟩
    obtain ⟨i,hi⟩ := (finiteMesh_edgeFinset_mem T _).mp he
    obtain ⟨hu,hv⟩ := (finiteMesh_pair_mem_facet_edges (T i) (u:Pt) (v:Pt) hne).mp hi
    exact ⟨by intro he;exact hne (congrArg Subtype.val he),i,hu,hv⟩

theorem finiteMeshPrimal_same_facet_reachable {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt)
    (u v : FiniteMeshPrimalVertex T) (i : ι)
    (hu : (u:Pt)∈finiteMeshTripleVertices (T i)) (hv : (v:Pt)∈finiteMeshTripleVertices (T i)) :
    (finiteMeshPrimalGraph T).Reachable u v := by
  by_cases he : u=v
  · subst v
    exact SimpleGraph.Reachable.refl _
  · have H : (finiteMeshPrimalGraph T).Adj u v := ⟨he,i,hu,hv⟩
    exact H.reachable

/-- Connectivity is derived from the actual closed facet cover of S^2,
with literal shared vertices at every overlap. -/
theorem finiteProperMesh_primal_connected {ι : Type*} [Fintype ι] (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ) :
    (finiteMeshPrimalGraph T).Connected := by
  have H (i j : ι) (hij : Relation.EqvGen (finiteMeshFacetVertexMeet T) i j) :
      (finiteMeshPrimalGraph T).Reachable (finiteMeshPrimalFacetAnchor T i) (finiteMeshPrimalFacetAnchor T j) := by
    induction hij with
    | rel i j h=>
      obtain ⟨w,hwi,hwj⟩ := h
      let W := finiteMeshPrimalVertexOfFacet T i w hwi
      exact (finiteMeshPrimal_same_facet_reachable T _ W i (finiteMeshPrimalFacetAnchor_mem T i) hwi).trans
        (finiteMeshPrimal_same_facet_reachable T W _ j hwj (finiteMeshPrimalFacetAnchor_mem T j))
    | refl i=>exact SimpleGraph.Reachable.refl _
    | symm i j _ ih=>exact ih.symm
    | trans i j k _ _ ih1 ih2=>exact ih1.trans ih2
  have hpre : (finiteMeshPrimalGraph T).Preconnected := by
    intro u v
    obtain ⟨i,hui⟩ := (finiteMesh_vertexFinset_mem T (u:Pt)).mp u.property
    obtain ⟨j,hvj⟩ := (finiteMesh_vertexFinset_mem T (v:Pt)).mp v.property
    exact (finiteMeshPrimal_same_facet_reachable T u _ i hui (finiteMeshPrimalFacetAnchor_mem T i)).trans
      ((H i j (finiteMesh_facet_nerve_connected T hT hd hc hcover i j)).trans
        (finiteMeshPrimal_same_facet_reachable T _ v j (finiteMeshPrimalFacetAnchor_mem T j) hvj))
  letI : Nonempty (FiniteMeshPrimalVertex T) := by
    obtain ⟨i⟩ := finiteMesh_index_nonempty T hcover
    exact ⟨finiteMeshPrimalFacetAnchor T i⟩
  exact ⟨hpre⟩

/-- Equalities on every actual graph edge propagate to all actual vertices. -/
theorem finiteProperMesh_primal_invariant_constant {ι A : Type*} [Fintype ι]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (f : FiniteMeshPrimalVertex T → A)
    (hE : ∀u v,(finiteMeshPrimalGraph T).Adj u v → f u=f v) : ∀u v,f u=f v := by
  intro u v
  obtain ⟨p⟩ := (finiteProperMesh_primal_connected T hT hd hc hcover) u v
  induction p with
  | nil=>rfl
  | @cons x y z hxy p ih=>exact (hE x y hxy).trans ih

/-- An ACTUAL zero anchor is necessary; connectivity alone leaves constants. -/
theorem finiteProperMesh_primal_invariant_zero {ι A : Type*} [Fintype ι] [Zero A]
    (T : ι → Pt×Pt×Pt)
    (hT : ∀i,ActualProperConeTriangle (T i).1 (T i).2.1 (T i).2.2)
    (hd : ∀i j,i≠j → finiteMeshTripleVertices (T i)≠finiteMeshTripleVertices (T j))
    (hc : ∀i j,ConeTrianglesConforming (T i).1 (T i).2.1 (T i).2.2
      (T j).1 (T j).2.1 (T j).2.2)
    (hcover : (⋃i,sphericalMinorTriangle (T i).1 (T i).2.1 (T i).2.2)=univ)
    (f : FiniteMeshPrimalVertex T → A)
    (hE : ∀u v,(finiteMeshPrimalGraph T).Adj u v → f u=f v)
    (a : FiniteMeshPrimalVertex T) (ha : f a=0) : ∀u,f u=0 := by
  intro u
  exact (finiteProperMesh_primal_invariant_constant T hT hd hc hcover f hE u a).trans ha

#print axioms finiteMeshPrimalGraph_adj_iff_edge
#print axioms finiteProperMesh_primal_connected
#print axioms finiteProperMesh_primal_invariant_constant
#print axioms finiteProperMesh_primal_invariant_zero
end
end Erdos1084.PaperBCompletion
