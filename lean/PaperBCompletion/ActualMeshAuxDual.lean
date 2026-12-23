import PaperBCompletion.ActualDartRegionInjectiveTraceSubcomplex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The genuine auxiliary dual graph of the constructed refinement. A shared
literal edge is auxiliary exactly when its actual normalized midpoint is off
the full original trace. The midpoint is proved unit and strict, and the
trace-subcomplex theorem gives the required uniformity along that edge. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

abbrev ActualOriginalMeshFacet {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :=
  ActualMeshFacet (actualOriginalPlaneMesh (o:=o) hX)

def actualAuxMidpointFree (X : Finset Pt) (o : Pt) (a b : Pt) : Prop :=
  rayPoint (a+b)∉Subtype.val '' actualSphericalTrace X o

def actualAuxDualGraph {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    SimpleGraph (ActualOriginalMeshFacet (o:=o) hX) where
  Adj i j := i≠j ∧ ∃a b : Pt,a≠b ∧ a∈i.val ∧ b∈i.val ∧ a∈j.val ∧ b∈j.val ∧ actualAuxMidpointFree X o a b
  symm := by
    constructor
    rintro i j ⟨hij,a,b,hab,hai,hbi,haj,hbj,hfree⟩
    exact ⟨hij.symm,a,b,hab,haj,hbj,hai,hbi,hfree⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev ActualAuxDualComponent {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :=
  (actualAuxDualGraph (o:=o) hX).ConnectedComponent

instance actualAuxDualComponent_finite {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Finite (ActualAuxDualComponent (o:=o) hX) :=
  Finite.of_surjective (actualAuxDualGraph hX).connectedComponentMk Quot.mk_surjective

theorem meshFacetVertex_norm (C : ActualFiniteProperConformingCover) (S : Set Pt)
    (hS : S∈C.facets) (q : Pt) (hq : q∈S) : ‖q‖=1 := by
  have hrep := actualFacetRepresentative_spec S (C.proper S hS)
  rw [←hrep.2] at hq
  rcases hq with hq|hq|hq
  · simpa only [hq] using hrep.1.norm_a
  · simpa only [hq] using hrep.1.norm_b
  · change q=(actualFacetRepresentative S).2.2 at hq
    simpa only [hq] using hrep.1.norm_c

theorem meshFacetVertices_inner_nonneg (C : ActualFiniteProperConformingCover) (S : Set Pt)
    (hS : S∈C.facets) (a b : Pt) (ha : a∈S) (hb : b∈S) : 0≤⟪a,b⟫ := by
  have hrep := (actualFacetRepresentative_spec S (C.proper S hS)).1
  exact properSplit_inner_cone_nonneg _ _ _ a b hrep.inner_ab hrep.inner_ac hrep.inner_bc
    (meshFacet_vertex_mem_cone C S hS a ha) (meshFacet_vertex_mem_cone C S hS b hb)

theorem meshEdge_midpoint_strict (C : ActualFiniteProperConformingCover) (S : Set Pt)
    (hS : S∈C.facets) (a b : Pt) (ha : a∈S) (hb : b∈S) :
    ∃p : UnitDirections,(p:Pt)=rayPoint (a+b) ∧
      ∃A B : ℝ,0<A ∧ 0<B ∧ (p:Pt)=A • a+B • b := by
  have hn : 0<‖a+b‖ := by
    simpa only [one_smul] using plane_two_nonnegative_norm_pos a b
      (meshFacetVertex_norm C S hS a ha) (meshFacetVertex_norm C S hS b hb)
      (meshFacetVertices_inner_nonneg C S hS a b ha hb) 1 1 (by norm_num) (by norm_num) (by norm_num)
  let p : UnitDirections := ⟨rayPoint (a+b),by
    simpa only [Metric.mem_sphere,dist_zero_right] using rayPoint_norm_one _ hn⟩
  refine ⟨p,rfl,‖a+b‖⁻¹,‖a+b‖⁻¹,inv_pos.mpr hn,inv_pos.mpr hn,?_⟩
  change ‖a+b‖⁻¹ • (a+b)=_
  module

theorem actualAuxMidpointFree_of_free_point {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (S : Set Pt) (hS : S∈(actualOriginalPlaneMesh (o:=o) hX).facets)
    (a b : Pt) (ha : a∈S) (hb : b∈S) (hab : a≠b) (q : UnitDirections)
    (hq : q∈sphericalMinorArc a b) (hfree : q∉actualSphericalTrace X o) : actualAuxMidpointFree X o a b := by
  obtain ⟨p,hp,A,B,hA,hB,hrep⟩ := meshEdge_midpoint_strict _ S hS a b ha hb
  have hpFree : p∉actualSphericalTrace X o := by
    intro htrace
    exact hfree (actualTrace_mesh_edge_full hX S hS a b ha hb hab p A B hA hB hrep htrace hq)
  rintro ⟨r,hr,he⟩
  have hrp : r=p := Subtype.ext (he.trans hp.symm)
  exact hpFree (hrp ▸ hr)

theorem actualAuxMidpointFree_of_free_endpoint {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (S : Set Pt) (hS : S∈(actualOriginalPlaneMesh (o:=o) hX).facets)
    (a b : Pt) (ha : a∈S) (hb : b∈S) (hab : a≠b)
    (hfree : a∉Subtype.val '' actualSphericalTrace X o) : actualAuxMidpointFree X o a b := by
  let p : UnitDirections := ⟨a,by simpa only [Metric.mem_sphere,dist_zero_right] using meshFacetVertex_norm _ S hS a ha⟩
  apply actualAuxMidpointFree_of_free_point hX S hS a b ha hb hab p
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by
      simp only [one_smul,zero_smul,add_zero]
      exact (properSplit_rayPoint_unit a (meshFacetVertex_norm _ S hS a ha)).symm⟩
  · intro hp
    exact hfree ⟨p,hp,rfl⟩

theorem actualAuxDual_adj_of_free_edge_point {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (i j : ActualOriginalMeshFacet (o:=o) hX) (hij : i≠j) (a b : Pt) (hab : a≠b)
    (hai : a∈i.val) (hbi : b∈i.val) (haj : a∈j.val) (hbj : b∈j.val)
    (q : UnitDirections) (hq : q∈sphericalMinorArc a b) (hfree : q∉actualSphericalTrace X o) :
    (actualAuxDualGraph hX).Adj i j :=
  ⟨hij,a,b,hab,hai,hbi,haj,hbj,actualAuxMidpointFree_of_free_point hX i.val i.property a b hai hbi hab q hq hfree⟩

#print axioms meshEdge_midpoint_strict
#print axioms actualAuxMidpointFree_of_free_point
#print axioms actualAuxDual_adj_of_free_edge_point
end
end Erdos1084.PaperBCompletion
