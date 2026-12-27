import PaperBCompletion.ActualTraceSubdivisionConsecutive
import PaperBCompletion.ActualTraceSubdivisionFiniteOrder

/-! Exact literal mesh edges along one original minor arc. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000

def actualSubdivisionMeshEdges {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) : Finset (Finset Pt) := by
  let C := actualOriginalPlaneMesh (o:=o) hX
  letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
  exact finiteMeshEdgeFinset (actualMeshFacetTriple C)

theorem actualSubdivisionMeshEdges_mem_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (e : Finset Pt) : e∈actualSubdivisionMeshEdges (o:=o) hX ↔
      ∃S∈(actualOriginalPlaneMesh (o:=o) hX).facets,∃a b : Pt,a∈S ∧ b∈S ∧ a≠b ∧ e={a,b} := by
  let C := actualOriginalPlaneMesh (o:=o) hX
  letI : Fintype (ActualMeshFacet C) := Fintype.ofFinite _
  change e∈finiteMeshEdgeFinset (actualMeshFacetTriple C) ↔ _
  constructor
  · intro he
    obtain ⟨a,b,hab,he,i,ha,hb⟩ := finiteMesh_edge_endpoints (actualMeshFacetTriple C)
      (actualMeshFacetTriple_proper C) e he
    have H := (actualFacetRepresentative_spec i.val (C.proper i.val i.property)).2
    change a∈actualFacetVertices (actualFacetRepresentative i.val) at ha
    change b∈actualFacetVertices (actualFacetRepresentative i.val) at hb
    rw [H] at ha hb
    exact ⟨i.val,i.property,a,b,ha,hb,hab,he⟩
  · rintro ⟨S,hS,a,b,ha,hb,hab,rfl⟩
    apply (finiteMesh_edgeFinset_mem _ _).mpr
    refine ⟨⟨S,hS⟩,(finiteMesh_pair_mem_facet_edges _ a b hab).mpr ?_⟩
    have H := (actualFacetRepresentative_spec S (C.proper S hS)).2
    change a∈actualFacetVertices (actualFacetRepresentative S) ∧ b∈actualFacetVertices (actualFacetRepresentative S)
    rw [H]
    exact ⟨ha,hb⟩

def actualArcMeshEdges {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : Finset (Finset Pt) :=
  (actualSubdivisionMeshEdges (o:=o) hX).filter (fun e=>∀q∈e,q∈contactShortArc d.fst d.snd)

theorem actualArcMeshEdges_mem_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (e : Finset Pt) : e∈actualArcMeshEdges hX d ↔
      ∃s∈actualArcMeshParameters hX d,∃t∈actualArcMeshParameters hX d,
      (s:ℝ)<t ∧ (∀r∈actualArcMeshParameters hX d,¬((s:ℝ)<r ∧ (r:ℝ)<t)) ∧
      e={complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s,
        complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t} := by
  constructor
  · intro he
    obtain ⟨he,hall⟩ := Finset.mem_filter.mp he
    obtain ⟨S,hS,a,b,ha,hb,hab,heq⟩ := (actualSubdivisionMeshEdges_mem_iff (o:=o) hX e).mp he
    have haArc := hall a (by rw [heq];simp)
    have hbArc := hall b (by rw [heq];simp)
    let s := actualOriginalArcParameter hX d a
    let t := actualOriginalArcParameter hX d b
    have hsP := actualOriginalArcParameter_point hX d a haArc
    have htP := actualOriginalArcParameter_point hX d b hbArc
    have hs : s∈actualArcMeshParameters hX d := (actualArcMeshParameters_mem_iff hX d s).mpr (by
      rw [hsP];exact (actualSubdivisionMeshVertices_mem_iff (o:=o) hX a).mpr ⟨S,hS,ha⟩)
    have ht : t∈actualArcMeshParameters hX d := (actualArcMeshParameters_mem_iff hX d t).mpr (by
      rw [htP];exact (actualSubdivisionMeshVertices_mem_iff (o:=o) hX b).mpr ⟨S,hS,hb⟩)
    have hne : (s:ℝ)≠(t:ℝ) := by
      intro H
      have Hp := congrArg (complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd)) (Subtype.ext H)
      rw [hsP,htP] at Hp
      exact hab Hp
    have hps : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) s∈S := by rwa [hsP]
    have hpt : complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd) t∈S := by rwa [htP]
    rcases lt_or_gt_of_ne hne with H|H
    · refine ⟨s,hs,t,ht,H,?_,?_⟩
      · intro r hr hh;exact actualTraceSubdivision_no_parameter_between hX d S hS s t hps hpt r hr hh.1 hh.2
      · rwa [hsP,htP]
    · refine ⟨t,ht,s,hs,H,?_,?_⟩
      · intro r hr hh;exact actualTraceSubdivision_no_parameter_between hX d S hS t s hpt hps r hr hh.1 hh.2
      · rw [hsP,htP,finiteMesh_pair_swap];exact heq
  · rintro ⟨s,hs,t,ht,hst,hgap,rfl⟩
    obtain ⟨S,hS,hps,hpt⟩ := actualTraceSubdivision_consecutive_edge hX d s t hs ht hst hgap
    apply Finset.mem_filter.mpr
    constructor
    · apply (actualSubdivisionMeshEdges_mem_iff (o:=o) hX _).mpr
      refine ⟨S,hS,_,_,hps,hpt,?_,rfl⟩
      intro H
      have H' := complementaryArcPoint_injective _ _ (contactStarRay_norm _) (contactStarRay_norm _)
        d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1) H
      have H'' := congrArg (fun z : ComplementaryArcInterval=>(z:ℝ)) H'
      linarith
    · intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl
      · exact (complementaryArcPoint_range _ _).subset ⟨s,rfl⟩
      · exact (complementaryArcPoint_range _ _).subset ⟨t,rfl⟩

#print axioms actualSubdivisionMeshEdges_mem_iff
#print axioms actualArcMeshEdges_mem_iff
end
end Erdos1084.PaperBCompletion
