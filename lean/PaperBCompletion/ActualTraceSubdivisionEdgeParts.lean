import PaperBCompletion.ActualTraceSubdivisionOriginalEdges

/-! The FULL trace mesh-edge set is the disjoint union of the subedge sets
of the ORIGINAL unordered short edges. Midpoints cannot be hanging original
vertices. Canonical original darts identify reversals, preserving factor one.
No subdivision or edge-ownership premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

def actualTraceMeshEdges {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) : Finset (Finset Pt) :=
  (actualSubdivisionMeshEdges (o:=o) hX).filter (fun e=>¬actualMeshAuxEdge X o e)

theorem actualSubdivisionEdge_strict_not_original {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (S : Set Pt) (hS : S∈(actualOriginalPlaneMesh (o:=o) hX).facets)
    (a b : Pt) (ha : a∈S) (hb : b∈S) (hab : a≠b) (p : UnitDirections)
    (A B : ℝ) (hA : 0<A) (hB : 0<B) (hp : (p:Pt)=A • a+B • b)
    (u : ContactStarVertex X o) : (p:Pt)≠contactStarRay u := by
  intro he
  obtain ⟨T,hT,huT⟩ := actualOriginalVertex_constructedMesh_vertex hX u
  have hpT : (p:Pt)∈T := by rw [he];exact huT
  exact meshStrictEdge_no_vertex _ S T hS hT a b (p:Pt) ha hb hab hpT A B hA hB hp

theorem actualSubdivisionEdge_subarc_endpoints {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (S : Set Pt) (hS : S∈(actualOriginalPlaneMesh (o:=o) hX).facets)
    (a b : Pt) (ha : a∈S) (hb : b∈S) (d : ActualStarDart X o)
    (H : sphericalMinorArc a b⊆sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd)) :
    a∈contactShortArc d.fst d.snd ∧ b∈contactShortArc d.fst d.snd := by
  have hna := meshFacetVertex_norm _ S hS a ha
  have hnb := meshFacetVertex_norm _ S hS b hb
  let au : UnitDirections := ⟨a,by simpa only [Metric.mem_sphere,dist_zero_right] using hna⟩
  let bu : UnitDirections := ⟨b,by simpa only [Metric.mem_sphere,dist_zero_right] using hnb⟩
  have hAu : au∈sphericalMinorArc a b :=
    ⟨1,0,by norm_num,le_rfl,by norm_num,by
      simp only [one_smul,zero_smul,add_zero];exact (properSplit_rayPoint_unit a hna).symm⟩
  have hBu : bu∈sphericalMinorArc a b :=
    ⟨0,1,le_rfl,by norm_num,by norm_num,by
      simp only [one_smul,zero_smul,zero_add];exact (properSplit_rayPoint_unit b hnb).symm⟩
  exact ⟨H hAu,H hBu⟩

theorem actualTraceMeshEdges_parts {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    actualTraceMeshEdges (o:=o) hX=Finset.univ.biUnion
      (fun e : ActualSubdivisionOriginalEdge X o=>actualArcMeshEdges hX (actualSubdivisionOriginalDart e)) := by
  ext e
  constructor
  · intro he
    obtain ⟨heMesh,heNotAux⟩ := Finset.mem_filter.mp he
    obtain ⟨S,hS,a,b,ha,hb,hab,heq⟩ := (actualSubdivisionMeshEdges_mem_iff (o:=o) hX e).mp heMesh
    obtain ⟨p,hp,A,B,hA,hB,hrep⟩ := meshEdge_midpoint_strict _ S hS a b ha hb
    have hmidTrace : p∈actualSphericalTrace X o := by
      have hnmid : ¬actualAuxMidpointFree X o a b := by
        intro H
        apply heNotAux
        rw [heq]
        exact (actualMeshAuxEdge_pair X o a b hab).mpr H
      have himage : rayPoint (a+b)∈Subtype.val '' actualSphericalTrace X o := by
        by_contra hn;exact hnmid hn
      obtain ⟨q,hq,hqp⟩ := himage
      have heqp : q=p := Subtype.ext (hqp.trans hp.symm)
      exact heqp ▸ hq
    have hNoOriginal := actualSubdivisionEdge_strict_not_original hX S hS a b ha hb hab p A B hA hB hrep
    rcases hmidTrace with hvertex|harc
    · obtain ⟨u,hu⟩ := hvertex
      exact (hNoOriginal u (congrArg Subtype.val hu).symm).elim
    · obtain ⟨d,hd⟩ := Set.mem_iUnion.mp harc
      obtain ⟨c,hc⟩ := actualSubdivisionOriginalDart_covers d
      have hArcEq : contactShortArc (actualSubdivisionOriginalDart c).fst
          (actualSubdivisionOriginalDart c).snd=contactShortArc d.fst d.snd := by
        rcases hc with ⟨h0,h1⟩|⟨h0,h1⟩
        · rw [h0,h1]
        · rw [h0,h1,actualTraceSubdivision_arc_comm]
      have H := actualOriginalArc_mesh_edge_full hX d S hS a b ha hb p A B hA hB hrep hd
      obtain ⟨haArc,hbArc⟩ := actualSubdivisionEdge_subarc_endpoints hX S hS a b ha hb d H
      apply Finset.mem_biUnion.mpr
      refine ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨heMesh,?_⟩⟩
      intro q hq
      rw [heq] at hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rw [hArcEq]
      rcases hq with rfl|rfl
      · exact haArc
      · exact hbArc
  · intro he
    obtain ⟨c,_,he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨heMesh,hArc⟩ := Finset.mem_filter.mp he
    obtain ⟨S,hS,a,b,ha,hb,hab,heq⟩ := (actualSubdivisionMeshEdges_mem_iff (o:=o) hX e).mp heMesh
    have haArc := hArc a (by rw [heq];simp)
    have hbArc := hArc b (by rw [heq];simp)
    have H := actualSubdivisionOriginalArc_subarc hX (actualSubdivisionOriginalDart c) a b
      (meshFacetVertex_norm _ S hS a ha) (meshFacetVertex_norm _ S hS b hb) haArc hbArc
    obtain ⟨p,hp,A,B,hA,hB,hrep⟩ := meshEdge_midpoint_strict _ S hS a b ha hb
    have hpArc : p∈sphericalMinorArc a b := meshUnit_mem_minorArc p a b A B hA.le hB.le hrep
    have hpTrace : p∈actualSphericalTrace X o := Or.inr (Set.mem_iUnion.mpr ⟨actualSubdivisionOriginalDart c,H hpArc⟩)
    refine Finset.mem_filter.mpr ⟨heMesh,?_⟩
    intro haux
    rw [heq] at haux
    have hnmid := (actualMeshAuxEdge_pair X o a b hab).mp haux
    exact hnmid ⟨p,hpTrace,hp⟩

theorem actualSubdivisionEdgeParts_disjoint {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (e f : ActualSubdivisionOriginalEdge X o) (hef : e≠f) :
    Disjoint (actualArcMeshEdges hX (actualSubdivisionOriginalDart e))
      (actualArcMeshEdges hX (actualSubdivisionOriginalDart f)) := by
  apply Finset.disjoint_left.mpr
  intro k hkE hkF
  obtain ⟨hkMesh,hE⟩ := Finset.mem_filter.mp hkE
  obtain ⟨_,hF⟩ := Finset.mem_filter.mp hkF
  obtain ⟨S,hS,a,b,ha,hb,hab,heq⟩ := (actualSubdivisionMeshEdges_mem_iff (o:=o) hX k).mp hkMesh
  obtain ⟨p,hp,A,B,hA,hB,hrep⟩ := meshEdge_midpoint_strict _ S hS a b ha hb
  have hpAB : p∈sphericalMinorArc a b := meshUnit_mem_minorArc p a b A B hA.le hB.le hrep
  have hArcE := actualSubdivisionOriginalArc_subarc hX (actualSubdivisionOriginalDart e) a b
    (meshFacetVertex_norm _ S hS a ha) (meshFacetVertex_norm _ S hS b hb)
    (hE a (by rw [heq];simp)) (hE b (by rw [heq];simp)) hpAB
  have hArcF := actualSubdivisionOriginalArc_subarc hX (actualSubdivisionOriginalDart f) a b
    (meshFacetVertex_norm _ S hS a ha) (meshFacetVertex_norm _ S hS b hb)
    (hF a (by rw [heq];simp)) (hF b (by rw [heq];simp)) hpAB
  have hNoOriginal := actualSubdivisionEdge_strict_not_original hX S hS a b ha hb hab p A B hA hB hrep
  have H := actualTraceSubdivision_strict_arc_unique hX (actualSubdivisionOriginalDart e)
    (actualSubdivisionOriginalDart f) (p:Pt) hArcE hArcF (hNoOriginal _) (hNoOriginal _)
  have hfe : f=e := actualSubdivisionOriginalDart_unique f e H
  exact hef hfe.symm

theorem actualTraceMeshEdges_card {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    (actualTraceMeshEdges (o:=o) hX).card=
      ∑e : ActualSubdivisionOriginalEdge X o,(actualArcMeshEdges hX (actualSubdivisionOriginalDart e)).card := by
  rw [actualTraceMeshEdges_parts,Finset.card_biUnion]
  intro e _ f _ hef
  exact actualSubdivisionEdgeParts_disjoint hX e f hef

#print axioms actualTraceMeshEdges_parts
#print axioms actualSubdivisionEdgeParts_disjoint
#print axioms actualTraceMeshEdges_card
end
end Erdos1084.PaperBCompletion
