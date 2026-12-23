import PaperBCompletion.FiniteProperMeshEdgeHalfCaps
import PaperBCompletion.ActualAuxiliaryTraceCapMain
import PaperBCompletion.ActualTraceSubdivisionEdgeParts
import PaperBCompletion.ActualMeshAuxRegionSurjective
import PaperBCompletion.ActualRegionalMeshData

/-! At a literal mesh subedge of an ORIGINAL arc, the derived two
half-regions have exactly the actual components of the two incident
facets. Both facets and all local placements are constructed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem actual_trace_mesh_edge_half_regions {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (d : ActualStarDart X o) (u v : Pt) (huv : u≠v)
    (hUV : ∃i : ActualOriginalMeshFacet (o:=o) hX,u∈i.val ∧ v∈i.val)
    (huArc : u∈contactShortArc d.fst d.snd) (hvArc : v∈contactShortArc d.fst d.snd) :
    ∃i j : ActualOriginalMeshFacet (o:=o) hX,∃Fp Fn : ActualComplementaryFace X o,∃c0 : ℝ,
      i≠j ∧ 0<c0 ∧ c0<1 ∧
      (∀k : ActualOriginalMeshFacet (o:=o) hX,
        ({u,v}:Finset Pt)∈finiteMeshFacetEdges (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) k) ↔
          k=i ∨ k=j) ∧
      actualComplementaryFaceAuxLabel hX Fp=(actualAuxDualGraph hX).connectedComponentMk i ∧
      actualComplementaryFaceAuxLabel hX Fn=(actualAuxDualGraph hX).connectedComponentMk j ∧
      auxiliaryCapStrictPos (rayPoint (u+v)) (complementaryEdgeNormal hX d) c0⊆Fp.val ∧
      auxiliaryCapStrictNeg (rayPoint (u+v)) (complementaryEdgeNormal hX d) c0⊆Fn.val := by
  classical
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  obtain ⟨k,huk,hvk⟩ := hUV
  have hukT : u∈finiteMeshTripleVertices (T k) := by rw [actualRegionalMesh_global_vertices hX k];exact huk
  have hvkT : v∈finiteMeshTripleVertices (T k) := by rw [actualRegionalMesh_global_vertices hX k];exact hvk
  obtain ⟨p,hpm,A,B,hA,hB,hrep⟩ := meshEdge_midpoint_strict C k.val k.property u v huk hvk
  have hpArc : (p:Pt)∈contactShortArc d.fst d.snd :=
    actualSubdivisionOriginalArc_subarc hX d u v
      (meshFacetVertex_norm C k.val k.property u huk)
      (meshFacetVertex_norm C k.val k.property v hvk) huArc hvArc
      (meshUnit_mem_minorArc p u v A B hA.le hB.le hrep)
  have hpNo := actualSubdivisionEdge_strict_not_original hX k.val k.property u v huk hvk huv p A B hA hB hrep
  let n := complementaryEdgeNormal hX d
  have hn : n≠0 := (complementaryEdgeNormal_spec hX d).1
  let L : Pt →ₗ[ℝ] ℝ := {
    toFun := fun q=>⟪q,n⟫
    map_add' := by intro x y;exact inner_add_left _ _ _
    map_smul' := by intro a q;simp only [real_inner_smul_left,RingHom.id_apply,smul_eq_mul] }
  have hL : L≠0 := by
    intro hz
    have H : ⟪n,n⟫=0 := congrArg (fun M : Pt →ₗ[ℝ] ℝ=>M n) hz
    exact hn (inner_self_eq_zero.mp H)
  have hLu : L u=0 := by
    change ⟪u,n⟫=0
    rw [real_inner_comm]
    let U : UnitDirections := ⟨u,by simpa only [Metric.mem_sphere,dist_zero_right] using
      (meshFacetVertex_norm C k.val k.property u huk)⟩
    exact (complementaryEdgeNormal_spec hX d).2 (show U∈sphericalMinorArc
      (contactStarRay d.fst) (contactStarRay d.snd) from huArc)
  have hLv : L v=0 := by
    change ⟪v,n⟫=0
    rw [real_inner_comm]
    let V : UnitDirections := ⟨v,by simpa only [Metric.mem_sphere,dist_zero_right] using
      (meshFacetVertex_norm C k.val k.property v hvk)⟩
    exact (complementaryEdgeNormal_spec hX d).2 (show V∈sphericalMinorArc
      (contactStarRay d.fst) (contactStarRay d.snd) from hvArc)
  obtain ⟨i,j,cM,hij,hcM0,hcM1,Hpair,Hmesh⟩ := finiteProperMesh_edge_halfcaps T
    (actualMeshFacetTriple_proper C)
    (fun a b hab=>by simpa only [finiteMeshTripleVertices,actualFacetVertices] using actualMeshFacetTriple_distinct C a b hab)
    (actualMeshFacetTriple_conforming C) (actualMeshFacetTriple_sphere_cover C)
    u v huv ⟨k,hukT,hvkT⟩ L hL hLu hLv
  obtain ⟨c0,Fp,Fn,hc00,hc01,_,⟨hpos,hneg⟩,_⟩ :=
    actual_auxiliary_trace_cap_account hX d p hpArc (hpNo _) (hpNo _)
  have Hpair' (a : ActualOriginalMeshFacet (o:=o) hX) :
      ({u,v}:Finset Pt)∈finiteMeshFacetEdges (T a) ↔ a=i ∨ a=j :=
    (finiteMesh_pair_mem_facet_edges (T a) u v huv).trans (Hpair a)
  let c : ℝ := (1+max c0 cM)/2
  have hmax : max c0 cM<1 := max_lt hc01 hcM1
  have hc1 : c<1 := by dsimp only [c];linarith only [hmax]
  have hmaxc : max c0 cM≤c := by dsimp only [c];linarith only [hmax]
  have hc0 : 0<c := hc00.trans_le ((le_max_left _ _).trans hmaxc)
  have hcBase : c0≤c := (le_max_left _ _).trans hmaxc
  have hcMesh : cM≤c := (le_max_right _ _).trans hmaxc
  have hpN : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have hnp : ⟪n,(p:Pt)⟫=0 := (complementaryEdgeNormal_spec hX d).2 hpArc
  have HP : actualComplementaryFaceAuxLabel hX Fp=(actualAuxDualGraph hX).connectedComponentMk i := by
    obtain ⟨q,hq⟩ := auxiliaryCapStrictPos_nonempty p.val n hpN hn hnp c hc0 hc1
    have hqF := hpos ⟨hcBase.trans hq.1,hq.2⟩
    have Hlabel := (actualAuxFreeCell_mem hX _ q).mp (actualComplementaryFaceAuxLabel_contains hX Fp hqF)
    have hqM : cM≤⟪(q:Pt),rayPoint (u+v)⟫ := by rw [←hpm];exact hcMesh.trans hq.1
    have hqI := (Hmesh q hqM).1 hq.2
    exact Hlabel.2.symm.trans (actualAuxPointComponent_eq_of_facet hX q Hlabel.1 i hqI)
  have HN : actualComplementaryFaceAuxLabel hX Fn=(actualAuxDualGraph hX).connectedComponentMk j := by
    obtain ⟨q,hq⟩ := auxiliaryCapStrictNeg_nonempty p.val n hpN hn hnp c hc0 hc1
    have hqF := hneg ⟨hcBase.trans hq.1,hq.2⟩
    have Hlabel := (actualAuxFreeCell_mem hX _ q).mp (actualComplementaryFaceAuxLabel_contains hX Fn hqF)
    have hqM : cM≤⟪(q:Pt),rayPoint (u+v)⟫ := by rw [←hpm];exact hcMesh.trans hq.1
    have hqJ := (Hmesh q hqM).2 hq.2
    exact Hlabel.2.symm.trans (actualAuxPointComponent_eq_of_facet hX q Hlabel.1 j hqJ)
  refine ⟨i,j,Fp,Fn,c0,hij,hc00,hc01,Hpair',HP,HN,?_,?_⟩
  · rw [←hpm];exact hpos
  · rw [←hpm];exact hneg

#print axioms actual_trace_mesh_edge_half_regions
end
end Erdos1084.PaperBCompletion
