import PaperBCompletion.ActualWholeWalkWeights
import PaperBCompletion.ActualRegionalBoundaryIncidence
import PaperBCompletion.ActualRegionAuxCellEquality
import PaperBCompletion.ActualTraceMeshEdgeHalfRegions
import PaperBCompletion.ActualStrictArcSideLabelsMain

/-! Each actual subedge of an original short edge has the SAME two original
dart-side labels. Incidences, not distinct labels, are counted: a bridge
whose two banks belong to the same region contributes twice. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

def actualWholeWalkRegionalEdgeIncidence (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)]
    (F : ActualComplementaryFace X o) (k : Finset Pt) : ℕ :=
  (Finset.univ.filter (fun i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F)=>
    k∈finiteMeshFacetEdges (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i))).card

theorem actualWholeWalk_subedge_incidence (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o)
    (e : ActualSubdivisionOriginalEdge X o) (k : Finset Pt)
    (hk : k∈actualArcMeshEdges hX (actualSubdivisionOriginalDart e)) :
    actualWholeWalkRegionalEdgeIncidence hX F k=actualWholeWalkEdgeWeight hX e F := by
  classical
  let d := actualSubdivisionOriginalDart e
  let C := actualOriginalPlaneMesh (o:=o) hX
  let T := actualMeshFacetTriple C
  let D := actualComplementaryFaceAuxLabel hX F
  obtain ⟨hkMesh,hall⟩ := Finset.mem_filter.mp hk
  obtain ⟨S,hS,u,v,hu,hv,huv,heq⟩ := (actualSubdivisionMeshEdges_mem_iff (o:=o) hX k).mp hkMesh
  have huArc := hall u (by rw [heq];simp)
  have hvArc := hall v (by rw [heq];simp)
  obtain ⟨i,j,Fp,Fn,c0,hij,hc0,hc1,Hpair,HP,HN,hPos,hNeg⟩ :=
    actual_trace_mesh_edge_half_regions hX d u v huv ⟨⟨S,hS⟩,hu,hv⟩ huArc hvArc
  obtain ⟨p,hpm,A,B,hA,hB,hrep⟩ := meshEdge_midpoint_strict C S hS u v hu hv
  have hpArc : (p:Pt)∈contactShortArc d.fst d.snd :=
    actualSubdivisionOriginalArc_subarc hX d u v
      (meshFacetVertex_norm C S hS u hu) (meshFacetVertex_norm C S hS v hv)
      huArc hvArc (meshUnit_mem_minorArc p u v A B hA.le hB.le hrep)
  have hpNo := actualSubdivisionEdge_strict_not_original hX S hS u v hu hv huv p A B hA hB hrep
  have hPos' : auxiliaryCapStrictPos p.val (complementaryEdgeNormal hX d) c0⊆Fp.val := by
    rw [hpm];exact hPos
  have hNeg' : auxiliaryCapStrictNeg p.val (complementaryEdgeNormal hX d) c0⊆Fn.val := by
    rw [hpm];exact hNeg
  have Hsides := actual_strict_arc_cap_side_labels hX d p hpArc (hpNo d.fst) (hpNo d.snd)
    c0 hc0 hc1 Fp Fn hPos' hNeg'
  have hPi : (actualAuxDualGraph hX).connectedComponentMk i=D ↔ F=Fp := by
    rw [←HP]
    exact ⟨fun h=>((actualComplementaryFaceAuxLabel_bijective_of_connected hX hconn).1 h).symm,
      fun h=>congrArg (actualComplementaryFaceAuxLabel hX) h.symm⟩
  have hNj : (actualAuxDualGraph hX).connectedComponentMk j=D ↔ F=Fn := by
    rw [←HN]
    exact ⟨fun h=>((actualComplementaryFaceAuxLabel_bijective_of_connected hX hconn).1 h).symm,
      fun h=>congrArg (actualComplementaryFaceAuxLabel hX) h.symm⟩
  let g := fun a : ActualOriginalMeshFacet (o:=o) hX=>
    if k∈finiteMeshFacetEdges (T a) then
      (if (actualAuxDualGraph hX).connectedComponentMk a=D then (1:ℕ) else 0) else 0
  have Hlocal : (∑a : ActualOriginalMeshFacet (o:=o) hX,g a)=
      ∑a : ActualRegionalMeshFacet hX D,if k∈finiteMeshFacetEdges (actualRegionalMeshTriple hX D a)
        then (1:ℕ) else 0 := by
    let I := (Finset.univ : Finset (ActualOriginalMeshFacet (o:=o) hX)).filter
      (fun a=>(actualAuxDualGraph hX).connectedComponentMk a=D)
    have Hsub : (∑a∈I,g a)=∑a : ActualRegionalMeshFacet hX D,g a.val :=
      Finset.sum_subtype (F:=actualRegionalMeshFacet_fintype hX D) I
        (fun a=>by simp only [I,Finset.mem_filter,Finset.mem_univ,true_and]) g
    have Hall : (∑a∈I,g a)=∑a : ActualOriginalMeshFacet (o:=o) hX,g a := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ hn
      have hnD : (actualAuxDualGraph hX).connectedComponentMk a≠D := by
        simpa only [I,Finset.mem_filter,Finset.mem_univ,true_and] using hn
      simp only [g,if_neg hnD,ite_self]
    exact Hall.symm.trans (Hsub.trans (Finset.sum_congr rfl (fun a _=>by
      simp only [g,T,C,actualRegionalMeshTriple,if_pos a.property] <;> congr)))
  have Hsupport : (∑a : ActualOriginalMeshFacet (o:=o) hX,g a)=g i+g j := by
    have H : (∑a∈({i,j}:Finset (ActualOriginalMeshFacet (o:=o) hX)),g a)=
        ∑a : ActualOriginalMeshFacet (o:=o) hX,g a := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ hn
      have hna : ¬(a=i ∨ a=j) := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hn
      have hne : k∉finiteMeshFacetEdges (T a) := by
        rw [heq]
        exact fun h=>hna ((Hpair a).mp h)
      exact if_neg hne
    rw [←H]
    simp only [Finset.sum_pair hij]
  have Hi : g i=(if F=Fp then 1 else 0) := by
    have hi : k∈finiteMeshFacetEdges (T i) := by rw [heq];exact (Hpair i).mpr (Or.inl rfl)
    simp only [g,if_pos hi,hPi]
  have Hj : g j=(if F=Fn then 1 else 0) := by
    have hj : k∈finiteMeshFacetEdges (T j) := by rw [heq];exact (Hpair j).mpr (Or.inr rfl)
    simp only [g,if_pos hj,hNj]
  have Hcount : actualWholeWalkRegionalEdgeIncidence hX F k=
      (if F=Fp then 1 else 0)+(if F=Fn then 1 else 0) := by
    calc
      _=∑a : ActualRegionalMeshFacet hX D,if k∈finiteMeshFacetEdges (actualRegionalMeshTriple hX D a)
          then (1:ℕ) else 0 := by
        simp only [actualWholeWalkRegionalEdgeIncidence,Finset.card_eq_sum_ones,Finset.sum_filter] <;> rfl
      _=∑a : ActualOriginalMeshFacet (o:=o) hX,g a := Hlocal.symm
      _=g i+g j := Hsupport
      _=_ := by rw [Hi,Hj]
  rw [Hcount]
  rcases Hsides with ⟨hP,hN⟩|⟨hP,hN⟩
  · simp only [actualWholeWalkEdgeWeight,hP,hN,d]
  · simp only [actualWholeWalkEdgeWeight,hP,hN,d];omega

theorem actualWholeWalk_boundary_incidence_swap (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] (F : ActualComplementaryFace X o) :
    actualRegionalBoundaryIncidence hX (actualComplementaryFaceAuxLabel hX F)=
      ∑k∈actualTraceMeshEdges (o:=o) hX,actualWholeWalkRegionalEdgeIncidence hX F k := by
  rw [actualRegionalBoundaryIncidence_eq_trace]
  calc
    _=∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
      ∑k∈actualTraceMeshEdges (o:=o) hX,
        if k∈finiteMeshFacetEdges (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i)
          then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_ite_mem,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.inter_comm,Nat.cast_id]
    _=∑k∈actualTraceMeshEdges (o:=o) hX,
      ∑i : ActualRegionalMeshFacet hX (actualComplementaryFaceAuxLabel hX F),
        if k∈finiteMeshFacetEdges (actualRegionalMeshTriple hX (actualComplementaryFaceAuxLabel hX F) i)
          then (1:ℕ) else 0 := Finset.sum_comm
    _=_ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [actualWholeWalkRegionalEdgeIncidence,Finset.card_eq_sum_ones,Finset.sum_filter]

theorem actualRegional_weighted_subdivision_boundary (hX : UnitSeparated X)
    [Fintype (ActualOriginalMeshFacet (o:=o) hX)] [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    actualRegionalBoundaryIncidence hX (actualComplementaryFaceAuxLabel hX F)=
      ∑e : ActualSubdivisionOriginalEdge X o,
        (actualWholeWalkInsertedCount hX e+1)*actualWholeWalkEdgeWeight hX e F := by
  rw [actualWholeWalk_boundary_incidence_swap,actualTraceMeshEdges_parts,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro e _
    calc
      _=∑k∈actualArcMeshEdges hX (actualSubdivisionOriginalDart e),actualWholeWalkEdgeWeight hX e F :=
        Finset.sum_congr rfl (fun k hk=>actualWholeWalk_subedge_incidence hX hconn F e k hk)
      _=_ := by
        simp only [Finset.sum_const,nsmul_eq_mul,actualArcMeshEdges_strict_card,actualWholeWalkInsertedCount,Nat.cast_id]
  · intro e _ f _ hef
    exact actualSubdivisionEdgeParts_disjoint hX e f hef

#print axioms actualWholeWalk_subedge_incidence
#print axioms actualWholeWalk_boundary_incidence_swap
#print axioms actualRegional_weighted_subdivision_boundary
end
end Erdos1084.PaperBCompletion
