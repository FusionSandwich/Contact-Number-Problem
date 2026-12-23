import PaperBCompletion.ActualDartRegionInjectiveOriginalArcPlanes

/-! Original arcs are unions of whole refinement edges, rather than arbitrary
closed subsets of the skeleton. A strict mesh-edge point satisfying an actual
arc's three existing plane conditions forces both endpoints to satisfy them.
All original arcs and their endpoints are retained. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem meshFacet_vertex_mem_cone (C : ActualFiniteProperConformingCover) (S : Set Pt)
    (hS : S∈C.facets) (q : Pt) (hq : q∈S) : q∈actualFacetCone S := by
  have H := (actualFacetRepresentative_spec S (C.proper S hS)).2
  rw [←H] at hq
  exact faceSupport_generator_mem _ _ _ q (Or.inr hq)

theorem mesh_edge_condition_endpoints (C : ActualFiniteProperConformingCover)
    (L : Pt →ₗ[ℝ] ℝ) (hL : ActualMeshRespects C L) (S : Set Pt) (hS : S∈C.facets)
    (a b p : Pt) (ha : a∈S) (hb : b∈S) (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (hp : p=A • a+B • b) (hLp : 0≤L p) : 0≤L a ∧ 0≤L b := by
  rcases hL S hS with hpos|hneg
  · exact ⟨hpos (meshFacet_vertex_mem_cone C S hS a ha),hpos (meshFacet_vertex_mem_cone C S hS b hb)⟩
  · have hLa : L a≤0 := hneg (meshFacet_vertex_mem_cone C S hS a ha)
    have hLb : L b≤0 := hneg (meshFacet_vertex_mem_cone C S hS b hb)
    have H := congrArg L hp
    simp only [map_add,map_smul,smul_eq_mul] at H
    have hAa := mul_nonpos_of_nonneg_of_nonpos hA.le hLa
    have hBb := mul_nonpos_of_nonneg_of_nonpos hB.le hLb
    have hA0 : A*L a=0 := by linarith
    have hB0 : B*L b=0 := by linarith
    exact ⟨le_of_eq ((mul_eq_zero.mp hA0).resolve_left hA.ne').symm,
      le_of_eq ((mul_eq_zero.mp hB0).resolve_left hB.ne').symm⟩

theorem minorArc_linear_conditions (E M N : Pt →ₗ[ℝ] ℝ) (a b : Pt)
    (hEa : E a=0) (hEb : E b=0) (hMa : 0≤M a) (hMb : 0≤M b)
    (hNa : 0≤N a) (hNb : 0≤N b) (p : Pt) (hp : p∈minorArc a b) :
    E p=0 ∧ 0≤M p ∧ 0≤N p := by
  obtain ⟨A,B,hA,hB,hs,rfl⟩ := hp
  change E (‖A • a+B • b‖⁻¹ • (A • a+B • b))=0 ∧
    0≤M (‖A • a+B • b‖⁻¹ • (A • a+B • b)) ∧
    0≤N (‖A • a+B • b‖⁻¹ • (A • a+B • b))
  simp only [map_smul,map_add,smul_eq_mul,hEa,hEb,mul_zero,add_zero]
  exact ⟨trivial,mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (add_nonneg (mul_nonneg hA hMa) (mul_nonneg hB hMb)),
    mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (add_nonneg (mul_nonneg hA hNa) (mul_nonneg hB hNb))⟩

theorem actualOriginalArc_mesh_edge_full {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (S : Set Pt) (hS : S∈(actualOriginalPlaneMesh (o:=o) hX).facets)
    (a b : Pt) (ha : a∈S) (hb : b∈S) (p : UnitDirections) (A B : ℝ) (hA : 0<A) (hB : 0<B)
    (hp : (p:Pt)=A • a+B • b)
    (hparc : (p:Pt)∈minorArc (contactStarRay d.fst) (contactStarRay d.snd)) :
    sphericalMinorArc a b⊆sphericalMinorArc (contactStarRay d.fst) (contactStarRay d.snd) := by
  let C := actualOriginalPlaneMesh (o:=o) hX
  obtain ⟨E,M,N,hE,hM,hN,hchar⟩ := actualOriginalArc_three_planes hX d
  obtain ⟨hEp,hMp,hNp⟩ := (hchar p).mp hparc
  obtain ⟨hEa,hEb⟩ := mesh_edge_condition_endpoints C E hE S hS a b (p:Pt) ha hb A B hA hB hp hEp.ge
  obtain ⟨hEa',hEb'⟩ := mesh_edge_condition_endpoints C (-E) (meshRespects_neg C E hE) S hS
    a b (p:Pt) ha hb A B hA hB hp (by simp [hEp])
  have hEa0 : E a=0 := le_antisymm (neg_nonneg.mp hEa') hEa
  have hEb0 : E b=0 := le_antisymm (neg_nonneg.mp hEb') hEb
  obtain ⟨hMa,hMb⟩ := mesh_edge_condition_endpoints C M hM S hS a b (p:Pt) ha hb A B hA hB hp hMp
  obtain ⟨hNa,hNb⟩ := mesh_edge_condition_endpoints C N hN S hS a b (p:Pt) ha hb A B hA hB hp hNp
  intro q hq
  exact (hchar q).mpr (minorArc_linear_conditions E M N a b hEa0 hEb0 hMa hMb hNa hNb (q:Pt) hq)

#print axioms mesh_edge_condition_endpoints
#print axioms actualOriginalArc_mesh_edge_full
end
end Erdos1084.PaperBCompletion
