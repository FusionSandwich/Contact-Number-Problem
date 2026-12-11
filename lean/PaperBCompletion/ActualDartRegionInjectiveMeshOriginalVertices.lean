import PaperBCompletion.ActualDartRegionInjectiveMeshSkeleton

/-! Every original contact direction is a literal vertex of the constructed
mesh. Both original transverse planes are used; lying on a single refinement
edge is insufficient and is not substituted for vertex registration. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem meshSupporting_choice (C : ActualFiniteProperConformingCover) (M : Pt →ₗ[ℝ] ℝ)
    (hM : ActualMeshRespects C M) (S : Set Pt) (hS : S∈C.facets) :
    ∃F : Pt →ₗ[ℝ] ℝ,(∀q,F q=0 ↔ M q=0) ∧ ∀q∈actualFacetCone S,0≤F q := by
  rcases hM S hS with hp|hn
  · exact ⟨M,fun _=>Iff.rfl,hp⟩
  · refine ⟨-M,?_,?_⟩
    · intro q;simp
    · intro q hq;exact neg_nonneg.mpr (hn hq)

theorem mesh_support_terms_zero (M : Pt →ₗ[ℝ] ℝ) (p a b c : Pt) (A B C : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (ha : 0≤M a) (hb : 0≤M b) (hc : 0≤M c)
    (hp : p=A • a+B • b+C • c) (hz : M p=0) :
    A*M a=0 ∧ B*M b=0 ∧ C*M c=0 := by
  have H := congrArg M hp
  simp only [map_add,map_smul,smul_eq_mul,hz] at H
  have H1 := mul_nonneg hA ha
  have H2 := mul_nonneg hB hb
  have H3 := mul_nonneg hC hc
  exact ⟨by linarith,by linarith,by linarith⟩

theorem mesh_two_transverse_planes_vertex (C : ActualFiniteProperConformingCover)
    (M N : Pt →ₗ[ℝ] ℝ) (hM : ActualMeshRespects C M) (hN : ActualMeshRespects C N)
    (p : UnitDirections) (hMp : M (p:Pt)=0) (hNp : N (p:Pt)=0)
    (htrans : ∀q : UnitDirections,M (q:Pt)=0 → N (q:Pt)=0 →
      (q:Pt)=(p:Pt) ∨ (q:Pt)=-(p:Pt)) : ∃S∈C.facets,(p:Pt)∈S := by
  classical
  have hp : (p:Pt)∈⋃S∈C.facets,actualFacetCone S := by rw [C.cover];trivial
  obtain ⟨S,hp⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hS,hp⟩ := Set.mem_iUnion.mp hp
  have hrep := actualFacetRepresentative_spec S (C.proper S hS)
  let a := (actualFacetRepresentative S).1
  let b := (actualFacetRepresentative S).2.1
  let c := (actualFacetRepresentative S).2.2
  have hproper : ActualProperConeTriangle a b c := hrep.1
  have hpcone : (p:Pt)∈nonnegativeThreeCone a b c := hp
  obtain ⟨F,hF0,hFn⟩ := meshSupporting_choice C M hM S hS
  obtain ⟨G,hG0,hGn⟩ := meshSupporting_choice C N hN S hS
  have hFa : 0≤F a := hFn a (faceSupport_generator_mem a b c a (by simp))
  have hFb : 0≤F b := hFn b (faceSupport_generator_mem a b c b (by simp))
  have hFc : 0≤F c := hFn c (faceSupport_generator_mem a b c c (by simp))
  have hGa : 0≤G a := hGn a (faceSupport_generator_mem a b c a (by simp))
  have hGb : 0≤G b := hGn b (faceSupport_generator_mem a b c b (by simp))
  have hGc : 0≤G c := hGn c (faceSupport_generator_mem a b c c (by simp))
  have hvertex (q : Pt) (hq : q∈({a,b,c}:Set Pt)) (hFq : F q=0) (hGq : G q=0) : (p:Pt)∈S := by
    have hnorm : ‖q‖=1 := by
      change q=a ∨ q=b ∨ q=c at hq
      rcases hq with hq|hq|hq
      · simpa only [hq] using hproper.norm_a
      · simpa only [hq] using hproper.norm_b
      · simpa only [hq] using hproper.norm_c
    let qUnit : UnitDirections := ⟨q,by simpa only [Metric.mem_sphere,dist_zero_right] using hnorm⟩
    rcases htrans qUnit ((hF0 q).mp hFq) ((hG0 q).mp hGq) with he|he
    · have hqS : q∈S := by rw [←hrep.2];exact hq
      simpa only [show q=(p:Pt) from he] using hqS
    · have H := properSplit_inner_cone_nonneg a b c (p:Pt) q hproper.inner_ab hproper.inner_ac
        hproper.inner_bc hpcone (faceSupport_generator_mem a b c q (Or.inr hq))
      change q=-(p:Pt) at he
      rw [he,inner_neg_right,real_inner_self_eq_norm_sq] at H
      have hpunit : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
      rw [hpunit] at H
      norm_num at H
  obtain ⟨A,B,C,hA,hB,hC,hpc⟩ := hpcone
  have htermsF := mesh_support_terms_zero F (p:Pt) a b c A B C hA hB hC hFa hFb hFc hpc ((hF0 _).mpr hMp)
  have htermsG := mesh_support_terms_zero G (p:Pt) a b c A B C hA hB hC hGa hGb hGc hpc ((hG0 _).mpr hNp)
  have hpositive : 0<A ∨ 0<B ∨ 0<C := by
    by_contra hn
    push_neg at hn
    have hA0 : A=0 := le_antisymm hn.1 hA
    have hB0 : B=0 := le_antisymm hn.2.1 hB
    have hC0 : C=0 := le_antisymm hn.2.2 hC
    have hp0 : (p:Pt)=0 := by simpa [hA0,hB0,hC0] using hpc
    have hpunit : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
    rw [hp0,norm_zero] at hpunit
    norm_num at hpunit
  refine ⟨S,hS,?_⟩
  rcases hpositive with ha|hb|hc
  · exact hvertex a (by simp) ((mul_eq_zero.mp htermsF.1).resolve_left ha.ne')
      ((mul_eq_zero.mp htermsG.1).resolve_left ha.ne')
  · exact hvertex b (by simp) ((mul_eq_zero.mp htermsF.2.1).resolve_left hb.ne')
      ((mul_eq_zero.mp htermsG.2.1).resolve_left hb.ne')
  · exact hvertex c (by simp) ((mul_eq_zero.mp htermsF.2.2).resolve_left hc.ne')
      ((mul_eq_zero.mp htermsG.2.2).resolve_left hc.ne')

theorem actualOriginalVertex_constructedMesh_vertex {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) :
    ∃S∈(actualOriginalPlaneMesh (o:=o) hX).facets,contactStarRay u∈S := by
  let i1 : InjectivePlaneIndex X o := .inr (.inr (some (.inl u)))
  let i2 : InjectivePlaneIndex X o := .inr (.inl u)
  let M := injectiveSignedFunctional hX (fun _=>true) i1
  let N := injectiveSignedFunctional hX (fun _=>true) i2
  let p : UnitDirections := ⟨contactStarRay u,by
    simpa only [Metric.mem_sphere,dist_zero_right] using contactStarRay_norm u⟩
  have hMp : M (p:Pt)=0 := by
    change ⟪complementaryVertexNormal (contactStarRay u),contactStarRay u⟫=0
    exact (complementaryVertexNormal_spec _).2
  have hNp : N (p:Pt)=0 := by
    change ⟪injectiveSecondVertexNormal u,contactStarRay u⟫=0
    rw [real_inner_comm]
    exact (injectiveSecondVertexNormal_spec u).2.1
  apply mesh_two_transverse_planes_vertex (actualOriginalPlaneMesh (o:=o) hX) M N
    (actualOriginalPlaneMesh_respects hX i1) (actualOriginalPlaneMesh_respects hX i2) p hMp hNp
  intro q hMq hNq
  apply injective_original_vertex_plane_intersection u q
  · exact hMq
  · exact hNq

#print axioms mesh_two_transverse_planes_vertex
#print axioms actualOriginalVertex_constructedMesh_vertex
end
end Erdos1084.PaperBCompletion
