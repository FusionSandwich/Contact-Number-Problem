import PaperBCompletion.ActualMeshAuxDual
import PaperBCompletion.FiniteProperMeshAnglesNullity

/-! Every actual auxiliary dual node has a genuine FREE point. Its actual
normalized centroid is strict in its own facet and cannot lie on any mesh
edge. The full trace-in-skeleton theorem therefore proves freedom; no
nonempty-free-facet or positive-area premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem minorArc_into_parentCone (a b c r s : Pt)
    (hr : r∈nonnegativeThreeCone a b c) (hs : s∈nonnegativeThreeCone a b c) :
    minorArc r s⊆nonnegativeThreeCone a b c := by
  rintro p ⟨A,B,hA,hB,_,rfl⟩
  apply properSplit_rayPoint_cone
  simpa only [zero_smul,add_zero] using faceSupport_cone_combination a b c r s 0 hr hs
    (nonnegativeThreeCone_zero a b c) A B 0 hA hB le_rfl

theorem meshStrictInterior_only_facet (C : ActualFiniteProperConformingCover) (S T : Set Pt)
    (hS : S∈C.facets) (hT : T∈C.facets) (p : Pt) (A B D : ℝ)
    (hA : 0<A) (hB : 0<B) (hD : 0<D)
    (hp : p=A • (actualFacetRepresentative S).1+B • (actualFacetRepresentative S).2.1+
      D • (actualFacetRepresentative S).2.2) (hpT : p∈actualFacetCone T) : T=S := by
  classical
  have hrepS := actualFacetRepresentative_spec S (C.proper S hS)
  have hrepT := actualFacetRepresentative_spec T (C.proper T hT)
  obtain ⟨M,hMn,hMv,hMf⟩ := faceSupport_common_face_exposed (actualFacetRepresentative S).1
    (actualFacetRepresentative S).2.1 (actualFacetRepresentative S).2.2
    (actualFacetRepresentative T).1 (actualFacetRepresentative T).2.1
    (actualFacetRepresentative T).2.2 hrepS.1.independent
  have hpS : p∈actualFacetCone S := ⟨A,B,D,hA.le,hB.le,hD.le,hp⟩
  have hcommon : p∈coneCommonFace (actualFacetRepresentative S).1 (actualFacetRepresentative S).2.1
      (actualFacetRepresentative S).2.2 (actualFacetRepresentative T).1
      (actualFacetRepresentative T).2.1 (actualFacetRepresentative T).2.2 := by
    rw [←C.conforming S hS T hT];exact ⟨hpS,hpT⟩
  have hMp := ((Set.ext_iff.mp hMf p).mp hcommon).2
  have hMa : 0≤M (actualFacetRepresentative S).1 := hMn _ (faceSupport_generator_mem _ _ _ _ (by simp))
  have hMb : 0≤M (actualFacetRepresentative S).2.1 := hMn _ (faceSupport_generator_mem _ _ _ _ (by simp))
  have hMc : 0≤M (actualFacetRepresentative S).2.2 := hMn _ (faceSupport_generator_mem _ _ _ _ (by simp))
  have hterms := mesh_support_terms_zero M p _ _ _ A B D hA.le hB.le hD.le hMa hMb hMc hp hMp
  have ha := (hMv _ (by simp)).mp ((mul_eq_zero.mp hterms.1).resolve_left hA.ne')
  have hb := (hMv _ (by simp)).mp ((mul_eq_zero.mp hterms.2.1).resolve_left hB.ne')
  have hc := (hMv _ (by simp)).mp ((mul_eq_zero.mp hterms.2.2).resolve_left hD.ne')
  by_contra hne
  have hkeys : actualFacetVertices (actualFacetRepresentative S)≠actualFacetVertices (actualFacetRepresentative T) := by
    rw [hrepS.2,hrepT.2];exact Ne.symm hne
  obtain ⟨k,hk⟩ := finiteMesh_distinct_sets_missing _ _ _ _ _ _ hrepS.1.independent hrepT.1.independent hkeys
  fin_cases k
  · exact hk ha
  · exact hk hb
  · exact hk hc

theorem meshStrictPositive_not_boundary (a b c : Pt) (h : LinearIndependent ℝ ![a,b,c])
    (p : UnitDirections) (A B C : ℝ) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hp : (p:Pt)=A • a+B • b+C • c) : p∉actualTripleBoundary a b c := by
  rintro (hab|hac|hbc)
  · obtain ⟨L,hL⟩ := faceSupport_coordinate ![a,b,c] h 2
    have hLa : L a=0 := by simpa using hL 0
    have hLb : L b=0 := by simpa using hL 1
    have hLc : L c=1 := by simpa using hL 2
    have hz := (minorArc_linear_conditions L 0 0 a b hLa hLb (by simp) (by simp) (by simp) (by simp) (p:Pt) hab).1
    have H := congrArg L hp
    simp only [map_add,map_smul,smul_eq_mul,hLa,hLb,hLc,mul_zero,zero_add,mul_one,hz] at H
    linarith
  · obtain ⟨L,hL⟩ := faceSupport_coordinate ![a,b,c] h 1
    have hLa : L a=0 := by simpa using hL 0
    have hLb : L b=1 := by simpa using hL 1
    have hLc : L c=0 := by simpa using hL 2
    have hz := (minorArc_linear_conditions L 0 0 a c hLa hLc (by simp) (by simp) (by simp) (by simp) (p:Pt) hac).1
    have H := congrArg L hp
    simp only [map_add,map_smul,smul_eq_mul,hLa,hLb,hLc,mul_zero,zero_add,add_zero,mul_one,hz] at H
    linarith
  · obtain ⟨L,hL⟩ := faceSupport_coordinate ![a,b,c] h 0
    have hLa : L a=1 := by simpa using hL 0
    have hLb : L b=0 := by simpa using hL 1
    have hLc : L c=0 := by simpa using hL 2
    have hz := (minorArc_linear_conditions L 0 0 b c hLb hLc (by simp) (by simp) (by simp) (by simp) (p:Pt) hbc).1
    have H := congrArg L hp
    simp only [map_add,map_smul,smul_eq_mul,hLa,hLb,hLc,mul_zero,add_zero,mul_one,hz] at H
    linarith

theorem actualMeshFacet_has_free_point {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (i : ActualOriginalMeshFacet (o:=o) hX) :
    ∃p : UnitDirections,(p:Pt)∈actualFacetCone i.val ∧ p∉actualSphericalTrace X o := by
  let C := actualOriginalPlaneMesh (o:=o) hX
  let a := (actualFacetRepresentative i.val).1
  let b := (actualFacetRepresentative i.val).2.1
  let c := (actualFacetRepresentative i.val).2.2
  have hproper : ActualProperConeTriangle a b c := (actualFacetRepresentative_spec i.val (C.proper i.val i.property)).1
  have hn : 0<‖a+b+c‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have H := properSplit_coeff_zero a b c hproper.independent 1 1 1 (by simpa only [one_smul] using hz)
    norm_num at H
  let p : UnitDirections := ⟨rayPoint (a+b+c),by simpa only [Metric.mem_sphere,dist_zero_right] using rayPoint_norm_one _ hn⟩
  let r := ‖a+b+c‖⁻¹
  have hr : 0<r := inv_pos.mpr hn
  have hp : (p:Pt)=r • a+r • b+r • c := by change r • (a+b+c)=_;module
  have hpcone : (p:Pt)∈actualFacetCone i.val := ⟨r,r,r,hr.le,hr.le,hr.le,hp⟩
  refine ⟨p,hpcone,?_⟩
  intro htrace
  have hskeleton := actualTrace_subset_constructedMeshSkeleton hX htrace
  obtain ⟨S,hskeleton⟩ := Set.mem_iUnion.mp hskeleton
  obtain ⟨hS,hboundary⟩ := Set.mem_iUnion.mp hskeleton
  have hrepS := (actualFacetRepresentative_spec S (C.proper S hS)).1
  have hconeS : (p:Pt)∈actualFacetCone S := by
    rcases hboundary with h12|h13|h23
    · exact minorArc_into_parentCone _ _ _ _ _
        (faceSupport_generator_mem _ _ _ _ (by simp)) (faceSupport_generator_mem _ _ _ _ (by simp)) h12
    · exact minorArc_into_parentCone _ _ _ _ _
        (faceSupport_generator_mem _ _ _ _ (by simp)) (faceSupport_generator_mem _ _ _ _ (by simp)) h13
    · exact minorArc_into_parentCone _ _ _ _ _
        (faceSupport_generator_mem _ _ _ _ (by simp)) (faceSupport_generator_mem _ _ _ _ (by simp)) h23
  have hSi : S=i.val := meshStrictInterior_only_facet C i.val S i.property hS (p:Pt) r r r hr hr hr hp hconeS
  rw [hSi] at hboundary
  exact meshStrictPositive_not_boundary a b c hproper.independent p r r r hr hr hr hp hboundary

#print axioms meshStrictInterior_only_facet
#print axioms actualMeshFacet_has_free_point
end
end Erdos1084.PaperBCompletion
