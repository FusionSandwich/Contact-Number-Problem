import PaperBCompletion.ActualDartRegionInjectiveMeshIteration
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Every original trace point lies in the actual refinement skeleton.
Nonzero original plane functionals cannot vanish on a proper three-ray
facet. Their closed zero faces are actual old minor edges, including ends. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def actualTripleBoundary (a b c : Pt) : Set UnitDirections :=
  {p | (p:Pt)∈minorArc a b ∨ (p:Pt)∈minorArc a c ∨ (p:Pt)∈minorArc b c}

def actualMeshSkeleton (C : ActualFiniteProperConformingCover) : Set UnitDirections :=
  ⋃S∈C.facets,actualTripleBoundary (actualFacetRepresentative S).1
    (actualFacetRepresentative S).2.1 (actualFacetRepresentative S).2.2

theorem meshProper_nonzero_functional (a b c : Pt) (h : LinearIndependent ℝ ![a,b,c])
    (M : Pt →ₗ[ℝ] ℝ) (hM : M≠0) : M a≠0 ∨ M b≠0 ∨ M c≠0 := by
  by_contra hn
  push_neg at hn
  have htop := h.span_eq_top_of_card_eq_finrank (by simp [Pt])
  have hspan : Submodule.span ℝ (Set.range ![a,b,c])≤LinearMap.ker M := by
    apply Submodule.span_le.mpr
    rintro q ⟨i,rfl⟩
    change M (![a,b,c] i)=0
    fin_cases i
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2
  apply hM
  apply LinearMap.ext
  intro p
  have hp : p∈LinearMap.ker M := hspan (by rw [htop];trivial)
  exact hp

theorem meshUnit_mem_minorArc (p : UnitDirections) (a b : Pt) (A B : ℝ)
    (hA : 0≤A) (hB : 0≤B) (hp : (p:Pt)=A • a+B • b) : (p:Pt)∈minorArc a b := by
  have hpunit : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have hsum : 0<A+B := by
    by_contra hn
    have hA0 : A=0 := by linarith
    have hB0 : B=0 := by linarith
    have hp0 : (p:Pt)=0 := by simpa [hA0,hB0] using hp
    rw [hp0,norm_zero] at hpunit
    norm_num at hpunit
  exact ⟨A,B,hA,hB,hsum,by rw [←hp];exact (properSplit_rayPoint_unit (p:Pt) hpunit).symm⟩

theorem meshProper_positive_zero_boundary (a b c : Pt) (h : ActualProperConeTriangle a b c)
    (M : Pt →ₗ[ℝ] ℝ) (hM : M≠0)
    (hside : nonnegativeThreeCone a b c⊆{q | 0≤M q}) (p : UnitDirections)
    (hp : (p:Pt)∈nonnegativeThreeCone a b c) (hz : M (p:Pt)=0) :
    p∈actualTripleBoundary a b c := by
  obtain ⟨A,B,C,hA,hB,hC,hp⟩ := hp
  have hMa : 0≤M a := hside (faceSupport_generator_mem a b c a (by simp))
  have hMb : 0≤M b := hside (faceSupport_generator_mem a b c b (by simp))
  have hMc : 0≤M c := hside (faceSupport_generator_mem a b c c (by simp))
  have H := congrArg M hp
  simp only [map_add,map_smul,smul_eq_mul,hz] at H
  have hAm := mul_nonneg hA hMa
  have hBm := mul_nonneg hB hMb
  have hCm := mul_nonneg hC hMc
  rcases meshProper_nonzero_functional a b c h.independent M hM with ha|hb|hc
  · have hA0 : A=0 := (mul_eq_zero.mp (show A*M a=0 by linarith)).resolve_right ha
    right;right
    exact meshUnit_mem_minorArc p b c B C hB hC (by simpa [hA0] using hp)
  · have hB0 : B=0 := (mul_eq_zero.mp (show B*M b=0 by linarith)).resolve_right hb
    right;left
    exact meshUnit_mem_minorArc p a c A C hA hC (by simpa [hB0] using hp)
  · have hC0 : C=0 := (mul_eq_zero.mp (show C*M c=0 by linarith)).resolve_right hc
    left
    exact meshUnit_mem_minorArc p a b A B hA hB (by simpa [hC0] using hp)

theorem actualMesh_plane_zero_skeleton (C : ActualFiniteProperConformingCover)
    (M : Pt →ₗ[ℝ] ℝ) (hM : M≠0) (hside : ActualMeshRespects C M)
    (p : UnitDirections) (hz : M (p:Pt)=0) : p∈actualMeshSkeleton C := by
  have hp : (p:Pt)∈⋃S∈C.facets,actualFacetCone S := by rw [C.cover];trivial
  obtain ⟨S,hp⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hS,hp⟩ := Set.mem_iUnion.mp hp
  have hproper := (actualFacetRepresentative_spec S (C.proper S hS)).1
  refine Set.mem_iUnion.mpr ⟨S,Set.mem_iUnion.mpr ⟨hS,?_⟩⟩
  rcases hside S hS with hpos|hneg
  · exact meshProper_positive_zero_boundary _ _ _ hproper M hM hpos p hp hz
  · exact meshProper_positive_zero_boundary _ _ _ hproper (-M) (by simpa using hM)
      (by
        intro q hq
        have h : M q ≤ 0 := hneg hq
        change 0 ≤ (-M) q
        rw [LinearMap.neg_apply]
        exact neg_nonneg.mpr h) p hp (by simp [hz])

theorem injectiveUnsignedFunctional_ne_zero {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (i : InjectivePlaneIndex X o) : injectiveSignedFunctional hX (fun _=>true) i≠0 := by
  intro hzero
  have H := congrArg (fun L : Pt →ₗ[ℝ] ℝ=>L (injectivePlaneNormal hX i)) hzero
  simp only [injectiveSignedFunctional,complementarySignedNormal,ite_true,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.zero_apply] at H
  rw [real_inner_self_eq_norm_sq] at H
  have hn := norm_pos_iff.mpr (injectivePlaneNormal_ne_zero hX i)
  nlinarith

theorem actualTrace_subset_constructedMeshSkeleton {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    actualSphericalTrace X o⊆actualMeshSkeleton (actualOriginalPlaneMesh (o:=o) hX) := by
  intro p hp
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (actualTrace_subset_injectivePlaneUnion hX hp)
  apply actualMesh_plane_zero_skeleton (actualOriginalPlaneMesh (o:=o) hX)
    (injectiveSignedFunctional hX (fun _=>true) i) (injectiveUnsignedFunctional_ne_zero hX i)
    (actualOriginalPlaneMesh_respects hX i) p
  exact hi

#print axioms meshProper_nonzero_functional
#print axioms actualMesh_plane_zero_skeleton
#print axioms actualTrace_subset_constructedMeshSkeleton
end
end Erdos1084.PaperBCompletion
