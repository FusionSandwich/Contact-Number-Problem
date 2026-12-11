import PaperBCompletion.ActualDartRegionInjectiveInitialMesh
import PaperBCompletion.ActualDartRegionInjectiveChamberTriangles

/-! Actual finite conforming spherical refinement by ALL original planes,
the coordinate planes, and both transverse planes at every original vertex.
Construction starts at the eight actual octants; no mesh datum is supplied.
This module does not yet identify contact-graph regions with dual components
or prove Euler / orbit-region injectivity. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def ActualMeshRespects (C : ActualFiniteProperConformingCover) (L : Pt →ₗ[ℝ] ℝ) : Prop :=
  ∀S∈C.facets,actualFacetCone S⊆{p | 0≤L p} ∨ actualFacetCone S⊆{p | L p≤0}

theorem actualMeshStep_respects (C : ActualFiniteProperConformingCover) (L : Pt →ₗ[ℝ] ℝ) :
    ActualMeshRespects (actualMeshStep C L) L := by
  intro K hK
  change K∈actualMeshStepKeys C L at hK
  obtain ⟨S,hS,t,ht,rfl⟩ := (actualMeshStepKeys_mem C L K).mp hK
  have H := actualFacetSplit_spec L S (C.proper S hS)
  rw [actualFacetCone_of_proper t (H.2.1 t ht)]
  exact H.2.2.2.1 t ht

theorem actualMeshStep_preserves (C : ActualFiniteProperConformingCover) (L M : Pt →ₗ[ℝ] ℝ)
    (hM : ActualMeshRespects C M) : ActualMeshRespects (actualMeshStep C L) M := by
  intro K hK
  change K∈actualMeshStepKeys C L at hK
  obtain ⟨S,hS,t,ht,rfl⟩ := (actualMeshStepKeys_mem C L K).mp hK
  have H := actualFacetSplit_spec L S (C.proper S hS)
  have hsub : actualFacetCone (actualFacetVertices t)⊆actualFacetCone S := by
    rw [actualFacetCone_of_proper t (H.2.1 t ht)]
    exact actualFacetSplit_subset L S (C.proper S hS) t ht
  rcases hM S hS with hp|hn
  · exact Or.inl (hsub.trans hp)
  · exact Or.inr (hsub.trans hn)

def actualMeshRefineMany (C : ActualFiniteProperConformingCover) :
    List (Pt →ₗ[ℝ] ℝ)→ActualFiniteProperConformingCover
  | []=>C
  | L::Ls=>actualMeshRefineMany (actualMeshStep C L) Ls

theorem actualMeshRefineMany_preserves (C : ActualFiniteProperConformingCover)
    (Ls : List (Pt →ₗ[ℝ] ℝ)) (M : Pt →ₗ[ℝ] ℝ) (hM : ActualMeshRespects C M) :
    ActualMeshRespects (actualMeshRefineMany C Ls) M := by
  induction Ls generalizing C with
  | nil=>exact hM
  | cons L Ls ih=>
    exact ih (actualMeshStep C L) (actualMeshStep_preserves C L M hM)

theorem actualMeshRefineMany_respects (C : ActualFiniteProperConformingCover)
    (Ls : List (Pt →ₗ[ℝ] ℝ)) : ∀M∈Ls,ActualMeshRespects (actualMeshRefineMany C Ls) M := by
  induction Ls generalizing C with
  | nil=>intro M hM;cases hM
  | cons L Ls ih=>
    intro M hM
    rcases List.mem_cons.mp hM with hML|hM
    · subst M
      exact actualMeshRefineMany_preserves (actualMeshStep C L) Ls L (actualMeshStep_respects C L)
    · exact ih (actualMeshStep C L) M hM

def actualOriginalPlaneCuts {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) : List (Pt →ₗ[ℝ] ℝ) :=
  (injectivePlaneOrder X o).map (injectiveSignedFunctional hX (fun _=>true))

def actualOriginalPlaneMesh {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    ActualFiniteProperConformingCover := actualMeshRefineMany actualInitialMesh (actualOriginalPlaneCuts (o:=o) hX)

theorem actualOriginalPlaneMesh_respects {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (i : InjectivePlaneIndex X o) :
    ActualMeshRespects (actualOriginalPlaneMesh (o:=o) hX) (injectiveSignedFunctional hX (fun _=>true) i) := by
  apply actualMeshRefineMany_respects actualInitialMesh (actualOriginalPlaneCuts (o:=o) hX)
  exact List.mem_map.mpr ⟨i,injectivePlaneOrder_mem X o i,rfl⟩

abbrev ActualMeshFacet (C : ActualFiniteProperConformingCover) := {S : Set Pt // S∈C.facets}

instance actualMeshFacet_finite (C : ActualFiniteProperConformingCover) : Finite (ActualMeshFacet C) := by
  classical
  infer_instance

def actualMeshFacetTriple (C : ActualFiniteProperConformingCover) (i : ActualMeshFacet C) : Pt×Pt×Pt :=
  actualFacetRepresentative i.val

theorem actualMeshFacetTriple_proper (C : ActualFiniteProperConformingCover) (i : ActualMeshFacet C) :
    ActualProperConeTriangle (actualMeshFacetTriple C i).1 (actualMeshFacetTriple C i).2.1
      (actualMeshFacetTriple C i).2.2 := (actualFacetRepresentative_spec i.val (C.proper i.val i.property)).1

theorem actualMeshFacetTriple_distinct (C : ActualFiniteProperConformingCover) (i j : ActualMeshFacet C)
    (hij : i≠j) : actualFacetVertices (actualMeshFacetTriple C i)≠actualFacetVertices (actualMeshFacetTriple C j) := by
  intro H
  have hi := (actualFacetRepresentative_spec i.val (C.proper i.val i.property)).2
  have hj := (actualFacetRepresentative_spec j.val (C.proper j.val j.property)).2
  apply hij
  exact Subtype.ext (hi.symm.trans (H.trans hj))

theorem actualMeshFacetTriple_conforming (C : ActualFiniteProperConformingCover) (i j : ActualMeshFacet C) :
    ConeTrianglesConforming (actualMeshFacetTriple C i).1 (actualMeshFacetTriple C i).2.1
      (actualMeshFacetTriple C i).2.2 (actualMeshFacetTriple C j).1 (actualMeshFacetTriple C j).2.1
      (actualMeshFacetTriple C j).2.2 := C.conforming i.val i.property j.val j.property

theorem actualMeshFacetTriple_sphere_cover (C : ActualFiniteProperConformingCover) :
    (⋃i : ActualMeshFacet C,sphericalMinorTriangle (actualMeshFacetTriple C i).1
      (actualMeshFacetTriple C i).2.1 (actualMeshFacetTriple C i).2.2)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  have hp : (p:Pt)∈⋃S∈C.facets,actualFacetCone S := by rw [C.cover];trivial
  obtain ⟨S,hp⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hS,hp⟩ := Set.mem_iUnion.mp hp
  exact Set.mem_iUnion.mpr ⟨⟨S,hS⟩,hp⟩

#print axioms actualMeshStep_respects
#print axioms actualMeshRefineMany_respects
#print axioms actualOriginalPlaneMesh
#print axioms actualOriginalPlaneMesh_respects
#print axioms actualMeshFacetTriple_sphere_cover
end
end Erdos1084.PaperBCompletion
