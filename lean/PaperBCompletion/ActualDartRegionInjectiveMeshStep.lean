import PaperBCompletion.ActualDartRegionInjectiveMeshKeys

/-! A constructed finite proper conforming refinement step. Facets are
unordered vertex-set keys; one actual signed split is selected per key.
Both sibling and cross-parent intersections are proved, including zero cuts.
No mesh or boundary-incidence axiom is introduced. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def actualFacetSplit (L : Pt →ₗ[ℝ] ℝ) (S : Set Pt) : List (Pt×Pt×Pt) := by
  classical
  exact if h : ActualProperFacetKey S then Classical.choose
    (properSplit_distinct_conforming_packet_all_signs L (actualFacetRepresentative S).1
      (actualFacetRepresentative S).2.1 (actualFacetRepresentative S).2.2
      (actualFacetRepresentative_spec S h).1) else []

theorem actualFacetSplit_spec (L : Pt →ₗ[ℝ] ℝ) (S : Set Pt) (h : ActualProperFacetKey S) :
    (actualFacetSplit L S).length≤3 ∧
    (∀t∈actualFacetSplit L S,ActualProperConeTriangle t.1 t.2.1 t.2.2) ∧
    coneClipEmittedUnion (actualFacetSplit L S)=actualFacetCone S ∧
    (∀t∈actualFacetSplit L S,coneClipTripleCone t⊆{p | 0≤L p} ∨ coneClipTripleCone t⊆{p | L p≤0}) ∧
    (∀t∈actualFacetSplit L S,t.1∈properConeAllowedSignedVertices L S ∧
      t.2.1∈properConeAllowedSignedVertices L S ∧ t.2.2∈properConeAllowedSignedVertices L S) ∧
    (∀t∈actualFacetSplit L S,∀u∈actualFacetSplit L S,
      ConeTrianglesConforming t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2) ∧
    (actualFacetSplit L S).Pairwise (fun t u=>actualFacetVertices t≠actualFacetVertices u) := by
  classical
  have H := Classical.choose_spec (properSplit_distinct_conforming_packet_all_signs L
    (actualFacetRepresentative S).1 (actualFacetRepresentative S).2.1
    (actualFacetRepresentative S).2.2 (actualFacetRepresentative_spec S h).1)
  have hs := (actualFacetRepresentative_spec S h).2
  change ({(actualFacetRepresentative S).1,(actualFacetRepresentative S).2.1,
    (actualFacetRepresentative S).2.2}:Set Pt)=S at hs
  simpa only [actualFacetSplit,dif_pos h,actualFacetCone,actualFacetVertices,hs] using H

theorem actualFacetSplit_subset (L : Pt →ₗ[ℝ] ℝ) (S : Set Pt) (h : ActualProperFacetKey S)
    (t : Pt×Pt×Pt) (ht : t∈actualFacetSplit L S) : coneClipTripleCone t⊆actualFacetCone S := by
  intro p hp
  rw [←(actualFacetSplit_spec L S h).2.2.1]
  exact (coneClipEmittedUnion_mem (actualFacetSplit L S) p).mpr ⟨t,ht,hp⟩

def actualMeshStepKeys (C : ActualFiniteProperConformingCover) (L : Pt →ₗ[ℝ] ℝ) : Finset (Set Pt) := by
  classical
  exact C.facets.biUnion (fun S=>(actualFacetSplit L S).toFinset.image actualFacetVertices)

theorem actualMeshStepKeys_mem (C : ActualFiniteProperConformingCover) (L : Pt →ₗ[ℝ] ℝ) (K : Set Pt) :
    K∈actualMeshStepKeys C L ↔ ∃S∈C.facets,∃t∈actualFacetSplit L S,actualFacetVertices t=K := by
  classical
  simp [actualMeshStepKeys]

def actualMeshStep (C : ActualFiniteProperConformingCover) (L : Pt →ₗ[ℝ] ℝ) :
    ActualFiniteProperConformingCover := by
  classical
  refine ⟨actualMeshStepKeys C L,?_,?_,?_⟩
  · intro K hK
    obtain ⟨S,hS,t,ht,rfl⟩ := (actualMeshStepKeys_mem C L K).mp hK
    exact ⟨t,(actualFacetSplit_spec L S (C.proper S hS)).2.1 t ht,rfl⟩
  · intro K hK J hJ
    obtain ⟨S,hS,t,ht,rfl⟩ := (actualMeshStepKeys_mem C L K).mp hK
    obtain ⟨T,hT,u,hu,rfl⟩ := (actualMeshStepKeys_mem C L J).mp hJ
    have hSp := C.proper S hS
    have hTp := C.proper T hT
    have hspecS := actualFacetSplit_spec L S hSp
    have hspecT := actualFacetSplit_spec L T hTp
    have htProper := hspecS.2.1 t ht
    have huProper := hspecT.2.1 u hu
    have hraw : ConeTrianglesConforming t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2 := by
      by_cases hST : S=T
      · subst T
        exact hspecS.2.2.2.2.2.1 t ht u hu
      · have hrepS := actualFacetRepresentative_spec S hSp
        have hrepT := actualFacetRepresentative_spec T hTp
        apply crossParent_refinement_conforming L (actualFacetRepresentative S).1
          (actualFacetRepresentative S).2.1 (actualFacetRepresentative S).2.2
          (actualFacetRepresentative T).1 (actualFacetRepresentative T).2.1
          (actualFacetRepresentative T).2.2 t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2
          hrepS.1 hrepT.1 (C.conforming S hS T hT)
        · intro H
          apply hST
          exact hrepS.2.symm.trans (H.trans hrepT.2)
        · exact actualFacetSplit_subset L S hSp t ht
        · exact actualFacetSplit_subset L T hTp u hu
        · intro q hq
          rw [show ({(actualFacetRepresentative S).1,(actualFacetRepresentative S).2.1,
            (actualFacetRepresentative S).2.2}:Set Pt)=S from hrepS.2]
          obtain ⟨h1,h2,h3⟩ := hspecS.2.2.2.2.1 t ht
          rcases hq with rfl|rfl|rfl
          · exact h1
          · exact h2
          · exact h3
        · intro q hq
          rw [show ({(actualFacetRepresentative T).1,(actualFacetRepresentative T).2.1,
            (actualFacetRepresentative T).2.2}:Set Pt)=T from hrepT.2]
          obtain ⟨h1,h2,h3⟩ := hspecT.2.2.2.2.1 u hu
          rcases hq with rfl|rfl|rfl
          · exact h1
          · exact h2
          · exact h3
        · exact hspecS.2.2.2.1 t ht
        · exact hspecT.2.2.2.1 u hu
    have htRep := actualFacetRepresentative_spec (actualFacetVertices t) ⟨t,htProper,rfl⟩
    have huRep := actualFacetRepresentative_spec (actualFacetVertices u) ⟨u,huProper,rfl⟩
    exact meshKey_conforming_transport t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2
      (actualFacetRepresentative (actualFacetVertices t)).1
      (actualFacetRepresentative (actualFacetVertices t)).2.1
      (actualFacetRepresentative (actualFacetVertices t)).2.2
      (actualFacetRepresentative (actualFacetVertices u)).1
      (actualFacetRepresentative (actualFacetVertices u)).2.1
      (actualFacetRepresentative (actualFacetVertices u)).2.2 htRep.2.symm huRep.2.symm hraw
  · apply Set.eq_univ_of_forall
    intro p
    have hp : p∈⋃S∈C.facets,actualFacetCone S := by rw [C.cover];trivial
    obtain ⟨S,hp⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hS,hp⟩ := Set.mem_iUnion.mp hp
    have hSp := C.proper S hS
    rw [←(actualFacetSplit_spec L S hSp).2.2.1] at hp
    obtain ⟨t,ht,hpt⟩ := (coneClipEmittedUnion_mem (actualFacetSplit L S) p).mp hp
    refine Set.mem_iUnion.mpr ⟨actualFacetVertices t,Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
    · exact (actualMeshStepKeys_mem C L _).mpr ⟨S,hS,t,ht,rfl⟩
    · rw [actualFacetCone_of_proper t ((actualFacetSplit_spec L S hSp).2.1 t ht)]
      exact hpt

#print axioms actualFacetSplit_spec
#print axioms actualMeshStep
end
end Erdos1084.PaperBCompletion
