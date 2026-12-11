import PaperBCompletion.ActualDartRegionInjectiveRefinementStep
import PaperBCompletion.ActualProperConeSplitConformingDistinct

/-! Unordered actual facet keys. One proper representative is chosen per
literal vertex set, so adjacent refinement calls cannot choose competing
diagonals merely because a parent triple was ordered differently. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def actualFacetVertices (t : Pt×Pt×Pt) : Set Pt := {t.1,t.2.1,t.2.2}

def ActualProperFacetKey (S : Set Pt) : Prop :=
  ∃t : Pt×Pt×Pt,ActualProperConeTriangle t.1 t.2.1 t.2.2 ∧ actualFacetVertices t=S

def actualFacetRepresentative (S : Set Pt) : Pt×Pt×Pt := by
  classical
  exact if h : ActualProperFacetKey S then Classical.choose h else (0,0,0)

theorem actualFacetRepresentative_spec (S : Set Pt) (h : ActualProperFacetKey S) :
    ActualProperConeTriangle (actualFacetRepresentative S).1 (actualFacetRepresentative S).2.1
      (actualFacetRepresentative S).2.2 ∧ actualFacetVertices (actualFacetRepresentative S)=S := by
  classical
  simpa only [actualFacetRepresentative,dif_pos h] using Classical.choose_spec h

def actualFacetCone (S : Set Pt) : Set Pt :=
  nonnegativeThreeCone (actualFacetRepresentative S).1 (actualFacetRepresentative S).2.1
    (actualFacetRepresentative S).2.2

theorem meshKey_cone_subset (a b c d e f : Pt) (hs : ({a,b,c}:Set Pt)⊆{d,e,f}) :
    nonnegativeThreeCone a b c⊆nonnegativeThreeCone d e f := by
  rintro p ⟨A,B,C,hA,hB,hC,hp⟩
  rw [hp]
  exact faceSupport_cone_combination d e f a b c
    (faceSupport_generator_mem d e f a (Or.inr (hs (by simp))))
    (faceSupport_generator_mem d e f b (Or.inr (hs (by simp))))
    (faceSupport_generator_mem d e f c (Or.inr (hs (by simp)))) A B C hA hB hC

theorem meshKey_cone_eq (a b c d e f : Pt) (hs : ({a,b,c}:Set Pt)={d,e,f}) :
    nonnegativeThreeCone a b c=nonnegativeThreeCone d e f :=
  Set.Subset.antisymm (meshKey_cone_subset a b c d e f hs.subset)
    (meshKey_cone_subset d e f a b c hs.symm.subset)

theorem meshKey_common_face_subset (a b c d e f a' b' c' d' e' f' : Pt)
    (hs : ({a,b,c}:Set Pt)⊆{a',b',c'}) (ht : ({d,e,f}:Set Pt)⊆{d',e',f'}) :
    coneCommonFace a b c d e f⊆coneCommonFace a' b' c' d' e' f' := by
  classical
  have hg (q : Pt) (hq : q∈({a,b,c}:Set Pt)) :
      (if q∈({d,e,f}:Set Pt) then q else 0)∈coneCommonFace a' b' c' d' e' f' := by
    split_ifs with hm
    · exact faceSupport_common_generator a' b' c' d' e' f' q (Or.inr ⟨hs hq,ht hm⟩)
    · exact faceSupport_common_generator a' b' c' d' e' f' 0 (Or.inl rfl)
  rintro p ⟨A,B,C,hA,hB,hC,hp⟩
  rw [hp]
  convert faceSupport_cone_combination _ _ _ _ _ _ (hg a (by simp)) (hg b (by simp))
    (hg c (by simp)) A B C hA hB hC
  unfold coneCommonFace
  congr!

theorem meshKey_common_face_eq (a b c d e f a' b' c' d' e' f' : Pt)
    (hs : ({a,b,c}:Set Pt)={a',b',c'}) (ht : ({d,e,f}:Set Pt)={d',e',f'}) :
    coneCommonFace a b c d e f=coneCommonFace a' b' c' d' e' f' :=
  Set.Subset.antisymm (meshKey_common_face_subset a b c d e f a' b' c' d' e' f' hs.subset ht.subset)
    (meshKey_common_face_subset a' b' c' d' e' f' a b c d e f hs.symm.subset ht.symm.subset)

theorem meshKey_conforming_transport (a b c d e f a' b' c' d' e' f' : Pt)
    (hs : ({a,b,c}:Set Pt)={a',b',c'}) (ht : ({d,e,f}:Set Pt)={d',e',f'})
    (h : ConeTrianglesConforming a b c d e f) : ConeTrianglesConforming a' b' c' d' e' f' := by
  change nonnegativeThreeCone a' b' c' ∩ nonnegativeThreeCone d' e' f'=
    coneCommonFace a' b' c' d' e' f'
  rw [←meshKey_cone_eq a b c a' b' c' hs,←meshKey_cone_eq d e f d' e' f' ht,
    ←meshKey_common_face_eq a b c d e f a' b' c' d' e' f' hs ht]
  exact h

theorem actualFacetCone_of_proper (t : Pt×Pt×Pt)
    (h : ActualProperConeTriangle t.1 t.2.1 t.2.2) :
    actualFacetCone (actualFacetVertices t)=nonnegativeThreeCone t.1 t.2.1 t.2.2 := by
  have hs := (actualFacetRepresentative_spec (actualFacetVertices t) ⟨t,h,rfl⟩).2
  exact meshKey_cone_eq _ _ _ _ _ _ hs

structure ActualFiniteProperConformingCover where
  facets : Finset (Set Pt)
  proper : ∀S∈facets,ActualProperFacetKey S
  conforming : ∀S∈facets,∀T∈facets,
    ConeTrianglesConforming (actualFacetRepresentative S).1 (actualFacetRepresentative S).2.1
      (actualFacetRepresentative S).2.2 (actualFacetRepresentative T).1
      (actualFacetRepresentative T).2.1 (actualFacetRepresentative T).2.2
  cover : (⋃S∈facets,actualFacetCone S)=Set.univ

#print axioms actualFacetRepresentative_spec
#print axioms meshKey_conforming_transport
#print axioms actualFacetCone_of_proper
end
end Erdos1084.PaperBCompletion
