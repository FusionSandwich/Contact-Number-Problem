import PaperBCompletion.ActualDartRegionInjectiveCrossParent

/-! Distinct literal parent facets have a common face in at most two old
rays. Consequently the actual signed-cut child packets glue across parents.
This proves the cross-parent induction step, not an orbit-face bijection. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem crossParent_common_pair (a b c d e f : Pt)
    (hA : LinearIndependent ℝ ![a,b,c]) (hB : LinearIndependent ℝ ![d,e,f])
    (hne : ({a,b,c}:Set Pt)≠{d,e,f}) :
    ∃r s t : Pt,LinearIndependent ℝ ![r,s,t] ∧
      ({a,b,c}:Set Pt)∩{d,e,f}⊆{r,s} := by
  classical
  by_cases ha : a∈({d,e,f}:Set Pt)
  · by_cases hb : b∈({d,e,f}:Set Pt)
    · have hc : c∉({d,e,f}:Set Pt) := by
        intro hc
        obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct a b c hA
        obtain ⟨hde,hdf,hef⟩ := properSplit_literal_distinct d e f hB
        have hsub : ({a,b,c}:Finset Pt)⊆{d,e,f} := by
          intro q hq
          have Hq : q∈({a,b,c}:Set Pt) := by simpa using hq
          change q=a ∨ q=b ∨ q=c at Hq
          rcases Hq with Hq|Hq|Hq
          · simpa [Hq] using ha
          · simpa [Hq] using hb
          · simpa [Hq] using hc
        have hcardA : ({a,b,c}:Finset Pt).card=3 := by simp [hab,hac,hbc]
        have hcardB : ({d,e,f}:Finset Pt).card=3 := by simp [hde,hdf,hef]
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcardA,hcardB])
        apply hne
        simpa using congrArg (fun S : Finset Pt=>(S:Set Pt)) heq
      refine ⟨a,b,c,hA,?_⟩
      rintro q ⟨hq,hr⟩
      change q=a ∨ q=b ∨ q=c at hq
      rcases hq with hq|hq|hq
      · simp [hq]
      · simp [hq]
      · exact (hc (by simpa only [hq] using hr)).elim
    · refine ⟨a,c,b,properSplit_li_swap_last a b c hA,?_⟩
      rintro q ⟨hq,hr⟩
      change q=a ∨ q=b ∨ q=c at hq
      rcases hq with hq|hq|hq
      · simp [hq]
      · exact (hb (by simpa only [hq] using hr)).elim
      · simp [hq]
  · refine ⟨b,c,a,properSplit_li_swap_last b a c (properSplit_li_swap_first a b c hA),?_⟩
    rintro q ⟨hq,hr⟩
    change q=a ∨ q=b ∨ q=c at hq
    rcases hq with hq|hq|hq
    · exact (ha (by simpa only [hq] using hr)).elim
    · simp [hq]
    · simp [hq]

theorem crossParent_refinement_conforming (L : Pt →ₗ[ℝ] ℝ)
    (a b c d e f u v w x y z : Pt)
    (hA : ActualProperConeTriangle a b c) (hB : ActualProperConeTriangle d e f)
    (hparents : ConeTrianglesConforming a b c d e f)
    (hne : ({a,b,c}:Set Pt)≠{d,e,f})
    (hsub1 : nonnegativeThreeCone u v w⊆nonnegativeThreeCone a b c)
    (hsub2 : nonnegativeThreeCone x y z⊆nonnegativeThreeCone d e f)
    (hg1 : ∀q∈({u,v,w}:Set Pt),q∈properConeAllowedSignedVertices L ({a,b,c}:Set Pt))
    (hg2 : ∀q∈({x,y,z}:Set Pt),q∈properConeAllowedSignedVertices L ({d,e,f}:Set Pt))
    (hs1 : nonnegativeThreeCone u v w⊆{p | 0≤L p} ∨ nonnegativeThreeCone u v w⊆{p | L p≤0})
    (hs2 : nonnegativeThreeCone x y z⊆{p | 0≤L p} ∨ nonnegativeThreeCone x y z⊆{p | L p≤0}) :
    ConeTrianglesConforming u v w x y z := by
  obtain ⟨r,s,t,hpair,hcommon⟩ := crossParent_common_pair a b c d e f hA.independent hB.independent hne
  exact crossParent_conforming_over_pair L a b c d e f r s t u v w x y z
    hA hB hparents hpair hcommon hsub1 hsub2 hg1 hg2 hs1 hs2

#print axioms crossParent_common_pair
#print axioms crossParent_refinement_conforming
end
end Erdos1084.PaperBCompletion
