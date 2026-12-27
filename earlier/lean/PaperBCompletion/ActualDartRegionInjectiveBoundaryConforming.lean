import PaperBCompletion.ActualDartRegionInjectivePairCuts
import PaperBCompletion.ActualDartRegionInjectiveRestrictedFaces

/-! Conformance on a shared old edge is derived from the actual symmetric
cut, independence, and closed cutting halfspaces. There is no boundary
conformance or favorable overlap premise in the theorem. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem boundaryPair_positive_conforming (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) (u v w x y z : Pt)
    (hg1 : ∀q∈({u,v,w}:Set Pt),q=0 ∨ q∈properConeAllowedSignedVertices L ({a,b}:Set Pt))
    (hg2 : ∀q∈({x,y,z}:Set Pt),q=0 ∨ q∈properConeAllowedSignedVertices L ({a,b}:Set Pt))
    (hs1 : nonnegativeThreeCone u v w⊆{p | 0≤L p})
    (hs2 : nonnegativeThreeCone x y z⊆{p | 0≤L p}) :
    ConeTrianglesConforming u v w x y z := by
  obtain ⟨R,hR,hmem⟩ := pairCut_positive_container L a b c h
  have h1 (q : Pt) (hq : q∈({u,v,w}:Set Pt)) : q=0 ∨ q∈Set.range R := by
    rcases hg1 q hq with hz|hm
    · exact Or.inl hz
    · exact Or.inr (hmem q hm (hs1 (faceSupport_generator_mem u v w q (Or.inr hq))))
  have h2 (q : Pt) (hq : q∈({x,y,z}:Set Pt)) : q=0 ∨ q∈Set.range R := by
    rcases hg2 q hq with hz|hm
    · exact Or.inl hz
    · exact Or.inr (hmem q hm (hs2 (faceSupport_generator_mem x y z q (Or.inr hq))))
  exact faceSupport_common_container R hR u v w x y z (h1 u (by simp)) (h1 v (by simp))
    (h1 w (by simp)) (h2 x (by simp)) (h2 y (by simp)) (h2 z (by simp))

theorem boundaryPair_mixed_conforming (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) (u v w x y z : Pt)
    (hg1 : ∀q∈({u,v,w}:Set Pt),q=0 ∨ q∈properConeAllowedSignedVertices L ({a,b}:Set Pt))
    (hg2 : ∀q∈({x,y,z}:Set Pt),q=0 ∨ q∈properConeAllowedSignedVertices L ({a,b}:Set Pt))
    (hs1 : nonnegativeThreeCone u v w⊆{p | 0≤L p})
    (hs2 : nonnegativeThreeCone x y z⊆{p | L p≤0}) :
    ConeTrianglesConforming u v w x y z := by
  classical
  obtain ⟨R,hR,hmem⟩ := pairCut_positive_container L a b c h
  have h1 (q : Pt) (hq : q∈({u,v,w}:Set Pt)) : 0≤L q :=
    hs1 (faceSupport_generator_mem u v w q (Or.inr hq))
  have h2 (q : Pt) (hq : q∈({x,y,z}:Set Pt)) : 0≤(-L) q := by
    exact neg_nonneg.mpr (hs2 (faceSupport_generator_mem x y z q (Or.inr hq)))
  have hz1 (q : Pt) (hq : q∈({u,v,w}:Set Pt)) :
      coneClipZeroGenerator L q=0 ∨ coneClipZeroGenerator L q∈Set.range R := by
    unfold coneClipZeroGenerator
    split_ifs with hz
    · rcases hg1 q hq with hq0|hqa
      · exact Or.inl hq0
      · exact Or.inr (hmem q hqa (by simp [hz]))
    · exact Or.inl rfl
  have hz2 (q : Pt) (hq : q∈({x,y,z}:Set Pt)) :
      coneClipZeroGenerator (-L) q=0 ∨ coneClipZeroGenerator (-L) q∈Set.range R := by
    unfold coneClipZeroGenerator
    split_ifs with hz
    · rcases hg2 q hq with hq0|hqa
      · exact Or.inl hq0
      · have hLq : L q=0 := by simpa using hz
        exact Or.inr (hmem q hqa (by simp [hLq]))
    · exact Or.inl rfl
  apply faceSupport_restrict_conforming u v w x y z L (-L)
    (h1 u (by simp)) (h1 v (by simp)) (h1 w (by simp))
    (h2 x (by simp)) (h2 y (by simp)) (h2 z (by simp))
  · intro p hp
    have hLp := hs1 hp.1
    have hLp' := hs2 hp.2
    change 0≤L p at hLp
    change L p≤0 at hLp'
    have hz : L p=0 := le_antisymm hLp' hLp
    exact ⟨hz,by simp [hz]⟩
  · exact faceSupport_common_container R hR _ _ _ _ _ _ (hz1 u (by simp)) (hz1 v (by simp))
      (hz1 w (by simp)) (hz2 x (by simp)) (hz2 y (by simp)) (hz2 z (by simp))

theorem boundaryPair_conforming_of_halfspaces (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : LinearIndependent ℝ ![a,b,c]) (u v w x y z : Pt)
    (hg1 : ∀q∈({u,v,w}:Set Pt),q=0 ∨ q∈properConeAllowedSignedVertices L ({a,b}:Set Pt))
    (hg2 : ∀q∈({x,y,z}:Set Pt),q=0 ∨ q∈properConeAllowedSignedVertices L ({a,b}:Set Pt))
    (hs1 : nonnegativeThreeCone u v w⊆{p | 0≤L p} ∨ nonnegativeThreeCone u v w⊆{p | L p≤0})
    (hs2 : nonnegativeThreeCone x y z⊆{p | 0≤L p} ∨ nonnegativeThreeCone x y z⊆{p | L p≤0}) :
    ConeTrianglesConforming u v w x y z := by
  have hg1' : ∀q∈({u,v,w}:Set Pt),q=0 ∨ q∈properConeAllowedSignedVertices (-L) ({a,b}:Set Pt) := by
    simpa only [properSplit_signed_allowed_neg] using hg1
  have hg2' : ∀q∈({x,y,z}:Set Pt),q=0 ∨ q∈properConeAllowedSignedVertices (-L) ({a,b}:Set Pt) := by
    simpa only [properSplit_signed_allowed_neg] using hg2
  rcases hs1 with hp1|hn1 <;> rcases hs2 with hp2|hn2
  · exact boundaryPair_positive_conforming L a b c h u v w x y z hg1 hg2 hp1 hp2
  · exact boundaryPair_mixed_conforming L a b c h u v w x y z hg1 hg2 hp1 hn2
  · exact boundaryPair_mixed_conforming (-L) a b c h u v w x y z hg1' hg2'
      (by simpa only [LinearMap.neg_apply,neg_nonneg] using hn1)
      (by simpa only [LinearMap.neg_apply,neg_nonpos] using hp2)
  · exact boundaryPair_positive_conforming (-L) a b c h u v w x y z hg1' hg2'
      (by simpa only [LinearMap.neg_apply,neg_nonneg] using hn1)
      (by simpa only [LinearMap.neg_apply,neg_nonneg] using hn2)

#print axioms boundaryPair_positive_conforming
#print axioms boundaryPair_mixed_conforming
#print axioms boundaryPair_conforming_of_halfspaces
end
end Erdos1084.PaperBCompletion
