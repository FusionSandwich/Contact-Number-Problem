import PaperBCompletion.ActualDartRegionInjectiveBoundaryConforming
import PaperBCompletion.ActualDartRegionInjectiveBoundaryCuts
import PaperBCompletion.ActualProperConeSplitConformingCore

/-! Cross-parent gluing for an actual strict plane cut. Old common faces are
exposed by constructed dual functionals. Their surviving new vertices reduce
to the same symmetric old-edge cut, whose conformance was proved separately.
The old parent conformance is an induction input, not a claim about the final
contact graph or a supplied mesh. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem boundaryCut_allowed_mono (L : Pt →ₗ[ℝ] ℝ) (S T : Set Pt) (hST : S⊆T) :
    properConeAllowedSignedVertices L S⊆properConeAllowedSignedVertices L T := by
  rintro p (hp|⟨u,hu,v,hv,hop,rfl⟩)
  · exact Or.inl (hST hp)
  · exact Or.inr ⟨u,hST hu,v,hST hv,hop,rfl⟩

theorem crossParent_conforming_over_pair (L : Pt →ₗ[ℝ] ℝ)
    (a b c d e f r s t u v w x y z : Pt)
    (hA : ActualProperConeTriangle a b c) (hB : ActualProperConeTriangle d e f)
    (hparents : ConeTrianglesConforming a b c d e f)
    (hpair : LinearIndependent ℝ ![r,s,t])
    (hcommon : ({a,b,c}:Set Pt)∩{d,e,f}⊆{r,s})
    (hsub1 : nonnegativeThreeCone u v w⊆nonnegativeThreeCone a b c)
    (hsub2 : nonnegativeThreeCone x y z⊆nonnegativeThreeCone d e f)
    (hg1 : ∀q∈({u,v,w}:Set Pt),q∈properConeAllowedSignedVertices L ({a,b,c}:Set Pt))
    (hg2 : ∀q∈({x,y,z}:Set Pt),q∈properConeAllowedSignedVertices L ({d,e,f}:Set Pt))
    (hs1 : nonnegativeThreeCone u v w⊆{p | 0≤L p} ∨ nonnegativeThreeCone u v w⊆{p | L p≤0})
    (hs2 : nonnegativeThreeCone x y z⊆{p | 0≤L p} ∨ nonnegativeThreeCone x y z⊆{p | L p≤0}) :
    ConeTrianglesConforming u v w x y z := by
  classical
  obtain ⟨M,hMn,hMv,hMf⟩ := faceSupport_common_face_exposed a b c d e f hA.independent
  obtain ⟨N,hNn,hNv,hNf⟩ := faceSupport_common_face_exposed d e f a b c hB.independent
  have hsetA : ({a,b,c}:Set Pt)∩{q | M q=0}=({a,b,c}:Set Pt)∩{d,e,f} := by
    ext q
    exact and_congr_right (fun hq=>(hMv q hq))
  have hsetB : ({d,e,f}:Set Pt)∩{q | N q=0}=({a,b,c}:Set Pt)∩{d,e,f} := by
    ext q
    constructor
    · rintro ⟨hq,hz⟩
      exact ⟨(hNv q hq).mp hz,hq⟩
    · rintro ⟨hq,hq'⟩
      exact ⟨hq',(hNv q hq').mpr hq⟩
  have hunitA : ∀q∈({a,b,c}:Set Pt),‖q‖=1 := by
    intro q hq;rcases hq with rfl|rfl|rfl
    · exact hA.norm_a
    · exact hA.norm_b
    · exact hA.norm_c
  have hunitB : ∀q∈({d,e,f}:Set Pt),‖q‖=1 := by
    intro q hq;rcases hq with rfl|rfl|rfl
    · exact hB.norm_a
    · exact hB.norm_b
    · exact hB.norm_c
  have hinnerA : ∀q∈({a,b,c}:Set Pt),∀q'∈({a,b,c}:Set Pt),0≤⟪q,q'⟫ := by
    intro q hq q' hq'
    exact properSplit_inner_cone_nonneg a b c q q' hA.inner_ab hA.inner_ac hA.inner_bc
      (faceSupport_generator_mem a b c q (Or.inr hq)) (faceSupport_generator_mem a b c q' (Or.inr hq'))
  have hinnerB : ∀q∈({d,e,f}:Set Pt),∀q'∈({d,e,f}:Set Pt),0≤⟪q,q'⟫ := by
    intro q hq q' hq'
    exact properSplit_inner_cone_nonneg d e f q q' hB.inner_ab hB.inner_ac hB.inner_bc
      (faceSupport_generator_mem d e f q (Or.inr hq)) (faceSupport_generator_mem d e f q' (Or.inr hq'))
  have hvertA : ∀q∈({a,b,c}:Set Pt),0≤M q := by
    intro q hq;exact hMn q (faceSupport_generator_mem a b c q (Or.inr hq))
  have hvertB : ∀q∈({d,e,f}:Set Pt),0≤N q := by
    intro q hq;exact hNn q (faceSupport_generator_mem d e f q (Or.inr hq))
  have hlocalA (q : Pt) (hq : q∈properConeAllowedSignedVertices L ({a,b,c}:Set Pt)) (hz : M q=0) :
      q∈properConeAllowedSignedVertices L ({r,s}:Set Pt) := by
    have H := boundaryCut_allowed_localizes L M ({a,b,c}:Set Pt) hunitA hinnerA hvertA q hq hz
    rw [hsetA] at H
    exact boundaryCut_allowed_mono L _ _ hcommon H
  have hlocalB (q : Pt) (hq : q∈properConeAllowedSignedVertices L ({d,e,f}:Set Pt)) (hz : N q=0) :
      q∈properConeAllowedSignedVertices L ({r,s}:Set Pt) := by
    have H := boundaryCut_allowed_localizes L N ({d,e,f}:Set Pt) hunitB hinnerB hvertB q hq hz
    rw [hsetB] at H
    exact boundaryCut_allowed_mono L _ _ hcommon H
  have hnnA (q : Pt) (hq : q∈({u,v,w}:Set Pt)) : 0≤M q :=
    hMn q (hsub1 (faceSupport_generator_mem u v w q (Or.inr hq)))
  have hnnB (q : Pt) (hq : q∈({x,y,z}:Set Pt)) : 0≤N q :=
    hNn q (hsub2 (faceSupport_generator_mem x y z q (Or.inr hq)))
  have hmaskA (q : Pt) (hq : q∈({u,v,w}:Set Pt)) :
      coneClipZeroGenerator M q=0 ∨ coneClipZeroGenerator M q∈properConeAllowedSignedVertices L ({r,s}:Set Pt) := by
    unfold coneClipZeroGenerator;split_ifs with hz
    · exact Or.inr (hlocalA q (hg1 q hq) hz)
    · exact Or.inl rfl
  have hmaskB (q : Pt) (hq : q∈({x,y,z}:Set Pt)) :
      coneClipZeroGenerator N q=0 ∨ coneClipZeroGenerator N q∈properConeAllowedSignedVertices L ({r,s}:Set Pt) := by
    unfold coneClipZeroGenerator;split_ifs with hz
    · exact Or.inr (hlocalB q (hg2 q hq) hz)
    · exact Or.inl rfl
  have hzeroA : nonnegativeThreeCone (coneClipZeroGenerator M u) (coneClipZeroGenerator M v)
      (coneClipZeroGenerator M w)⊆nonnegativeThreeCone u v w := by
    rw [←faceSupport_zero_face M u v w (hnnA u (by simp)) (hnnA v (by simp)) (hnnA w (by simp))]
    exact Set.inter_subset_left
  have hzeroB : nonnegativeThreeCone (coneClipZeroGenerator N x) (coneClipZeroGenerator N y)
      (coneClipZeroGenerator N z)⊆nonnegativeThreeCone x y z := by
    rw [←faceSupport_zero_face N x y z (hnnB x (by simp)) (hnnB y (by simp)) (hnnB z (by simp))]
    exact Set.inter_subset_left
  have hmaskSideA : nonnegativeThreeCone (coneClipZeroGenerator M u) (coneClipZeroGenerator M v)
      (coneClipZeroGenerator M w)⊆{p | 0≤L p} ∨
      nonnegativeThreeCone (coneClipZeroGenerator M u) (coneClipZeroGenerator M v)
      (coneClipZeroGenerator M w)⊆{p | L p≤0} := by
    rcases hs1 with H|H
    · exact Or.inl (hzeroA.trans H)
    · exact Or.inr (hzeroA.trans H)
  have hmaskSideB : nonnegativeThreeCone (coneClipZeroGenerator N x) (coneClipZeroGenerator N y)
      (coneClipZeroGenerator N z)⊆{p | 0≤L p} ∨
      nonnegativeThreeCone (coneClipZeroGenerator N x) (coneClipZeroGenerator N y)
      (coneClipZeroGenerator N z)⊆{p | L p≤0} := by
    rcases hs2 with H|H
    · exact Or.inl (hzeroB.trans H)
    · exact Or.inr (hzeroB.trans H)
  apply faceSupport_restrict_conforming u v w x y z M N
    (hnnA u (by simp)) (hnnA v (by simp)) (hnnA w (by simp))
    (hnnB x (by simp)) (hnnB y (by simp)) (hnnB z (by simp))
  · intro p hp
    have H : p∈coneCommonFace a b c d e f := by
      rw [←hparents];exact ⟨hsub1 hp.1,hsub2 hp.2⟩
    have H' : p∈coneCommonFace d e f a b c := by
      rw [properSplit_commonFace_symm];exact H
    exact ⟨((Set.ext_iff.mp hMf p).mp H).2,((Set.ext_iff.mp hNf p).mp H').2⟩
  · apply boundaryPair_conforming_of_halfspaces L r s t hpair _ _ _ _ _ _ _ _ hmaskSideA hmaskSideB
    · intro q hq;rcases hq with rfl|rfl|rfl
      · exact hmaskA u (by simp)
      · exact hmaskA v (by simp)
      · exact hmaskA w (by simp)
    · intro q hq;rcases hq with rfl|rfl|rfl
      · exact hmaskB x (by simp)
      · exact hmaskB y (by simp)
      · exact hmaskB z (by simp)

#print axioms crossParent_conforming_over_pair
end
end Erdos1084.PaperBCompletion
