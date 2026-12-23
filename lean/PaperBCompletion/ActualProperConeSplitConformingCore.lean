import PaperBCompletion.ActualProperConeSplitSignedVertices
import PaperBCompletion.ActualProperConeSplitIntersections
import PaperBCompletion.ActualDartRegionInjectiveFaceSupport

/-! Literal common-vertex sibling conformance. Distinctness is derived from
actual parent/child independence, never supplied as a mesh premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem properSplit_literal_distinct (a b c : Pt) (h : LinearIndependent ℝ ![a,b,c]) :
    a≠b ∧ a≠c ∧ b≠c := by
  refine ⟨?_,?_,?_⟩
  · intro he
    have H := properSplit_coeff_zero a b c h 1 (-1) 0 (by simp [he])
    norm_num at H
  · intro he
    have H := properSplit_coeff_zero a b c h 1 0 (-1) (by simp [he])
    norm_num at H
  · intro he
    have H := properSplit_coeff_zero a b c h 0 1 (-1) (by simp [he])
    norm_num at H

theorem properSplit_commonFace_generator (a b c d e f q : Pt)
    (hq : q∈({a,b,c}:Set Pt)) (hr : q∈({d,e,f}:Set Pt)) :
    q∈coneCommonFace a b c d e f := by
  rcases hq with rfl|rfl|rfl
  · exact ⟨1,0,0,by norm_num,le_rfl,le_rfl,by simp [coneCommonFace,hr]⟩
  · exact ⟨0,1,0,le_rfl,by norm_num,le_rfl,by simp [coneCommonFace,hr]⟩
  · exact ⟨0,0,1,le_rfl,le_rfl,by norm_num,by simp [coneCommonFace,hr]⟩

theorem properSplit_commonFace_symm (a b c d e f : Pt) :
    coneCommonFace a b c d e f=coneCommonFace d e f a b c := by
  have H (a b c d e f : Pt) : coneCommonFace a b c d e f⊆coneCommonFace d e f a b c := by
    rintro p ⟨A,B,C,hA,hB,hC,hp⟩
    have hg (q : Pt) (hq : q∈({a,b,c}:Set Pt)) :
        (if q∈({d,e,f}:Set Pt) then q else 0)∈coneCommonFace d e f a b c := by
      split_ifs with hm
      · exact properSplit_commonFace_generator d e f a b c q hm hq
      · exact nonnegativeThreeCone_zero _ _ _
    rw [hp]
    convert faceSupport_cone_combination _ _ _ _ _ _ (hg a (by simp)) (hg b (by simp))
      (hg c (by simp)) A B C hA hB hC
    unfold coneCommonFace
    congr!
  exact Set.Subset.antisymm (H a b c d e f) (H d e f a b c)

theorem properSplit_conforming_refl (a b c : Pt) : ConeTrianglesConforming a b c a b c := by
  simp [ConeTrianglesConforming,coneCommonFace]

theorem properSplit_conforming_symm (a b c d e f : Pt)
    (h : ConeTrianglesConforming a b c d e f) : ConeTrianglesConforming d e f a b c := by
  rw [ConeTrianglesConforming,Set.inter_comm,show nonnegativeThreeCone a b c ∩
    nonnegativeThreeCone d e f=coneCommonFace a b c d e f from h,
    properSplit_commonFace_symm]

theorem properSplit_literal_two_pos_conforming (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : 0<L b) (hc : L c<0) :
    let x := planeEdgeCutPoint L a c
    let y := planeEdgeCutPoint L b c
    ConeTrianglesConforming a b x b x y ∧ ConeTrianglesConforming a b x c x y ∧
      ConeTrianglesConforming b x y c x y := by
  let x := planeEdgeCutPoint L a c
  let y := planeEdgeCutPoint L b c
  obtain ⟨h1,h2,h3⟩ := properSplit_two_pos_children L a b c h ha hb hc
  obtain ⟨hab,hac,hbc⟩ := properSplit_literal_distinct a b c h.independent
  obtain ⟨_,hax,hbx⟩ := properSplit_literal_distinct a b x h1.independent
  obtain ⟨_,hby,hxy⟩ := properSplit_literal_distinct b x y h2.independent
  obtain ⟨hcx,hcy,_⟩ := properSplit_literal_distinct c x y h3.independent
  have hay : a≠y := by
    intro he
    have H := planeEdgeCutPoint_on_plane L b c hb hc
    change L y=0 at H
    rw [←he] at H
    linarith
  obtain ⟨H1,H2,H3⟩ := actual_proper_split_two_pos_common_faces L a b c h ha hb hc
  change ConeTrianglesConforming a b x b x y ∧ ConeTrianglesConforming a b x c x y ∧
    ConeTrianglesConforming b x y c x y
  refine ⟨?_,?_,?_⟩
  · change _=coneCommonFace a b x b x y
    rw [H1]
    simpa [coneCommonFace,hab,hax,hay] using nonnegativeThreeCone_rotate b x 0
  · change _=coneCommonFace a b x c x y
    rw [H2]
    simpa [coneCommonFace,hac,hax,hay,hbc,hbx,hby] using nonnegativeThreeCone_swap_outer x 0 0
  · change _=coneCommonFace b x y c x y
    rw [H3]
    simpa [coneCommonFace,hbc,hbx,hby] using nonnegativeThreeCone_rotate x y 0

theorem properSplit_literal_zero_conforming (L : Pt →ₗ[ℝ] ℝ) (a b c : Pt)
    (h : ActualProperConeTriangle a b c) (ha : 0<L a) (hb : L b=0) (hc : L c<0) :
    ConeTrianglesConforming a b (planeEdgeCutPoint L a c) c b (planeEdgeCutPoint L a c) := by
  let x := planeEdgeCutPoint L a c
  obtain ⟨h1,_⟩ := properSplit_zero_children L a b c h ha hb hc
  obtain ⟨hab,hac,_⟩ := properSplit_literal_distinct a b c h.independent
  obtain ⟨_,hax,_⟩ := properSplit_literal_distinct a b x h1.independent
  have H := actual_proper_split_zero_common_face L a b c h ha hc
  change _=coneCommonFace a b x c b x
  rw [H]
  simpa [coneCommonFace,hac,hab,hax] using nonnegativeThreeCone_rotate b x 0

#print axioms properSplit_commonFace_symm
#print axioms properSplit_literal_two_pos_conforming
#print axioms properSplit_literal_zero_conforming
end
end Erdos1084.PaperBCompletion
