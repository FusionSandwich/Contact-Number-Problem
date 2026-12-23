import PaperBCompletion.ActualDartRegionInjectiveExposedFaces

/-! Restricting children to derived exposed old faces preserves the literal
common-vertex conclusion. This gluing lemma keeps every original child ray;
only zero coefficients on a proved supporting face are suppressed. -/
namespace Erdos1084.PaperBCompletion
open Set
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem faceSupport_common_generator (a b c d e f q : V)
    (hq : q=0 ∨ (q∈({a,b,c}:Set V) ∧ q∈({d,e,f}:Set V))) :
    q∈coneCommonFace a b c d e f := by
  classical
  change q∈nonnegativeThreeCone _ _ _
  rcases hq with rfl | ⟨hq,hr⟩
  · exact nonnegativeThreeCone_zero _ _ _
  · rcases hq with rfl|rfl|rfl
    · exact ⟨1,0,0,by norm_num,le_rfl,le_rfl,by simp [hr]⟩
    · exact ⟨0,1,0,le_rfl,by norm_num,le_rfl,by simp [hr]⟩
    · exact ⟨0,0,1,le_rfl,le_rfl,by norm_num,by simp [hr]⟩

theorem faceSupport_common_face_subset (a b c d e f : V) :
    coneCommonFace a b c d e f⊆nonnegativeThreeCone a b c ∩ nonnegativeThreeCone d e f := by
  classical
  rintro p ⟨A,B,C,hA,hB,hC,hp⟩
  have hleft (q : V) (hq : q∈({a,b,c}:Set V)) :
      (if q∈({d,e,f}:Set V) then q else 0)∈nonnegativeThreeCone a b c := by
    split_ifs
    · exact faceSupport_generator_mem a b c q (Or.inr hq)
    · exact nonnegativeThreeCone_zero a b c
  have hright (q : V) :
      (if q∈({d,e,f}:Set V) then q else 0)∈nonnegativeThreeCone d e f := by
    split_ifs with hm
    · exact faceSupport_generator_mem d e f q (Or.inr hm)
    · exact nonnegativeThreeCone_zero d e f
  rw [hp]
  exact ⟨faceSupport_cone_combination a b c _ _ _ (hleft a (by simp))
    (hleft b (by simp)) (hleft c (by simp)) A B C hA hB hC,
    faceSupport_cone_combination d e f _ _ _ (hright a) (hright b) (hright c) A B C hA hB hC⟩

theorem faceSupport_common_face_masks (a b c d e f : V) (F G : V→V)
    (hF : ∀q,F q=0 ∨ F q=q) (hG : ∀q,G q=0 ∨ G q=q) :
    coneCommonFace (F a) (F b) (F c) (G d) (G e) (G f)⊆coneCommonFace a b c d e f := by
  classical
  have hother (q : V) (hq : q∈({G d,G e,G f}:Set V)) : q=0 ∨ q∈({d,e,f}:Set V) := by
    rcases hq with rfl|rfl|rfl
    · rcases hG d with h|h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · rcases hG e with h|h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · rcases hG f with h|h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
  have hmem (q : V) (hq : q∈({a,b,c}:Set V)) :
      (if F q∈({G d,G e,G f}:Set V) then F q else 0)∈coneCommonFace a b c d e f := by
    split_ifs with hm
    · rcases hF q with hz|he
      · rw [hz]
        exact faceSupport_common_generator a b c d e f 0 (Or.inl rfl)
      · rcases hother (F q) hm with hz|ho
        · rw [hz]
          exact faceSupport_common_generator a b c d e f 0 (Or.inl rfl)
        · exact faceSupport_common_generator a b c d e f (F q)
            (Or.inr ⟨by simpa only [he] using hq,ho⟩)
    · exact faceSupport_common_generator a b c d e f 0 (Or.inl rfl)
  rintro p ⟨A,B,C,hA,hB,hC,hp⟩
  rw [hp]
  exact faceSupport_cone_combination _ _ _ _ _ _ (hmem a (by simp)) (hmem b (by simp))
    (hmem c (by simp)) A B C hA hB hC

theorem faceSupport_restrict_conforming (a b c d e f : V) (M N : V →ₗ[ℝ] ℝ)
    (ha : 0≤M a) (hb : 0≤M b) (hc : 0≤M c)
    (hd : 0≤N d) (he : 0≤N e) (hf : 0≤N f)
    (hshared : ∀p∈nonnegativeThreeCone a b c ∩ nonnegativeThreeCone d e f,M p=0 ∧ N p=0)
    (hfaces : ConeTrianglesConforming (coneClipZeroGenerator M a) (coneClipZeroGenerator M b)
      (coneClipZeroGenerator M c) (coneClipZeroGenerator N d) (coneClipZeroGenerator N e)
      (coneClipZeroGenerator N f)) : ConeTrianglesConforming a b c d e f := by
  classical
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨hMp,hNp⟩ := hshared p hp
    have hleft : p∈nonnegativeThreeCone (coneClipZeroGenerator M a) (coneClipZeroGenerator M b)
        (coneClipZeroGenerator M c) := by
      rw [←faceSupport_zero_face M a b c ha hb hc]
      exact ⟨hp.1,hMp⟩
    have hright : p∈nonnegativeThreeCone (coneClipZeroGenerator N d) (coneClipZeroGenerator N e)
        (coneClipZeroGenerator N f) := by
      rw [←faceSupport_zero_face N d e f hd he hf]
      exact ⟨hp.2,hNp⟩
    have hcommon := (Set.ext_iff.mp hfaces p).mp ⟨hleft,hright⟩
    apply faceSupport_common_face_masks a b c d e f (coneClipZeroGenerator M)
      (coneClipZeroGenerator N) _ _ hcommon
    all_goals intro q;unfold coneClipZeroGenerator;split_ifs <;> simp
  · exact faceSupport_common_face_subset a b c d e f

#print axioms faceSupport_common_face_masks
#print axioms faceSupport_restrict_conforming
end
end Erdos1084.PaperBCompletion
