import PaperBCompletion.ActualWholeWalkCoarseLens

/-! Literal original face-dart lens income. The canonical edge times Bool
equivalence retains BOTH bridge sides; no embedded polygon or perimeter
admission is needed for this exact identity. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actualWholeWalk_sum_edge_sides_eq_face_darts (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) (f : ActualStarDart X o→ℝ) :
    (∑e : ActualSubdivisionOriginalEdge X o,
      ((if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e)
        then f (actualSubdivisionOriginalDart e) else 0)+
      (if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e).symm
        then f (actualSubdivisionOriginalDart e).symm else 0)))=
      ∑d : ActualWholeWalkFaceDart hX F,f d.val := by
  have H := (actualWholeWalkDartEquiv (X:=X) (o:=o)).sum_comp
    (fun d=>if F=actualDartRightRegion hX d then f d else 0)
  rw [Fintype.sum_prod_type] at H
  have HE : (∑e : ActualSubdivisionOriginalEdge X o,
      ((if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e)
        then f (actualSubdivisionOriginalDart e) else 0)+
      (if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e).symm
        then f (actualSubdivisionOriginalDart e).symm else 0)))=
      ∑d : ActualStarDart X o,if F=actualDartRightRegion hX d then f d else 0 := by
    simp only [Fintype.sum_bool,actualWholeWalkDartEquiv,Equiv.ofBijective_apply,
      actualWholeWalkOrientedDart,add_comm] at H ⊢
    convert H <;> first | rfl | (congr) | (split_ifs <;> rfl)
  rw [HE]
  calc
    _=∑d∈(Finset.univ : Finset (ActualStarDart X o)).filter
        (fun d=>F=actualDartRightRegion hX d),f d := by rw [Finset.sum_filter]
    _=_ := Finset.sum_subtype _
      (fun d=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) f

theorem actualWholeWalk_side_income_eq_dart_lenses (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) :
    actualRegionRShortSideIncome hX F=
      ∑d : ActualWholeWalkFaceDart hX F,
        lensClosed ⟪contactStarRay d.val.fst,contactStarRay d.val.snd⟫/2 := by
  rw [actualWholeWalk_side_income_weighted]
  calc
    _=∑e : ActualSubdivisionOriginalEdge X o,
        ((if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e)
          then lensClosed ⟪contactStarRay (actualSubdivisionOriginalDart e).fst,
            contactStarRay (actualSubdivisionOriginalDart e).snd⟫/2 else 0)+
        (if F=actualDartRightRegion hX (actualSubdivisionOriginalDart e).symm
          then lensClosed ⟪contactStarRay (actualSubdivisionOriginalDart e).symm.fst,
            contactStarRay (actualSubdivisionOriginalDart e).symm.snd⟫/2 else 0)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [actualWholeWalkEdgeWeight_cast,mul_add]
      have hsym : ⟪contactStarRay (actualSubdivisionOriginalDart e).symm.fst,
          contactStarRay (actualSubdivisionOriginalDart e).symm.snd⟫=
          ⟪contactStarRay (actualSubdivisionOriginalDart e).fst,
            contactStarRay (actualSubdivisionOriginalDart e).snd⟫ := real_inner_comm _ _
      simp only [mul_ite,mul_one,mul_zero,hsym]
    _=_ := actualWholeWalk_sum_edge_sides_eq_face_darts hX F
      (fun d=>lensClosed ⟪contactStarRay d.fst,contactStarRay d.snd⟫/2)

#print axioms actualWholeWalk_sum_edge_sides_eq_face_darts
#print axioms actualWholeWalk_side_income_eq_dart_lenses
end
end Erdos1084.PaperBCompletion
