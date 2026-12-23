import PaperBCompletion.ActualRegionCapAccounting

/-! Genuine-region cap accounting keeps exactly ONE copy of every original
unordered short edge. Nonshort intersections are proved null locally; the
remaining restricted lens measures are not replaced by assumed half areas. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section

theorem actual_region_R_pair_null_of_not_short {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) (u v : ContactStarVertex X o)
    (hadj : ¬(contactShortGraph X o).Adj u v) (hne : u≠v) :
    solidAngle (F.val ∩ actualRCap u ∩ actualRCap v)=0 := by
  apply measure_mono_null (t:=actualRCap u ∩ actualRCap v)
  · intro p hp
    exact ⟨hp.1.2,hp.2⟩
  · exact actual_R_pair_null_of_not_short u v hadj hne

theorem actual_region_R_pair_sum_short_edges {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) :
    actualRegionRCapPairLensSum F = ∑ p ∈ actualRShortPairs X o,
      solidAngle.real (F.val ∩ actualRCap (actualRCapEnumeration X o p.1) ∩
        actualRCap (actualRCapEnumeration X o p.2)) := by
  unfold actualRegionRCapPairLensSum finiteCapPairSum actualRShortPairs
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : (F.val ∩ actualRCap (actualRCapEnumeration X o i)) ∩
      (F.val ∩ actualRCap (actualRCapEnumeration X o j)) =
      F.val ∩ actualRCap (actualRCapEnumeration X o i) ∩ actualRCap (actualRCapEnumeration X o j) := by
    ext p
    simp only [Set.mem_inter_iff]
    tauto
  rw [he]
  by_cases hij : i<j
  · have hne : actualRCapEnumeration X o i≠actualRCapEnumeration X o j :=
      fun h => (ne_of_lt hij) ((actualRCapEnumeration X o).injective h)
    by_cases hadj : (contactShortGraph X o).Adj (actualRCapEnumeration X o i) (actualRCapEnumeration X o j)
    · simp only [hij,hadj,and_self,ite_true,Measure.real]
    · have H := actual_region_R_pair_null_of_not_short F _ _ hadj hne
      simp only [hij,hadj,and_false,ite_true,ite_false,Measure.real,H,ENNReal.toReal_zero]
  · simp only [hij,false_and,ite_false]

theorem actual_region_R_free_short_edge_identity {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val ∩ actualRFree X o)=solidAngle.real F.val-
      (∑ i : ActualRCapIndex X o,
        solidAngle.real (F.val ∩ actualRCap (actualRCapEnumeration X o i)))+
      ∑ p ∈ actualRShortPairs X o,
        solidAngle.real (F.val ∩ actualRCap (actualRCapEnumeration X o p.1) ∩
          actualRCap (actualRCapEnumeration X o p.2)) := by
  rw [actual_region_R_free_exact_account hX,actual_region_R_pair_sum_short_edges]

#print axioms actual_region_R_pair_null_of_not_short
#print axioms actual_region_R_pair_sum_short_edges
#print axioms actual_region_R_free_short_edge_identity
end
end Erdos1084.PaperBCompletion
