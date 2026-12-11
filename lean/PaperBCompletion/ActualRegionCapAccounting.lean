import PaperBCompletion.ActualComplementaryFinite
import PaperBCompletion.ActualGlobalHoleAdmissionGeometry

/-! Exact cap inclusion-exclusion RESTRICTED to a genuine actual region.
All original contact caps and each unordered pair are retained. No sector
measure, half-lens assignment, Euler relation or favorable price is assumed. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators RealInnerProductSpace
noncomputable section

def actualRegionRCapPairLensSum {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) : ℝ :=
  finiteCapPairSum solidAngle (fun i : ActualRCapIndex X o =>
    F.val ∩ actualRCap (actualRCapEnumeration X o i))

theorem actual_region_R_free_exact_account {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val ∩ actualRFree X o) = solidAngle.real F.val-
      (∑ i : ActualRCapIndex X o,
        solidAngle.real (F.val ∩ actualRCap (actualRCapEnumeration X o i)))+
      actualRegionRCapPairLensSum F := by
  let A : ActualRCapIndex X o → Set UnitDirections :=
    fun i => F.val ∩ actualRCap (actualRCapEnumeration X o i)
  have hF : MeasurableSet F.val := (actualComplementaryFace_isOpen F).measurableSet
  have hM : ∀ i, MeasurableSet (A i) := fun i =>
    hF.inter (unitCap_isClosed _ _).measurableSet
  have hT : ∀ i j k, i≠j → i≠k → j≠k → solidAngle (A i ∩ A j ∩ A k)=0 := by
    intro i j k hij hik hjk
    apply measure_mono_null (t:=actualRCap (actualRCapEnumeration X o i) ∩
      actualRCap (actualRCapEnumeration X o j) ∩ actualRCap (actualRCapEnumeration X o k))
    · intro p hp
      exact ⟨⟨hp.1.1.2,hp.1.2.2⟩,hp.2.2⟩
    · exact actual_R_triple_null hX _ _ _
        (fun h => hij ((actualRCapEnumeration X o).injective h))
        (fun h => hik ((actualRCapEnumeration X o).injective h))
        (fun h => hjk ((actualRCapEnumeration X o).injective h))
  have H := finite_union_null_triples_account solidAngle _ A hM hT
  have hU : (⋃ i, A i)=F.val ∩ actualRCapUnion X o := by
    change (⋃ i, F.val ∩ actualRCap (actualRCapEnumeration X o i))=_
    rw [←actual_R_cap_enumerated_union X o,Set.inter_iUnion]
  change (solidAngle (⋃ i, A i)).toReal+actualRegionRCapPairLensSum F=
    ∑ i : ActualRCapIndex X o, solidAngle.real (F.val ∩ actualRCap (actualRCapEnumeration X o i)) at H
  rw [hU] at H
  change solidAngle.real (F.val ∩ actualRCapUnion X o)+actualRegionRCapPairLensSum F=
    ∑ i : ActualRCapIndex X o, solidAngle.real (F.val ∩ actualRCap (actualRCapEnumeration X o i)) at H
  have HP := finite_measure_union_real solidAngle (F.val ∩ actualRCapUnion X o)
    (F.val ∩ actualRFree X o) (hF.inter (actual_RFree_measurable X o))
  have hu : (F.val ∩ actualRCapUnion X o) ∪ (F.val ∩ actualRFree X o)=F.val := by
    ext p
    simp only [Set.mem_union,Set.mem_inter_iff,actualRFree,Set.mem_compl_iff]
    tauto
  have he : (F.val ∩ actualRCapUnion X o) ∩ (F.val ∩ actualRFree X o)=∅ := by
    ext p
    simp only [Set.mem_inter_iff,actualRFree,Set.mem_compl_iff,Set.mem_empty_iff_false]
    tauto
  rw [hu,he,measure_empty,ENNReal.toReal_zero,add_zero] at HP
  change solidAngle.real F.val=solidAngle.real (F.val ∩ actualRCapUnion X o)+
    solidAngle.real (F.val ∩ actualRFree X o) at HP
  linarith only [H,HP]

#print axioms actual_region_R_free_exact_account
end
end Erdos1084.PaperBCompletion
