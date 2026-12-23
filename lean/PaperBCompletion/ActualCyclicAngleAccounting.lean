import PaperBCompletion.ActualRegionGeometricEnvelope

/-! Every original cyclic gap is counted once, including full-turn
valence-one gaps and repeated genuine-region labels. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
open scoped BigOperators
noncomputable section

theorem actual_cyclic_gap_sum_of_positive {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (hn : 0<(orientedIncidentAngleSet u).card) :
    (∑ i : DartAngleIndex u, (dartCyclicSectorEnd u i-dartAngleIndexValue u i))=2*Real.pi := by
  let last : DartAngleIndex u := ⟨(orientedIncidentAngleSet u).card-1,by omega⟩
  have hend (i : DartAngleIndex u) : dartCyclicSectorEnd u i=
      dartAngleIndexValue u (dartNextAngleIndex i)+(if i=last then 2*Real.pi else 0) := by
    by_cases hs : i.val+1<(orientedIncidentAngleSet u).card
    · have hi : i≠last := by intro h;have H:=congrArg Fin.val h;dsimp only [last] at H;omega
      simp only [dartCyclicSectorEnd,if_pos hs,if_neg hi,add_zero]
    · have hi : i=last := Fin.ext (by dsimp only [last];omega)
      simp only [dartCyclicSectorEnd,if_neg hs,if_pos hi]
  have hp : (∑ i : DartAngleIndex u,dartAngleIndexValue u (dartNextAngleIndex i))=
      ∑ i : DartAngleIndex u,dartAngleIndexValue u i := by
    simp_rw [dartNextAngleIndex_eq_finRotate]
    exact Equiv.sum_comp (finRotate _) _
  simp_rw [hend]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hp]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem actual_cyclic_gap_sum {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) :
    (∑ i : DartAngleIndex u, (dartCyclicSectorEnd u i-dartAngleIndexValue u i))=
      if (orientedIncidentAngleSet u).card=0 then 0 else 2*Real.pi := by
  by_cases hz : (orientedIncidentAngleSet u).card=0
  · rw [if_pos hz]
    haveI : IsEmpty (DartAngleIndex u) :=
      ⟨fun i=>Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt hz)⟩
    simp
  · rw [if_neg hz]
    exact actual_cyclic_gap_sum_of_positive u (Nat.pos_of_ne_zero hz)

theorem actual_region_corner_angle_sum_nonneg {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) : 0≤actualRegionCornerAngleSum hX F := by
  apply Finset.sum_nonneg
  intro k _
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (sub_nonneg.mpr (dartCyclicSectorEnd_gt _ _).le)
    (by split_ifs <;> norm_num)

/-- Every gap occurrence contributes to its one constructed genuine region.
No orbit-map injectivity or geometric Euler identity is required. -/
theorem actual_region_corner_angle_sum_total {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) :
    letI := actualComplementaryFaceFintype (o:=o) hX
    (∑ F : ActualComplementaryFace X o,actualRegionCornerAngleSum hX F)=
      ∑ k : ActualRCapIndex X o,
        if (orientedIncidentAngleSet (actualRCapEnumeration X o k)).card=0 then 0 else 2*Real.pi := by
  letI := actualComplementaryFaceFintype (o:=o) hX
  unfold actualRegionCornerAngleSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  simpa only [←Finset.mul_sum,Finset.sum_ite_eq,Finset.mem_univ,ite_true,mul_one] using
    actual_cyclic_gap_sum (actualRCapEnumeration X o k)

#print axioms actual_cyclic_gap_sum
#print axioms actual_region_corner_angle_sum_nonneg
#print axioms actual_region_corner_angle_sum_total
end
end Erdos1084.PaperBCompletion
