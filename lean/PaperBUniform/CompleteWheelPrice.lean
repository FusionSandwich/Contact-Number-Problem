import PaperBUniform.CompleteWheelPanelTransfer
import PaperBUniform.SixCompleteWheelGeometry
import PaperBUniform.MarkedSingleRim
import PaperBUniform.WheelCreditSubsum
import PaperBCompletion.ActualProperTriangleMeasureAngles

/-! The two complete wheel bills. A single distortion gives four equal
gaps and a fifth gap determined by the full turn. In the other case the
stronger wheel credit pays for the unpaid exposure of the general wheel. -/
namespace Erdos1084.PaperBUniform

open Finset Chain3D Chain3D.PaperB PaperBCompletion
open Classical
open scoped BigOperators RealInnerProductSpace

noncomputable section

def sortedCompleteWheelFan {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ)) :
    ActualClosedWheelFan :=
  contactStarClosedWheelFan hX (actualSortedWheelSites hX u d)
    (fun i => (actualFiveNeighborEquiv hX u d i).property)
    hrim (actual_five_neighbor_fan_closed hX u d)

theorem sorted_complete_wheel_single_gap_table {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ))
    (hc : (sortedCompleteWheelFan hX u d hrim).distortionCount = 1) :
    ∃ j : Fin 5, ∀ i, fivePositiveGap (sortedWheelBearing hX u d) i =
      if i = j then 2*Real.pi-4*Real.arccos (1/3:ℝ) else Real.arccos (1/3:ℝ) := by
  classical
  let F := sortedCompleteWheelFan hX u d hrim
  let g := fivePositiveGap (sortedWheelBearing hX u d)
  let t := Real.arccos (1/3 : ℝ)
  obtain ⟨j,hsp,hr,_⟩ := closed_wheel_single_distortion_shape F hc
  have H (i : Fin 5) (hne : i ≠ j) : g i = t := by
    have hs (k : Fin 5) : ⟪contactStarRay u,sortedWheelRay hX u d k⟫ = 1/2 := hsp k
    have hr' : ⟪sortedWheelRay hX u d i,sortedWheelRay hX u d (i+1)⟫ = 1/2 := hr i hne
    have hv (k : Fin 5) : ‖sortedWheelRay hX u d k‖ = 1 := contactStarRay_norm _
    unfold g t
    rw [sorted_wheel_gap_eq_actual_angle,actual_unit_triangle_angle_eq_corner _ _ _
      (contactStarRay_norm u) (hv i) (hv (i+1)),hs i,hs (i+1),hr']
    unfold triangleCornerAngle triangleAngleCos triangleAngleDen
    rw [Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 1 - (1/2)^2)]
    norm_num
  have hrest : (∑ i ∈ (univ : Finset (Fin 5)).erase j, g i) = 4*t := by
    calc
      _ = ∑ _i ∈ (univ : Finset (Fin 5)).erase j, t :=
        Finset.sum_congr rfl (fun i hi => H i (Finset.mem_erase.mp hi).1)
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j),nsmul_eq_mul]
  have hsum := Finset.sum_erase_add (univ : Finset (Fin 5)) g (Finset.mem_univ j)
  rw [hrest,five_positive_gap_sum] at hsum
  have hj : g j = 2*Real.pi-4*t := by linarith only [hsum]
  refine ⟨j,fun i => ?_⟩
  split_ifs with h
  · subst i
    exact hj
  · exact H i h

theorem uniform_paid_complete_wheel_from_exposure {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDegree X o = 6)
    (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ))
    (hOne : (sortedCompleteWheelFan hX u d hrim).distortionCount = 1 →
      actualContactArea X o ≤ 6*1.89035)
    (hMany : (sortedCompleteWheelFan hX u d hrim).distortionCount ≠ 1 →
      actualContactArea X o ≤ 6*1.898) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  classical
  let v := actualSortedWheelSites hX u d
  have hsp (i : Fin 5) : (contactShortGraph X o).Adj (v 0) (v i.succ) :=
    (actualFiveNeighborEquiv hX u d i).property
  have hclosed := actual_five_neighbor_fan_closed hX u d
  let P := wheelOriginalOrderedPairs v
  have hE : P ⊆ eligibleEndpointPairs X := wheel_ordered_pairs_eligible v ho hsp hrim
  have hIncome : endpointCreditSum X o P ≤ commonContactIncome X o := by
    rw [commonContactIncome_eq_pair_sum X o]
    exact endpointCreditSum_mono hE (fun _ hp => hp)
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  have hindex : (0 : DegreeIndex) = ⟨0,by decide⟩ := rfl
  rw [hindex]
  norm_num [missing,price]
  by_cases h1 : (sortedCompleteWheelFan hX u d hrim).distortionCount = 1
  · have hnon : 0 ≤ endpointCreditSum X o P := Finset.sum_nonneg (fun p hp =>
      commonContactCredit_nonneg X o p.1 p.2 (Finset.mem_filter.mp (hE hp)).2)
    linarith only [hOne h1,hIncome,hnon]
  · have hcredit := wheel_credit_by_distortion_count hX ho v
      (actualSortedWheelSites_injective hX u d) hsp hrim hclosed
    change (if (sortedCompleteWheelFan hX u d hrim).distortionCount = 1
      then paperBMarkPrice else (189/4000:ℝ)) ≤ endpointCreditSum X o P at hcredit
    rw [if_neg h1] at hcredit
    linarith only [hMany h1,hcredit,hIncome]

#print axioms sorted_complete_wheel_single_gap_table
#print axioms uniform_paid_complete_wheel_from_exposure

end
end Erdos1084.PaperBUniform
