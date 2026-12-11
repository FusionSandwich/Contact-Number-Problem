import PaperBCompletion.ActualTriangularHubGeometry
import PaperBCompletion.ActualCyclicAngleAccounting
import PaperBCompletion.CornerAccounting
import PaperBCompletion.ActualFiveFanRotation

/-! Five actual neighbours and all original short rim edges, derived from
actual triangular sectors and a genuine nonempty-neighbour witness. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actual_triangular_hub_angle_card {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v0 : ActualShortNeighbor u)
    (htri : ActualTriangularHubSectors hX u) : (orientedIncidentAngleSet u).card=5 := by
  have hn : 0<(orientedIncidentAngleSet u).card :=
    lt_of_le_of_lt (Nat.zero_le _) (actualNeighborIndexEquiv hX u v0).isLt
  have H := five_angle_fan (Finset.univ : Finset (DartAngleIndex u))
    (fun i=>dartCyclicSectorEnd u i-dartAngleIndexValue u i)
    (fun i _=>(actual_triangular_sector_acute hX u i (htri i)).1)
    (fun i _=>(actual_triangular_sector_acute hX u i (htri i)).2)
    (actual_cyclic_gap_sum_of_positive u hn)
  simpa only [Finset.card_univ,Fintype.card_fin] using H

theorem actual_triangular_hub_degree {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v0 : ActualShortNeighbor u)
    (htri : ActualTriangularHubSectors hX u) : Fintype.card (ActualShortNeighbor u)=5 := by
  have H := Fintype.card_congr (actualNeighborIndexEquiv hX u)
  rw [Fintype.card_fin,actual_triangular_hub_angle_card hX u v0 htri] at H
  exact H

theorem actual_triangular_hub_rotation_rim {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (htri : ActualTriangularHubSectors hX u) (v : ActualShortNeighbor u) :
    (contactShortGraph X o).Adj v.val (actualNeighborRotation hX u v).val := by
  let i := actualNeighborIndexEquiv hX u v
  have hstart : hubIndexNeighbor hX u i=v := (actualNeighborIndexEquiv hX u).symm_apply_apply v
  have hend : hubIndexNeighbor hX u (dartNextAngleIndex i)=actualNeighborRotation hX u v := by
    apply (actualNeighborIndexEquiv hX u).injective
    change actualNeighborIndexEquiv hX u ((actualNeighborIndexEquiv hX u).symm (dartNextAngleIndex i))=_
    rw [Equiv.apply_symm_apply,actualNeighborRotation_index,←dartNextAngleIndex_eq_finRotate]
  have H := actual_triangular_sector_rim hX u i (htri i)
  rwa [hstart,hend] at H

theorem actual_triangular_hub_sorted_rim {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v0 : ActualShortNeighbor u)
    (htri : ActualTriangularHubSectors hX u) :
    let hdeg := actual_triangular_hub_degree hX u v0 htri
    ∀i : Fin 5,(contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).val (actualFiveNeighborEquiv hX u hdeg (i+1)).val := by
  intro hdeg i
  have H := actual_triangular_hub_rotation_rim hX u htri (actualFiveNeighborEquiv hX u hdeg i)
  rwa [actualFiveNeighbor_rotation] at H

#print axioms actual_triangular_hub_angle_card
#print axioms actual_triangular_hub_degree
#print axioms actual_triangular_hub_rotation_rim
#print axioms actual_triangular_hub_sorted_rim
end
end Erdos1084.PaperBCompletion
