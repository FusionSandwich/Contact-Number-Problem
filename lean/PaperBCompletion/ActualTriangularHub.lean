import PaperBCompletion.ActualTriangularHubDegree
import PaperBCompletion.ActualSortedWheelFunded
import PaperBCompletion.ActualMeasuredWheelLoss

/-! The actual all-triangular-sector hub supplies its OWN degree and rim.
Original paid centre o and geometric hub u remain distinct variables. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actual_triangular_hub_geometry {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (u : ContactStarVertex X o)
    (v0 : ActualShortNeighbor u) (htri : ActualTriangularHubSectors hX u) : HubCreditGeometry X o :=
  actual_sorted_wheel_hub_geometry hX ho u (actual_triangular_hub_degree hX u v0 htri)
    (actual_triangular_hub_sorted_rim hX u v0 htri)

/-- Beta income is at ORIGINAL paid o, with no supplied valence, rim,
closure, labels, eligible-count or income premise. -/
theorem actual_triangular_hub_funded {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (u : ContactStarVertex X o)
    (v0 : ActualShortNeighbor u) (htri : ActualTriangularHubSectors hX u) :
    paperBMarkPrice≤commonContactIncome X o :=
  actual_sorted_wheel_funded hX ho u (actual_triangular_hub_degree hX u v0 htri)
    (actual_triangular_hub_sorted_rim hX u v0 htri)

/-- Actual measured rim saving of the same complete original sorted wheel. -/
theorem actual_triangular_hub_measured_lens_loss {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (v0 : ActualShortNeighbor u) (htri : ActualTriangularHubSectors hX u) :
    let hdeg := actual_triangular_hub_degree hX u v0 htri
    wheelLensClosed (1/2)-wheelLensClosed (11/27)≤
      ∑i : Fin 5,(wheelLensClosed (1/2)-solidAngle.real
        (unitLens (contactStarRay (actualFiveNeighborEquiv hX u hdeg i).val)
          (contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).val) (Real.sqrt (2/3)))) :=
  actual_sorted_five_fan_measured_lens_loss hX u (actual_triangular_hub_degree hX u v0 htri)
    (actual_triangular_hub_sorted_rim hX u v0 htri)

#print axioms actual_triangular_hub_geometry
#print axioms actual_triangular_hub_funded
#print axioms actual_triangular_hub_measured_lens_loss
end
end Erdos1084.PaperBCompletion
