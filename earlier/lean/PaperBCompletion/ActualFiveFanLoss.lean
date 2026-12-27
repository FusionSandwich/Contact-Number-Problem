import PaperBCompletion.ActualFiveFanClosure
import PaperBCompletion.WheelLensLossFan

/-! The actual complete degree-five fan supplies its own closure and spoke
bounds. A wheel still requires its consecutive rim edges to exist. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actual_sorted_five_fan_opening_budget {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).1
      (actualFiveNeighborEquiv hX u hdeg (i+1)).1) :
    wheelLossEta ≤ ∑ i : Fin 5, wheelRimOpening
      ⟪contactStarRay (actualFiveNeighborEquiv hX u hdeg i).1,
        contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).1⟫ := by
  apply actual_five_fan_opening_budget (contactStarRay u)
    (fun i => contactStarRay (actualFiveNeighborEquiv hX u hdeg i).1)
    (contactStarRay_norm u) (fun i => contactStarRay_norm _)
  · intro i
    exact ⟨(actualFiveNeighborEquiv hX u hdeg i).2.2.le,
      contactStarRay_inner_le_half hX _ _ (actualFiveNeighborEquiv hX u hdeg i).2.1⟩
  · intro i
    exact ⟨(hrim i).2.le,contactStarRay_inner_le_half hX _ _ (hrim i).1⟩
  · exact actual_five_neighbor_fan_closed hX u hdeg

theorem actual_sorted_five_fan_lens_loss {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).1
      (actualFiveNeighborEquiv hX u hdeg (i+1)).1) :
    wheelLensClosed (1/2)-wheelLensClosed (11/27) ≤
      ∑ i : Fin 5, (wheelLensClosed (1/2)-wheelLensClosed
        ⟪contactStarRay (actualFiveNeighborEquiv hX u hdeg i).1,
          contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).1⟫) := by
  apply actual_five_fan_lens_loss (contactStarRay u)
    (fun i => contactStarRay (actualFiveNeighborEquiv hX u hdeg i).1)
    (contactStarRay_norm u) (fun i => contactStarRay_norm _)
  · intro i
    exact ⟨(actualFiveNeighborEquiv hX u hdeg i).2.2.le,
      contactStarRay_inner_le_half hX _ _ (actualFiveNeighborEquiv hX u hdeg i).2.1⟩
  · intro i
    exact ⟨(hrim i).2.le,contactStarRay_inner_le_half hX _ _ (hrim i).1⟩
  · exact actual_five_neighbor_fan_closed hX u hdeg

#print axioms actual_sorted_five_fan_opening_budget
#print axioms actual_sorted_five_fan_lens_loss
end
end Erdos1084.PaperBCompletion
