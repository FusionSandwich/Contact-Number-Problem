import PaperBCompletion.ActualFiveFanLoss
import Chain3D.PaperBLensEvaluation

/-! The constructed actual wheel's simultaneous lens saving in the SAME
Lebesgue-derived angular measure. Rim adjacency remains a face obligation. -/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actual_sorted_five_fan_measured_lens_loss {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).1
      (actualFiveNeighborEquiv hX u hdeg (i+1)).1) :
    wheelLensClosed (1/2)-wheelLensClosed (11/27) ≤
      ∑ i : Fin 5, (wheelLensClosed (1/2)-solidAngle.real
        (unitLens (contactStarRay (actualFiveNeighborEquiv hX u hdeg i).1)
          (contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).1)
          (Real.sqrt (2/3)))) := by
  calc
    _ ≤ ∑ i : Fin 5, (wheelLensClosed (1/2)-wheelLensClosed
        ⟪contactStarRay (actualFiveNeighborEquiv hX u hdeg i).1,
          contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).1⟫) :=
      actual_sorted_five_fan_lens_loss hX u hdeg hrim
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _hi
      have H := actual_pair_lens_real_area
        (contactStarRay (actualFiveNeighborEquiv hX u hdeg i).1)
        (contactStarRay (actualFiveNeighborEquiv hX u hdeg (i+1)).1)
        (contactStarRay_norm _) (contactStarRay_norm _) (hrim i).2.le
        (contactStarRay_inner_le_half hX _ _ (hrim i).1)
      rw [H]

#print axioms actual_sorted_five_fan_measured_lens_loss

end
end Erdos1084.PaperBCompletion
