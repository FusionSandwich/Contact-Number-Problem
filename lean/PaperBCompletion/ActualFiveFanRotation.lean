import PaperBCompletion.ActualFiveFanClosure

/-! The constructed five-fan uses exactly the pre-existing actual rotation,
with no choice of a new cyclic orientation. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
noncomputable section

theorem actualFiveNeighbor_index_val {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5) (i : Fin 5) :
    (actualNeighborIndexEquiv hX u (actualFiveNeighborEquiv hX u hdeg i)).val = i.val := by
  let s := orientedIncidentAngleSet u
  let hc := actualFiveAngleSet_card hX u hdeg
  change (((s.orderIsoOfFin rfl).symm)
    ((actualNeighborAngleEquiv hX u) ((actualNeighborAngleEquiv hX u).symm
      (s.orderIsoOfFin hc i)))).val = i.val
  rw [Equiv.apply_symm_apply]
  rw [Finset.orderIsoOfFin_symm_apply]
  have H := congrArg Fin.val ((s.orderIsoOfFin hc).symm_apply_apply i)
  rw [Finset.orderIsoOfFin_symm_apply] at H
  exact H

private theorem finRotate_cast_natural {n m : ℕ} (h : n = m) (i : Fin n) :
    Fin.cast h (finRotate n i) = finRotate m (Fin.cast h i) := by
  subst m
  rfl

theorem actualFiveNeighbor_rotation {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5) (i : Fin 5) :
    actualNeighborRotation hX u (actualFiveNeighborEquiv hX u hdeg i) =
      actualFiveNeighborEquiv hX u hdeg (i+1) := by
  have hc := actualFiveAngleSet_card hX u hdeg
  have hind : ∀ j : Fin 5,
      Fin.cast hc (actualNeighborIndexEquiv hX u (actualFiveNeighborEquiv hX u hdeg j)) = j := by
    intro j
    apply Fin.ext
    exact actualFiveNeighbor_index_val hX u hdeg j
  have hr := finRotate_cast_natural hc
    (actualNeighborIndexEquiv hX u (actualFiveNeighborEquiv hX u hdeg i))
  have h5 : finRotate 5 i = i+1 := finRotate_apply i
  rw [hind i,h5] at hr
  apply (actualNeighborIndexEquiv hX u).injective
  apply Fin.ext
  rw [actualNeighborRotation_index]
  have hv := congrArg Fin.val hr
  simp only [Fin.coe_cast] at hv
  exact hv.trans (actualFiveNeighbor_index_val hX u hdeg (i+1)).symm

#print axioms actualFiveNeighbor_rotation
end
end Erdos1084.PaperBCompletion
