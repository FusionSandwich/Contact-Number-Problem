import PaperBCompletion.ActualFiveFanClosure
import PaperBCompletion.WheelEligiblePairs
import Mathlib.Data.Fin.Tuple.Basic

/-! Construct the six original labels from the actual sorted five-neighbor
cycle. Closure, spoke adjacency and injectivity are derived. Consecutive
rim edges must still come from the actual marked-face geometry. -/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

def actualSortedWheelSites {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5) :
    Fin 6 → ContactStarVertex X o :=
  Fin.cons u (fun i => (actualFiveNeighborEquiv hX u hdeg i).1)

theorem actualSortedWheelSites_injective {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5) :
    Function.Injective (actualSortedWheelSites hX u hdeg) := by
  apply Fin.cons_injective_of_injective
  · rintro ⟨i,hi⟩
    exact (actualFiveNeighborEquiv hX u hdeg i).2.1 hi.symm
  · intro i j hij
    apply (actualFiveNeighborEquiv hX u hdeg).injective
    exact Subtype.ext hij

/-- The original raw funding-geometry alternatives, now on the constructed
complete sorted actual wheel. No closure or favorable labels are supplied. -/
theorem actual_sorted_wheel_eligible_alternatives {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (u : ContactStarVertex X o)
    (hdeg : Fintype.card (ActualShortNeighbor u) = 5)
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj
      (actualFiveNeighborEquiv hX u hdeg i).1
      (actualFiveNeighborEquiv hX u hdeg (i+1)).1) :
    2 ≤ (hubEligiblePairs X o (32/27)).card ∨
    (4 ≤ (hubEligiblePairs X o (4/3)).card ∧
      2 ≤ (hubEligiblePairs X o (5/4)).card) ∨
    6 ≤ (hubEligiblePairs X o (4/3)).card := by
  apply contactStar_actual_wheel_eligible_alternatives hX ho
    (actualSortedWheelSites hX u hdeg) (actualSortedWheelSites_injective hX u hdeg)
  · intro i
    simpa only [actualSortedWheelSites,Fin.cons_zero,Fin.cons_succ] using
      (actualFiveNeighborEquiv hX u hdeg i).2
  · intro i
    simpa only [actualSortedWheelSites,Fin.cons_succ] using hrim i
  · simpa only [actualSortedWheelSites,Fin.cons_zero,Fin.cons_succ] using
      actual_five_neighbor_fan_closed hX u hdeg

#print axioms actualSortedWheelSites_injective
#print axioms actual_sorted_wheel_eligible_alternatives

end
end Erdos1084.PaperBCompletion
