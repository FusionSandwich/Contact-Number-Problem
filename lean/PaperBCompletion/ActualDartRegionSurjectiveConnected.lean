import PaperBCompletion.ActualDartRegionSurjective
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! The standard connected nontrivial graph hypotheses imply the actual
nonempty/no-isolate surjectivity interface; no facial premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D
noncomputable section

theorem actualDartOrbitRegion_surjective_of_connected {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) :
    Function.Surjective (actualDartOrbitRegion (o:=o) hX) := by
  classical
  let u0 : ContactStarVertex X o := Classical.choice hconn.nonempty
  apply actualDartOrbitRegion_surjective hX u0
  intro u
  obtain ⟨v,hvu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil=>exact False.elim (hvu rfl)
  | cons h p=>exact ⟨_,h⟩

#print axioms actualDartOrbitRegion_surjective_of_connected
end
end Erdos1084.PaperBCompletion
