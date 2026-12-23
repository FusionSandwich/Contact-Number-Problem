import Chain3D.PaperBContactLedger

/-! Exact raw common-contact predicate, extracted without physical income.
Full CommonContactCredit imports this core and omits its duplicate definition. -/
namespace Erdos1084.Chain3D.PaperB
open Finset Classical

noncomputable def pairCommonHubs (X : Finset Pt) (x z : Pt) : Finset Pt :=
  contactNeighbors X x ∩ contactNeighbors X z

theorem pairCommonHubs_core_defeq (X : Finset Pt) (x z : Pt) :
    pairCommonHubs X x z=contactNeighbors X x ∩ contactNeighbors X z := rfl

#print axioms pairCommonHubs_core_defeq
end Erdos1084.Chain3D.PaperB
