import PaperBCompletion.ActualMeshAuxRegionSurjective
import PaperBCompletion.ActualTraceAuxiliaryRank
import PaperBCompletion.ActualTraceSubdivisionMain
import PaperBCompletion.ActualRotationEulerBound
import PaperBCompletion.ActualDartRegionSurjectiveConnected

/-! Actual original Euler equality and dart-orbit/region bijection, from the
constructed geometric refinement, actual dual-region count, derived finite
star rank, actual original-arc subdivision balance, and actual rotation upper
bound. No favorable face datum, Euler or injectivity premise occurs.
The frozen successor and actual region assignment use the RIGHT convention.
-/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem actual_connected_euler_cardinalities {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) :
    (Fintype.card (ContactStarVertex X o)+Nat.card (ActualComplementaryFace X o)=
      (contactShortGraph X o).edgeFinset.card+2) ∧
    (Nat.card (ActualDartOrbit (o:=o) hX)=Nat.card (ActualComplementaryFace X o)) ∧
    (Nat.card (ActualAuxDualComponent (o:=o) hX)=Nat.card (ActualComplementaryFace X o)) := by
  letI : Fintype (ActualOriginalMeshFacet (o:=o) hX) := Fintype.ofFinite _
  let u : ContactStarVertex X o := Classical.choice hconn.nonempty
  have hrank := actualTrace_auxiliary_dual_component_lower_bound (o:=o) hX u
  have hbalance := actual_trace_subdivision_balance (o:=o) hX
  have hdual := actualAuxDualComponents_le_genuine_regions (o:=o) hX
  have hsurj := actualDartOrbitRegion_surjective_of_connected hX hconn
  have hfaces : Nat.card (ActualComplementaryFace X o)≤Nat.card (ActualDartOrbit (o:=o) hX) :=
    Nat.card_le_card_of_surjective (actualDartOrbitRegion (o:=o) hX) hsurj
  have hupper := actual_rotation_euler_upper_bound hX hconn
  have hcard : Nat.card (ActualDartOrbit (o:=o) hX)=Fintype.card (ActualDartOrbit (o:=o) hX) :=
    Nat.card_eq_fintype_card
  rw [←hcard] at hupper
  omega

theorem actual_original_genuine_euler {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) :
    Fintype.card (ContactStarVertex X o)+Nat.card (ActualComplementaryFace X o)=
      (contactShortGraph X o).edgeFinset.card+2 := (actual_connected_euler_cardinalities hX hconn).1

theorem actualDartOrbitRegion_bijective_of_connected {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) :
    Function.Bijective (actualDartOrbitRegion (o:=o) hX) :=
  (Nat.bijective_iff_surjective_and_card (actualDartOrbitRegion (o:=o) hX)).mpr
    ⟨actualDartOrbitRegion_surjective_of_connected hX hconn,(actual_connected_euler_cardinalities hX hconn).2.1⟩

def actualDartOrbitRegionEquiv {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) :
    ActualDartOrbit (o:=o) hX≃ActualComplementaryFace X o :=
  Equiv.ofBijective (actualDartOrbitRegion (o:=o) hX) (actualDartOrbitRegion_bijective_of_connected hX hconn)

#print axioms actual_original_genuine_euler
#print axioms actualDartOrbitRegion_bijective_of_connected
#print axioms actualDartOrbitRegionEquiv
end
end Erdos1084.PaperBCompletion
