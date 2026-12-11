import PaperBCompletion.ActualRotationAngles
import Mathlib.Data.Finset.Sort

/-!
# Finite ordering of the actual incident angles

The list is computed from the actual unit-contact short-neighbour set.
Injectivity of actual tangent angles proves that sorting loses no occurrence.
This is the local circular-order data; compatibility with a global oriented
sphere embedding and complementary facial orbits is a further theorem.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Classical

noncomputable section

abbrev ActualShortNeighbor {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :=
  {v : ContactStarVertex X o // (contactShortGraph X o).Adj u v}

def actualIncidentAngle {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (v : ActualShortNeighbor u) : ℝ :=
  actualTangentAngle (contactStarRay u) (contactStarRay v.1)

def actualIncidentAngleSet {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    Finset ℝ := Finset.univ.image (actualIncidentAngle u)

def actualIncidentAngleOrder {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    List ℝ := (actualIncidentAngleSet u).sort (· ≤ ·)

theorem actualIncidentAngleOrder_sorted {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : (actualIncidentAngleOrder u).Pairwise (· ≤ ·) :=
  Finset.pairwise_sort _ _

theorem actualIncidentAngleOrder_nodup {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : (actualIncidentAngleOrder u).Nodup :=
  Finset.sort_nodup _ _

theorem actualIncidentAngleOrder_length {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    (actualIncidentAngleOrder u).length = Fintype.card (ActualShortNeighbor u) := by
  have hi : Function.Injective (actualIncidentAngle u) := actual_neighbor_angles_injective hX u
  rw [actualIncidentAngleOrder,Finset.length_sort,actualIncidentAngleSet,
    Finset.card_image_of_injective _ hi,Finset.card_univ]

theorem actualIncidentAngleOrder_complete {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (a : ℝ) :
    a ∈ actualIncidentAngleOrder u ↔ ∃ v : ActualShortNeighbor u,
      actualIncidentAngle u v = a := by
  simp [actualIncidentAngleOrder,actualIncidentAngleSet,Finset.mem_sort]

#print axioms actualIncidentAngleOrder_length
#print axioms actualIncidentAngleOrder_complete

end
end Erdos1084.PaperBCompletion
