import PaperBCompletion.ActualOrientedAngles

/-! Finite orders of the ACTUAL tangent arguments in the determinant +1 frame.
Every short-neighbour occurrence is retained. The complementary facial orbits
and their topological/measure identities still require proof. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
noncomputable section

def orientedIncidentAngle {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o)
    (v : ActualShortNeighbor u) : ℝ :=
  actualOrientedTangentAngle (contactStarRay u) (contactStarRay v.1)

def orientedIncidentAngleSet {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    Finset ℝ := Finset.univ.image (orientedIncidentAngle u)

def orientedIncidentAngleOrder {X : Finset Pt} {o : Pt} (u : ContactStarVertex X o) :
    List ℝ := (orientedIncidentAngleSet u).sort (· ≤ ·)

theorem orientedIncidentAngleOrder_sorted {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : (orientedIncidentAngleOrder u).Pairwise (· ≤ ·) :=
  Finset.pairwise_sort _ _

theorem orientedIncidentAngleOrder_nodup {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : (orientedIncidentAngleOrder u).Nodup :=
  Finset.sort_nodup _ _

theorem orientedIncidentAngleOrder_length {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    (orientedIncidentAngleOrder u).length = Fintype.card (ActualShortNeighbor u) := by
  have hi : Function.Injective (orientedIncidentAngle u) := actual_oriented_neighbor_angles_injective hX u
  rw [orientedIncidentAngleOrder,Finset.length_sort,orientedIncidentAngleSet,
    Finset.card_image_of_injective _ hi,Finset.card_univ]

theorem orientedIncidentAngleOrder_complete {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (a : ℝ) :
    a ∈ orientedIncidentAngleOrder u ↔ ∃ v : ActualShortNeighbor u,
      orientedIncidentAngle u v = a := by
  simp [orientedIncidentAngleOrder,orientedIncidentAngleSet,Finset.mem_sort]


#print axioms orientedIncidentAngleOrder_length
#print axioms orientedIncidentAngleOrder_complete
end
end Erdos1084.PaperBCompletion
