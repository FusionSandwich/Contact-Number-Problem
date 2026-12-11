import PaperBCompletion.ActualOrientedAngleOrder
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The rotation and dart successor built from actual rays

Actual oriented tangent arguments determine the local cyclic successor,
including empty and singleton neighbour sets. Reversing a genuine dart and
then applying that cyclic successor gives a permutation of the actual darts.
Every successor is an actual adjacent step. Complementary-face topology,
Euler's identity and angular measure decomposition are subsequent obligations.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Classical
noncomputable section

def actualNeighborAngleEquiv {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    ActualShortNeighbor u ≃ orientedIncidentAngleSet u := by
  refine Equiv.ofBijective (fun v =>
    (⟨orientedIncidentAngle u v, ?_⟩ : orientedIncidentAngleSet u)) ⟨?_,?_⟩
  · change orientedIncidentAngle u v ∈ Finset.univ.image (orientedIncidentAngle u)
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  · intro v w he
    exact actual_oriented_neighbor_angles_injective hX u (congrArg Subtype.val he)
  · intro a
    rcases a with ⟨a,ha⟩
    change a ∈ Finset.univ.image (orientedIncidentAngle u) at ha
    obtain ⟨v,_hv,he⟩ := Finset.mem_image.mp ha
    refine ⟨v,?_⟩
    exact Subtype.ext he

def actualNeighborIndexEquiv {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    ActualShortNeighbor u ≃ Fin (orientedIncidentAngleSet u).card :=
  (actualNeighborAngleEquiv hX u).trans
    ((orientedIncidentAngleSet u).orderIsoOfFin rfl).symm.toEquiv

def actualNeighborRotation {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) : Equiv.Perm (ActualShortNeighbor u) :=
  (actualNeighborIndexEquiv hX u).trans
    ((finRotate _).trans (actualNeighborIndexEquiv hX u).symm)

/-- The successor is the next index in the sorted actual angle order. -/
theorem actualNeighborRotation_index {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) (v : ActualShortNeighbor u) :
    actualNeighborIndexEquiv hX u (actualNeighborRotation hX u v) =
      finRotate _ (actualNeighborIndexEquiv hX u v) := by
  simp [actualNeighborRotation]

abbrev ActualStarDart (X : Finset Pt) (o : Pt) := (contactShortGraph X o).Dart

def actualDartSigmaEquiv (X : Finset Pt) (o : Pt) :
    (Σ u : ContactStarVertex X o, ActualShortNeighbor u) ≃ ActualStarDart X o where
  toFun d := ⟨(d.1,d.2.1),d.2.2⟩
  invFun d := ⟨d.fst,⟨d.snd,d.adj⟩⟩
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

def actualDartReverse (X : Finset Pt) (o : Pt) : Equiv.Perm (ActualStarDart X o) where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

theorem actualDartReverse_ne (X : Finset Pt) (o : Pt) (d : ActualStarDart X o) :
    actualDartReverse X o d ≠ d := SimpleGraph.Dart.symm_ne d

def actualSigmaRotation {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Equiv.Perm (Σ u : ContactStarVertex X o, ActualShortNeighbor u) where
  toFun d := ⟨d.1,actualNeighborRotation hX d.1 d.2⟩
  invFun d := ⟨d.1,(actualNeighborRotation hX d.1).symm d.2⟩
  left_inv d := by cases d; simp only [Equiv.symm_apply_apply]
  right_inv d := by cases d; simp only [Equiv.apply_symm_apply]

def actualDartRotation {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Equiv.Perm (ActualStarDart X o) :=
  (actualDartSigmaEquiv X o).symm.trans
    ((actualSigmaRotation hX).trans (actualDartSigmaEquiv X o))

def actualFaceSuccessor {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Equiv.Perm (ActualStarDart X o) :=
  (actualDartReverse X o).trans (actualDartRotation hX)

/-- The formal facial successor always continues the same actual walk. -/
theorem actualFaceSuccessor_adjacent {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    (actualFaceSuccessor hX d).fst = d.snd := rfl

/-- Its outgoing edge remains a genuine short edge of the original star. -/
theorem actualFaceSuccessor_short {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    (contactShortGraph X o).Adj d.snd (actualFaceSuccessor hX d).snd :=
  (actualFaceSuccessor hX d).adj

theorem actualStarDart_card (X : Finset Pt) (o : Pt) :
    Fintype.card (ActualStarDart X o) =
      ∑ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) := by
  rw [← Fintype.card_congr (actualDartSigmaEquiv X o),Fintype.card_sigma]

#print axioms actualNeighborRotation_index
#print axioms actualFaceSuccessor_adjacent
#print axioms actualFaceSuccessor_short
#print axioms actualStarDart_card

end
end Erdos1084.PaperBCompletion
