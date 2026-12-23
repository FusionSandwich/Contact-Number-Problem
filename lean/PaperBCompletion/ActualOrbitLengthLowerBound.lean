import PaperBCompletion.ActualOrbitLengthLowerBoundCore

/-! Every actual dart orbit has length at least three once its connected
original graph has at least three vertices. No face/Euler premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem actual_two_successor_endpoint_rotations {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hsq : actualFaceSuccessor hX (actualFaceSuccessor hX d)=d) :
    actualDartRotation hX d=d ∧ actualDartRotation hX d.symm=d.symm := by
  have hr := actual_two_successor_is_reverse hX d hsq
  have ho : actualFaceSuccessor hX d.symm=d := by rw [←hr];exact hsq
  have h1 : actualDartRotation hX d=d := by
    change actualDartRotation hX d.symm.symm=d at ho
    simpa only [SimpleGraph.Dart.symm_symm] using ho
  have h2 : actualDartRotation hX d.symm=d.symm := by
    change actualFaceSuccessor hX d=d.symm
    exact hr
  exact ⟨h1,h2⟩

theorem actual_length_two_endpoint_degrees_one {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX)
    (hlen : actualDartOrbitLength hX f=2) (d : ActualOrbitDart hX f) :
    Fintype.card (ActualShortNeighbor d.val.fst)=1 ∧
      Fintype.card (ActualShortNeighbor d.val.snd)=1 := by
  obtain ⟨h1,h2⟩ := actual_two_successor_endpoint_rotations hX d.val
    (actual_orbit_length_two_square hX f hlen d)
  exact ⟨actual_rotation_fixed_neighbor_card_one hX d.val h1,
    actual_rotation_fixed_neighbor_card_one hX d.val.symm h2⟩

theorem orbitLower_connected_closed_pair_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (u v : V)
    (hclosed : ∀x : V,x=u ∨ x=v → ∀y : V,G.Adj x y → y=u ∨ y=v) :
    Fintype.card V≤2 := by
  have hwalk : ∀{x y : V},G.Walk x y → (x=u ∨ x=v) → (y=u ∨ y=v) := by
    intro x y p
    induction p with
    | nil=>exact id
    | @cons x z y hxz p ih=>intro hx;exact ih (hclosed x hx z hxz)
  have hall (x : V) : x=u ∨ x=v := by
    obtain ⟨p⟩ := hconn u x
    exact hwalk p (Or.inl rfl)
  have hsub : (Finset.univ:Finset V)⊆{u,v} := by
    intro x hx
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hall x
  have H := Finset.card_le_card hsub
  rw [Finset.card_univ] at H
  exact H.trans Finset.card_le_two

theorem actual_length_two_connected_card_le_two {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=2) :
    Fintype.card (ContactStarVertex X o)≤2 := by
  classical
  obtain ⟨d⟩ : Nonempty (ActualOrbitDart hX f) := Fintype.card_pos_iff.mp (by
    change 0<actualDartOrbitLength hX f
    rw [hlen]
    norm_num)
  obtain ⟨h1,h2⟩ := actual_two_successor_endpoint_rotations hX d.val
    (actual_orbit_length_two_square hX f hlen d)
  apply orbitLower_connected_closed_pair_card_le (contactShortGraph X o) hconn d.val.fst d.val.snd
  intro x hx y hxy
  rcases hx with hx|hx
  · subst x
    exact Or.inr (actual_rotation_fixed_neighbor_exhausts hX d.val h1 ⟨y,hxy⟩)
  · subst x
    exact Or.inl (actual_rotation_fixed_neighbor_exhausts hX d.val.symm h2 ⟨y,hxy⟩)

/-- Stronger three-original-vertex form; the four-vertex route is immediate. -/
theorem actualDartOrbitLength_ge_three_of_three {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hthree : 3≤Fintype.card (ContactStarVertex X o)) (f : ActualDartOrbit (o:=o) hX) :
    3≤actualDartOrbitLength hX f := by
  have H := actualDartOrbitLength_ge_two hX f
  by_contra hn
  have he : actualDartOrbitLength hX f=2 := by omega
  have HC := actual_length_two_connected_card_le_two hX hconn f he
  omega

theorem actualDartOrbitLength_ge_three {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) (f : ActualDartOrbit (o:=o) hX) :
    3≤actualDartOrbitLength hX f :=
  actualDartOrbitLength_ge_three_of_three hX hconn (by omega) f

#print axioms actual_length_two_endpoint_degrees_one
#print axioms actual_length_two_connected_card_le_two
#print axioms actualDartOrbitLength_ge_three
end
end Erdos1084.PaperBCompletion
