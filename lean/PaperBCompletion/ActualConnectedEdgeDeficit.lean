import PaperBCompletion.ActualDartRegionInjectiveAssembly
import PaperBCompletion.ActualOrbitLengthLowerBound
import PaperBCompletion.AllTriangularOrbitDegree

/-! The actual connected short graph on 4..11 original vertices has an
extra unit of planar deficit. Actual original Euler and all-triangle
degree-five geometry are REUSED, not supplied as face data. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000

theorem actual_connected_edge_deficit_seven {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (heleven : Fintype.card (ContactStarVertex X o)≤11) :
    (contactShortGraph X o).edgeFinset.card+7≤3*Fintype.card (ContactStarVertex X o) := by
  classical
  let N := Fintype.card (ContactStarVertex X o)
  let E := (contactShortGraph X o).edgeFinset.card
  let B := Fintype.card (ActualDartOrbit (o:=o) hX)
  have HC := actual_connected_euler_cardinalities hX hconn
  have Hcard : Nat.card (ActualDartOrbit (o:=o) hX)=B := Nat.card_eq_fintype_card
  have HEuler : N+B=E+2 := by dsimp only [N,E,B] at *;omega
  have Hsum : (∑f : ActualDartOrbit (o:=o) hX,actualDartOrbitLength hX f)=2*E :=
    (actualDartOrbitLength_sum hX).trans (contactShortGraph X o).dart_card_eq_twice_card_edges
  have Hmin (f : ActualDartOrbit (o:=o) hX) : 3≤actualDartOrbitLength hX f :=
    actualDartOrbitLength_ge_three hX hconn hfour f
  have Hcount : 3*B≤2*E := by
    have H := Finset.sum_le_sum (s:=Finset.univ) (fun f _=>Hmin f)
    have Hthree : (∑_f : ActualDartOrbit (o:=o) hX,(3:ℕ))=3*B := by simp [B,Nat.mul_comm]
    rw [Hthree,Hsum] at H
    exact H
  change E+7≤3*N
  by_contra hbad
  have HE : E+6=3*N := by omega
  have HthreeB : 3*B=2*E := by omega
  have Hall : ∀f : ActualDartOrbit (o:=o) hX,actualDartOrbitLength hX f=3 := by
    intro f
    by_contra hf
    have hlt : 3<actualDartOrbitLength hX f := by have H:=Hmin f;omega
    have Hlt := Finset.sum_lt_sum (s:=Finset.univ) (fun g _=>Hmin g)
      ⟨f,Finset.mem_univ f,hlt⟩
    have Hthree : (∑_f : ActualDartOrbit (o:=o) hX,(3:ℕ))=3*B := by simp [B,Nat.mul_comm]
    rw [Hthree,Hsum] at Hlt
    omega
  have Hhand : 2*E=5*N := actual_all_triangular_orbits_handshake hX hconn hfour Hall
  dsimp only [N] at HE Hhand
  omega

theorem actual_connected_edges_le_three_card_sub_seven {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (heleven : Fintype.card (ContactStarVertex X o)≤11) :
    (contactShortGraph X o).edgeFinset.card≤3*Fintype.card (ContactStarVertex X o)-7 := by
  have H := actual_connected_edge_deficit_seven hX hconn hfour heleven
  omega

#print axioms actual_connected_edge_deficit_seven
#print axioms actual_connected_edges_le_three_card_sub_seven
end
end Erdos1084.PaperBCompletion
