import PaperBCompletion.ActualThreeDartTriangleOrbit
import PaperBCompletion.ActualTriangularHubDegree

/-! All actual triangular dart orbits force every ORIGINAL cyclic sector
triangular and every original vertex degree five. No supplied face/fan. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem actual_all_triangular_orbits_sectors {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (hall : ∀f : ActualDartOrbit (o:=o) hX,actualDartOrbitLength hX f=3)
    (u : ContactStarVertex X o) : ActualTriangularHubSectors hX u := by
  classical
  intro i
  let n : ActualShortNeighbor u := (actualNeighborIndexEquiv hX u).symm i
  let d : ActualStarDart X o := ⟨(n.val,u),n.property.symm⟩
  obtain ⟨t,ht⟩ := actual_length_three_orbit_is_short_triangle hX hconn hfour
    (actualDartOrbitClass hX d) (hall _)
  refine ⟨t,?_⟩
  rw [actualDartOrbitRegion_class] at ht
  change actualCyclicSectorRegion hX u (actualNeighborIndexEquiv hX u
    ((actualNeighborIndexEquiv hX u).symm i))=actualShortTriangleFace hX t at ht
  simpa only [Equiv.apply_symm_apply] using ht

theorem actual_all_triangular_orbits_degree_five {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (hall : ∀f : ActualDartOrbit (o:=o) hX,actualDartOrbitLength hX f=3) :
    ∀u : ContactStarVertex X o,Fintype.card (ActualShortNeighbor u)=5 := by
  classical
  intro u
  have hother : ∃v : ContactStarVertex X o,v≠u := by
    by_contra! H
    have hsub : (Finset.univ:Finset (ContactStarVertex X o))⊆{u} := by
      intro v hv
      simpa only [Finset.mem_singleton] using H v
    have HC := Finset.card_le_card hsub
    simp only [Finset.card_univ,Finset.card_singleton] at HC
    omega
  obtain ⟨v,hvu⟩ := hother
  obtain ⟨p⟩ := hconn u v
  have hn : Nonempty (ActualShortNeighbor u) := by
    cases p with
    | nil=>exact False.elim (hvu rfl)
    | cons h p=>exact ⟨⟨_,h⟩⟩
  exact actual_triangular_hub_degree hX u (Classical.choice hn)
    (actual_all_triangular_orbits_sectors hX hconn hfour hall u)

/-- Original-edge handshake, with every original neighbour retained. -/
theorem actual_all_triangular_orbits_handshake {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (hall : ∀f : ActualDartOrbit (o:=o) hX,actualDartOrbitLength hX f=3) :
    2*(contactShortGraph X o).edgeFinset.card=5*Fintype.card (ContactStarVertex X o) := by
  classical
  calc
    _=Fintype.card (ActualStarDart X o) := (contactShortGraph X o).dart_card_eq_twice_card_edges.symm
    _=∑u : ContactStarVertex X o,Fintype.card (ActualShortNeighbor u) := actualStarDart_card X o
    _=∑u : ContactStarVertex X o,(5:ℕ) := Finset.sum_congr rfl
      (fun u _=>actual_all_triangular_orbits_degree_five hX hconn hfour hall u)
    _=_ := by simp [Nat.mul_comm]

#print axioms actual_all_triangular_orbits_sectors
#print axioms actual_all_triangular_orbits_degree_five
#print axioms actual_all_triangular_orbits_handshake
end
end Erdos1084.PaperBCompletion
