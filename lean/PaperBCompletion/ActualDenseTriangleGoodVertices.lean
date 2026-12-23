import PaperBCompletion.ActualDenseTriangleCounts
import PaperBCompletion.ActualDenseTrianglePayment
import PaperBCompletion.ActualTriangularHubDegree

/-! A good ORIGINAL vertex avoids every nontriangular dart occurrence.
Every one of its actual cyclic sectors is consequently a true triangular
region. Degree five, the full turn, and the untruncated corner reserve are
derived; no hub labels, valence, fan closure, or payment budget is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X : Finset Pt} {o : Pt}

theorem actualDenseTriangle_good_sectors (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (u : ContactStarVertex X o) (hu : u∈actualDenseTriangleGoodVertices hX) :
    ActualTriangularHubSectors hX u := by
  intro i
  let d := fourDartIncomingEquiv hX ⟨u,i⟩
  have hlen : actualDartOrbitLength hX (actualDartOrbitClass hX d)=3 :=
    (actualDenseTriangle_good_iff hX u).mp hu d rfl
  obtain ⟨t,ht⟩ := actual_length_three_orbit_is_short_triangle hX hconn hfour
    (actualDartOrbitClass hX d) hlen
  refine ⟨t,?_⟩
  exact (fourDartIncomingEquiv_corner hX u i).2.symm.trans
    ((actualDartOrbitRegion_class hX d).symm.trans ht)

theorem actualDenseTriangle_good_degree (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (u : ContactStarVertex X o) (hu : u∈actualDenseTriangleGoodVertices hX) :
    Fintype.card (ActualShortNeighbor u)=5 := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have htri := actualDenseTriangle_good_sectors hX hconn hfour u hu
  obtain ⟨v,hvu⟩ := exists_ne u
  obtain ⟨p⟩ := hconn u v
  cases p with
  | nil=>exact False.elim (hvu rfl)
  | cons h p=>exact actual_triangular_hub_degree hX u ⟨_,h⟩ htri

theorem actualDenseTriangle_good_angle_card (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (u : ContactStarVertex X o) (hu : u∈actualDenseTriangleGoodVertices hX) :
    (orientedIncidentAngleSet u).card=5 := by
  have H := Fintype.card_congr (actualNeighborIndexEquiv hX u)
  rw [actualDenseTriangle_good_degree hX hconn hfour u hu,Fintype.card_fin] at H
  exact H.symm

theorem actualDenseTriangle_good_gap_sum (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (u : ContactStarVertex X o) (hu : u∈actualDenseTriangleGoodVertices hX) :
    (∑i : DartAngleIndex u,(dartCyclicSectorEnd u i-dartAngleIndexValue u i))=2*Real.pi := by
  have Hcard := actualDenseTriangle_good_angle_card hX hconn hfour u hu
  exact actual_cyclic_gap_sum_of_positive u (by omega)

theorem actualDenseTriangle_good_incoming_reserve (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (u : ContactStarVertex X o) (hu : u∈actualDenseTriangleGoodVertices hX) :
    cornerPayment wheelLossEta≤∑i : DartAngleIndex u,
      actualDenseTriangleCornerPayment hX (fourDartIncomingEquiv hX ⟨u,i⟩) := by
  let q := fun i : DartAngleIndex u=>max ((dartCyclicSectorEnd u i-dartAngleIndexValue u i)-triangleThreshold) 0
  have htri := actualDenseTriangle_good_sectors hX hconn hfour u hu
  have hq (i : DartAngleIndex u) : q i∈cornerPaymentDomain := by
    have H := actual_triangular_sector_acute hX u i (htri i)
    exact ⟨le_max_right _ _,max_le (sub_le_sub_right H.2.le _)
      (sub_nonneg.mpr triangleThreshold_bounds.2.le)⟩
  have Hraw : (∑i : DartAngleIndex u,
      ((dartCyclicSectorEnd u i-dartAngleIndexValue u i)-triangleThreshold))=wheelLossEta := by
    rw [Finset.sum_sub_distrib,actualDenseTriangle_good_gap_sum hX hconn hfour u hu]
    simp [wheelLossEta,actualDenseTriangle_good_angle_card hX hconn hfour u hu,nsmul_eq_mul]
  have Hpositive : wheelLossEta≤∑i : DartAngleIndex u,q i := by
    rw [←Hraw]
    exact Finset.sum_le_sum (fun i _=>le_max_left _ _)
  calc
    _≤∑i : DartAngleIndex u,cornerPayment (q i) :=
      actualDenseTriangle_payment_simultaneous Finset.univ q (fun i _=>hq i) Hpositive
    _=_ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold actualDenseTriangleCornerPayment
      rw [(fourDartIncomingEquiv_corner hX u i).1]

theorem actualDenseTriangle_good_vertex_reserve (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected) (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (u : ContactStarVertex X o) (hu : u∈actualDenseTriangleGoodVertices hX) :
    cornerPayment wheelLossEta≤
      ∑d∈(Finset.univ : Finset (ActualStarDart X o)).filter (fun d=>d.snd=u),
        actualDenseTriangleCornerPayment hX d := by
  rw [actualDenseTriangle_sum_incoming_fibre hX u]
  exact actualDenseTriangle_good_incoming_reserve hX hconn hfour u hu

#print axioms actualDenseTriangle_good_sectors
#print axioms actualDenseTriangle_good_degree
#print axioms actualDenseTriangle_good_gap_sum
#print axioms actualDenseTriangle_good_vertex_reserve
end
end Erdos1084.PaperBCompletion
