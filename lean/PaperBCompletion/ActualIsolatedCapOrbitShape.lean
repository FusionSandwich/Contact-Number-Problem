import PaperBCompletion.ActualIsolatedCapFace
import PaperBCompletion.ActualDenseOrbitShapes

/-! UNQUALIFIED OFFLINE candidate. ACTUAL connected order10/edge23 implies
one length4 orbit,14 length3 orbits. Derived directly from original Euler,
ALL original dart lengths and geometric no-two-orbit theorem; no supplied
facial list, regional Euler or favourable shape registration. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actual_ten_twenty_three_nontriangular_shape (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected)
    (hN : Fintype.card (ContactStarVertex X o)=10)
    (hE : (contactShortGraph X o).edgeFinset.card=23)
    (f : ActualDartOrbit (o:=o) hX) (hf : actualDartOrbitLength hX f≠3) :
    actualDartOrbitLength hX f=4 ∧
      (∀g : ActualDartOrbit (o:=o) hX,g≠f→actualDartOrbitLength hX g=3) ∧
      ((Finset.univ : Finset (ActualDartOrbit (o:=o) hX)).filter
        (fun g=>actualDartOrbitLength hX g=3)).card=14 := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have Hbalance := actual_orbit_defect_balance hX hconn (by omega)
  have Hsum : (∑g : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX g-3))=1 := by
    rw [hN,hE] at Hbalance
    omega
  have Hmin (g : ActualDartOrbit (o:=o) hX) : 3≤actualDartOrbitLength hX g :=
    actualDartOrbitLength_ge_three hX hconn (by omega) g
  have Hsingle : actualDartOrbitLength hX f-3≤
      ∑g : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX g-3) :=
    Finset.single_le_sum (f:=fun g : ActualDartOrbit (o:=o) hX => actualDartOrbitLength hX g-3) (fun g _=>Nat.zero_le _) (Finset.mem_univ f)
  have Hf4 : actualDartOrbitLength hX f=4 := by
    have Hmf := Hmin f
    rw [Hsum] at Hsingle
    omega
  have Hother (g : ActualDartOrbit (o:=o) hX) (hgf : g≠f) : actualDartOrbitLength hX g=3 := by
    have Hmg := Hmin g
    have Hpair : (actualDartOrbitLength hX f-3)+(actualDartOrbitLength hX g-3)≤
        ∑z : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX z-3) := by
      calc
        _=∑z∈({f,g}:Finset (ActualDartOrbit (o:=o) hX)),(actualDartOrbitLength hX z-3) := by
          rw [Finset.sum_pair hgf.symm]
        _≤∑z : ActualDartOrbit (o:=o) hX,(actualDartOrbitLength hX z-3) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.subset_univ _
          · intro z _ _
            exact Nat.zero_le _
    rw [Hf4,Hsum] at Hpair
    omega
  have HC := actual_connected_euler_cardinalities hX hconn
  have HB : Nat.card (ActualDartOrbit (o:=o) hX)=Fintype.card (ActualDartOrbit (o:=o) hX) :=
    Nat.card_eq_fintype_card
  have HV : Nat.card (ContactStarVertex X o)=Fintype.card (ContactStarVertex X o) :=
    Nat.card_eq_fintype_card
  have Hcard : Fintype.card (ActualDartOrbit (o:=o) hX)=15 := by omega
  have HEq : ((Finset.univ : Finset (ActualDartOrbit (o:=o) hX)).filter
      (fun g=>actualDartOrbitLength hX g=3))=Finset.univ.erase f := by
    ext g
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    constructor
    · intro hg hgf
      rw [hgf,Hf4] at hg
      norm_num at hg
    · exact Hother g
  refine ⟨Hf4,Hother,?_⟩
  rw [HEq,Finset.card_erase_of_mem (Finset.mem_univ f),Finset.card_univ,Hcard]

theorem actual_isolated_cap_ten_twenty_three_quad (hX : UnitSeparated X)
    (S : Finset (ContactStarVertex X o)) (u : ContactStarVertex X o) (hu : u∉S)
    (hns : ∀v∈S,¬(contactShortGraph X o).Adj u v)
    (hconn : (contactShortGraph (actualContactStarSubsetSites S) o).Connected)
    (hN : Fintype.card (ContactStarVertex (actualContactStarSubsetSites S) o)=10)
    (hE : (contactShortGraph (actualContactStarSubsetSites S) o).edgeFinset.card=23) :
    ∃f : ActualDartOrbit (o:=o) (actualContactStarSubsetSites_unitSeparated hX S),
      actualDartOrbitLength (actualContactStarSubsetSites_unitSeparated hX S) f=4 ∧
      actualRCap u⊆(actualDartOrbitRegion (actualContactStarSubsetSites_unitSeparated hX S) f).val ∧
      2*Real.pi*(1-Real.sqrt (2/3))≤solidAngle.real
        ((actualDartOrbitRegion (actualContactStarSubsetSites_unitSeparated hX S) f).val∩
          actualRFree (actualContactStarSubsetSites S) o) ∧
      ((Finset.univ : Finset (ActualDartOrbit (o:=o) (actualContactStarSubsetSites_unitSeparated hX S))).filter
        (fun g=>actualDartOrbitLength (actualContactStarSubsetSites_unitSeparated hX S) g=3)).card=14 := by
  obtain ⟨f,hf,hcap,harea⟩ := actual_isolated_original_cap_nontriangular_orbit hX S u hu hns hconn (by omega)
  have Hshape := actual_ten_twenty_three_nontriangular_shape
    (actualContactStarSubsetSites_unitSeparated hX S) hconn hN hE f hf
  exact ⟨f,Hshape.1,hcap,harea,Hshape.2.2⟩

#print axioms actual_ten_twenty_three_nontriangular_shape
#print axioms actual_isolated_cap_ten_twenty_three_quad
end
end Erdos1084.PaperBCompletion
