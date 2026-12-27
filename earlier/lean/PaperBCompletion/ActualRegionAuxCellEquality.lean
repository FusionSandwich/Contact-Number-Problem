import PaperBCompletion.ActualDartRegionInjectiveAssembly

/-! The actual auxiliary cell is EXACTLY its genuine complementary region.
The geometric surjection is upgraded by the derived actual cardinal chain;
reverse set inclusion then uses genuine component membership and injectivity.
No disk/Jordan or connected-facet-interior hypothesis is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem actualComplementaryFaceAuxLabel_bijective_of_connected {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) :
    Function.Bijective (actualComplementaryFaceAuxLabel (o:=o) hX) := by
  letI : Finite (ActualComplementaryFace X o) := actualComplementaryFace_finite hX
  apply (Nat.bijective_iff_surjective_and_card (actualComplementaryFaceAuxLabel (o:=o) hX)).mpr
  exact ⟨actualComplementaryFaceAuxLabel_surjective hX,(actual_connected_euler_cardinalities hX hconn).2.2.symm⟩

def actualRegionAuxEquiv {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) :
    ActualComplementaryFace X o≃ActualAuxDualComponent (o:=o) hX :=
  Equiv.ofBijective (actualComplementaryFaceAuxLabel (o:=o) hX)
    (actualComplementaryFaceAuxLabel_bijective_of_connected hX hconn)

theorem actualComplementaryFace_eq_auxFreeCell {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (F : ActualComplementaryFace X o) :
    F.val=actualAuxFreeCell hX (actualComplementaryFaceAuxLabel hX F) := by
  apply Set.Subset.antisymm (actualComplementaryFaceAuxLabel_contains hX F)
  intro p hp
  obtain ⟨hfree,hFlabel⟩ := (actualAuxFreeCell_mem hX (actualComplementaryFaceAuxLabel hX F) p).mp hp
  let G : ActualComplementaryFace X o := ⟨actualComplementaryRegion X o p,⟨p,hfree,rfl⟩⟩
  have hpG : p∈G.val := mem_connectedComponentIn hfree
  have hGCell := actualComplementaryFaceAuxLabel_contains hX G hpG
  have hGlabel := ((actualAuxFreeCell_mem hX (actualComplementaryFaceAuxLabel hX G) p).mp hGCell).2
  have hlabels : actualComplementaryFaceAuxLabel hX G=actualComplementaryFaceAuxLabel hX F :=
    hGlabel.symm.trans hFlabel
  have hGF : G=F := (actualComplementaryFaceAuxLabel_bijective_of_connected hX hconn).1 hlabels
  rw [←hGF]
  exact hpG

theorem actualAuxFreeCell_eq_genuineRegion {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (D : ActualAuxDualComponent (o:=o) hX) :
    actualAuxFreeCell hX D=((actualRegionAuxEquiv hX hconn).symm D).val := by
  let F := (actualRegionAuxEquiv hX hconn).symm D
  have hlabel : actualComplementaryFaceAuxLabel hX F=D := (actualRegionAuxEquiv hX hconn).apply_symm_apply D
  change actualAuxFreeCell hX D=F.val
  calc
    _=actualAuxFreeCell hX (actualComplementaryFaceAuxLabel hX F) := congrArg (actualAuxFreeCell hX) hlabel.symm
    _=F.val := (actualComplementaryFace_eq_auxFreeCell hX hconn F).symm

#print axioms actualComplementaryFaceAuxLabel_bijective_of_connected
#print axioms actualComplementaryFace_eq_auxFreeCell
#print axioms actualAuxFreeCell_eq_genuineRegion
end
end Erdos1084.PaperBCompletion
