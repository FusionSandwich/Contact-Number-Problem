import PaperBCompletion.ActualMeshAuxCellTopology
import PaperBCompletion.ActualMeshAuxFreeFacets
import PaperBCompletion.ActualComplementaryFinite
import Mathlib.SetTheory.Cardinal.Finite

/-! A constructed surjection from GENUINE original complementary regions to
the actual auxiliary dual components. Finite closed facet unions give open
free cells; genuine connected regions lie in one such cell; actual strict
centroids make every dual component nonempty. No region/dual registration,
Euler equality, favorable face datum, or path/Jordan premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def actualComplementaryFaceAuxLabel {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : ActualAuxDualComponent (o:=o) hX :=
  Classical.choose (actualComplementaryFace_one_auxCell hX F)

theorem actualComplementaryFaceAuxLabel_contains {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : F.val⊆actualAuxFreeCell hX (actualComplementaryFaceAuxLabel hX F) :=
  Classical.choose_spec (actualComplementaryFace_one_auxCell hX F)

theorem actualComplementaryFaceAuxLabel_surjective {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Function.Surjective (actualComplementaryFaceAuxLabel (o:=o) hX) := by
  intro D
  obtain ⟨i,hi⟩ := (Quot.mk_surjective : Function.Surjective (actualAuxDualGraph hX).connectedComponentMk) D
  obtain ⟨p,hpi,hfree⟩ := actualMeshFacet_has_free_point hX i
  let F : ActualComplementaryFace X o := ⟨actualComplementaryRegion X o p,⟨p,hfree,rfl⟩⟩
  have hpF : p∈F.val := mem_connectedComponentIn hfree
  have H := actualComplementaryFaceAuxLabel_contains hX F hpF
  have hlabel := ((actualAuxFreeCell_mem hX (actualComplementaryFaceAuxLabel hX F) p).mp H).2
  refine ⟨F,?_⟩
  exact hlabel.symm.trans ((actualAuxPointComponent_eq_of_facet hX p hfree i hpi).trans hi)

theorem actualAuxDualComponents_le_genuine_regions {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Nat.card (ActualAuxDualComponent (o:=o) hX)≤Nat.card (ActualComplementaryFace X o) := by
  letI : Finite (ActualComplementaryFace X o) := actualComplementaryFace_finite hX
  exact Nat.card_le_card_of_surjective (actualComplementaryFaceAuxLabel hX)
    (actualComplementaryFaceAuxLabel_surjective hX)

#print axioms actualComplementaryFaceAuxLabel_surjective
#print axioms actualAuxDualComponents_le_genuine_regions
end
end Erdos1084.PaperBCompletion
