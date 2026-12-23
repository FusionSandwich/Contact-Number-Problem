import PaperBCompletion.ActualFourDartCyclicAngles
import PaperBCompletion.ActualWholeWalkWeights

/-! Exact ALL-original cyclic-corner bank -> incoming dart -> actual orbit
fibre. Every original occurrence is retained through actual bijections;
no favorable corner assignment or selected-four assumption is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {X : Finset Pt} {o : Pt}

def fourDartIncomingGap (hX : UnitSeparated X) (d : ActualStarDart X o) : ℝ :=
  dartCyclicSectorEnd d.snd (actualNeighborIndexEquiv hX d.snd ⟨d.fst,d.adj.symm⟩)-
    dartAngleIndexValue d.snd (actualNeighborIndexEquiv hX d.snd ⟨d.fst,d.adj.symm⟩)

def fourDartIncomingEquiv (hX : UnitSeparated X) :
    (Σu : ContactStarVertex X o,DartAngleIndex u)≃ActualStarDart X o :=
  ((Equiv.sigmaCongrRight (fun u=>(actualNeighborIndexEquiv hX u).symm)).trans
    (actualDartSigmaEquiv X o)).trans (actualDartReverse X o)

theorem fourDartIncomingEquiv_corner (hX : UnitSeparated X) (u : ContactStarVertex X o)
    (i : DartAngleIndex u) :
    fourDartIncomingGap hX (fourDartIncomingEquiv hX ⟨u,i⟩)=dartCyclicSectorEnd u i-dartAngleIndexValue u i ∧
    actualDartRightRegion hX (fourDartIncomingEquiv hX ⟨u,i⟩)=actualCyclicSectorRegion hX u i := by
  let n := (actualNeighborIndexEquiv hX u).symm i
  have he : fourDartIncomingEquiv hX ⟨u,i⟩=(⟨(n.val,u),n.property.symm⟩ : ActualStarDart X o) := rfl
  rw [he]
  change (dartCyclicSectorEnd u (actualNeighborIndexEquiv hX u n)-
      dartAngleIndexValue u (actualNeighborIndexEquiv hX u n)=
        dartCyclicSectorEnd u i-dartAngleIndexValue u i) ∧
    actualCyclicSectorRegion hX u (actualNeighborIndexEquiv hX u n)=actualCyclicSectorRegion hX u i
  have hi : actualNeighborIndexEquiv hX u n=i := Equiv.apply_symm_apply _ _
  rw [hi]
  exact ⟨rfl,rfl⟩

theorem actual_region_corner_bank_eq_all_darts (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    actualRegionCornerAngleSum hX F=∑d : ActualStarDart X o,
      fourDartIncomingGap hX d*(if actualDartRightRegion hX d=F then (1:ℝ) else 0) := by
  let G := fun u : ContactStarVertex X o=>∑i : DartAngleIndex u,
    (dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
      (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0)
  have Henum : actualRegionCornerAngleSum hX F=∑u : ContactStarVertex X o,G u :=
    (actualRCapEnumeration X o).sum_comp G
  calc
    _=∑u : ContactStarVertex X o,G u := Henum
    _=∑s : (Σu : ContactStarVertex X o,DartAngleIndex u),
      (dartCyclicSectorEnd s.1 s.2-dartAngleIndexValue s.1 s.2)*
        (if actualCyclicSectorRegion hX s.1 s.2=F then (1:ℝ) else 0) := by
      simpa only [Finset.univ_sigma_univ,G] using
        (Finset.sum_sigma' (Finset.univ : Finset (ContactStarVertex X o))
          (fun u=>(Finset.univ : Finset (DartAngleIndex u)))
          (fun u i=>(dartCyclicSectorEnd u i-dartAngleIndexValue u i)*
            (if actualCyclicSectorRegion hX u i=F then (1:ℝ) else 0)))
    _=∑s : (Σu : ContactStarVertex X o,DartAngleIndex u),
      fourDartIncomingGap hX (fourDartIncomingEquiv hX s)*
        (if actualDartRightRegion hX (fourDartIncomingEquiv hX s)=F then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro s _
      rcases s with ⟨u,i⟩
      rw [(fourDartIncomingEquiv_corner hX u i).1,(fourDartIncomingEquiv_corner hX u i).2]
    _=_ := (fourDartIncomingEquiv (o:=o) hX).sum_comp (fun d : ActualStarDart X o=>
      fourDartIncomingGap hX d*(if actualDartRightRegion hX d=F then (1:ℝ) else 0))

theorem actual_region_corner_bank_eq_face_fibre (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    actualRegionCornerAngleSum hX F=∑d : ActualWholeWalkFaceDart hX F,fourDartIncomingGap hX d.val := by
  rw [actual_region_corner_bank_eq_all_darts hX F]
  calc
    _=∑d∈(Finset.univ : Finset (ActualStarDart X o)).filter
        (fun d=>F=actualDartRightRegion hX d),fourDartIncomingGap hX d := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : actualDartRightRegion hX d=F
      · rw [if_pos h,mul_one,if_pos h.symm]
      · have h' : F≠actualDartRightRegion hX d := Ne.symm h
        rw [if_neg h,mul_zero,if_neg h']
    _=_ := Finset.sum_subtype _ (fun d=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
      (fun d=>fourDartIncomingGap hX d)

theorem actual_region_corner_bank_eq_orbit_fibre (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (F : ActualComplementaryFace X o) :
    actualRegionCornerAngleSum hX F=
      ∑d : ActualOrbitDart hX ((actualDartOrbitRegionEquiv hX hconn).symm F),fourDartIncomingGap hX d.val := by
  rw [actual_region_corner_bank_eq_face_fibre hX F]
  exact (actualWholeWalkFaceDartEquivOrbit hX hconn F).sum_comp (fun d=>fourDartIncomingGap hX d.val)

theorem actual_orbit_corner_bank (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (f : ActualDartOrbit (o:=o) hX) :
    actualRegionCornerAngleSum hX (actualDartOrbitRegion hX f)=
      ∑d : ActualOrbitDart hX f,fourDartIncomingGap hX d.val := by
  let E := actualDartOrbitRegionEquiv hX hconn
  change actualRegionCornerAngleSum hX (E f)=_
  have H := actual_region_corner_bank_eq_orbit_fibre hX hconn (E f)
  change actualRegionCornerAngleSum hX (E f)=
    ∑d : ActualOrbitDart hX (E.symm (E f)),fourDartIncomingGap hX d.val at H
  rw [Equiv.symm_apply_apply] at H
  exact H

#print axioms fourDartIncomingEquiv_corner
#print axioms actual_region_corner_bank_eq_all_darts
#print axioms actual_region_corner_bank_eq_orbit_fibre
#print axioms actual_orbit_corner_bank
end
end Erdos1084.PaperBCompletion
