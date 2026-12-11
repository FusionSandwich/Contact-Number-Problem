import PaperBCompletion.ActualOrbitLengthLowerBound
import PaperBCompletion.ActualThreeDartTriangleRotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation

/-! Actual four-dart period and literal original rim. No supplied period,
cycle distinctness, diagonal exclusion, region or area premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private theorem fourPoint_no_fixed_fourth :
    ∀f : Equiv.Perm (Fin 4),(∀i : Fin 4,f i≠i) →
      ∀i : Fin 4,f (f (f (f i)))=i := by
  decide

noncomputable section

theorem fourDart_perm_card_four_fourth {A : Type*} [Fintype A]
    (hcard : Fintype.card A=4) (f : Equiv.Perm A) (hf : ∀a : A,f a≠a) (a : A) :
    f (f (f (f a)))=a := by
  classical
  let e : A≃Fin 4 := Fintype.equivFinOfCardEq hcard
  let g : Equiv.Perm (Fin 4) := e.symm.trans (f.trans e)
  have hg : ∀i : Fin 4,g i≠i := by
    intro i he
    apply hf (e.symm i)
    apply e.injective
    change e (f (e.symm i))=e (e.symm i)
    simpa only [g,Equiv.trans_apply,Equiv.apply_symm_apply] using he
  have H := fourPoint_no_fixed_fourth g hg (e a)
  apply e.injective
  simpa only [g,Equiv.trans_apply,Equiv.symm_apply_apply] using H

theorem actual_orbit_length_four_fourth {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX)
    (hlen : actualDartOrbitLength hX f=4) (d : ActualOrbitDart hX f) :
    ((actualFaceSuccessor hX)^4) d.val=d.val := by
  classical
  have hf : ∀a : ActualOrbitDart hX f,actualOrbitDartSuccessor hX f a≠a := by
    intro a he
    exact actualFaceSuccessor_ne hX a.val (congrArg Subtype.val he)
  have H := fourDart_perm_card_four_fourth hlen (actualOrbitDartSuccessor hX f) hf d
  have HV := congrArg Subtype.val H
  simp only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply]
  exact HV

theorem fourDart_fourth_expanded {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) d=d) :
    actualFaceSuccessor hX (actualFaceSuccessor hX
      (actualFaceSuccessor hX (actualFaceSuccessor hX d)))=d := by
  simpa only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using hp

def actualFourDartVertices {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) : Fin 4→ContactStarVertex X o :=
  ![d.fst,d.snd,(actualFaceSuccessor hX d).snd,
    (actualFaceSuccessor hX (actualFaceSuccessor hX d)).snd]

theorem actual_four_dart_rim_adjacencies {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) d=d) :
    (contactShortGraph X o).Adj (actualFourDartVertices hX d 0) (actualFourDartVertices hX d 1) ∧
    (contactShortGraph X o).Adj (actualFourDartVertices hX d 1) (actualFourDartVertices hX d 2) ∧
    (contactShortGraph X o).Adj (actualFourDartVertices hX d 2) (actualFourDartVertices hX d 3) ∧
    (contactShortGraph X o).Adj (actualFourDartVertices hX d 3) (actualFourDartVertices hX d 0) := by
  have H := congrArg (fun e : ActualStarDart X o=>e.fst) (fourDart_fourth_expanded hX d hp)
  have hend : (actualFaceSuccessor hX (actualFaceSuccessor hX (actualFaceSuccessor hX d))).snd=d.fst := by
    simpa only [actualFaceSuccessor_adjacent] using H
  refine ⟨d.adj,actualFaceSuccessor_short hX d,
    actualFaceSuccessor_short hX (actualFaceSuccessor hX d),?_⟩
  change (contactShortGraph X o).Adj
    (actualFaceSuccessor hX (actualFaceSuccessor hX d)).snd d.fst
  rw [←hend]
  exact actualFaceSuccessor_short hX (actualFaceSuccessor hX (actualFaceSuccessor hX d))

#print axioms fourPoint_no_fixed_fourth
#print axioms fourDart_perm_card_four_fourth
#print axioms actual_orbit_length_four_fourth
#print axioms actual_four_dart_rim_adjacencies
end
end Erdos1084.PaperBCompletion
