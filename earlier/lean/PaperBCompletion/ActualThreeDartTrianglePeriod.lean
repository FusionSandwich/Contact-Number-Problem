import PaperBCompletion.ActualDartOrbits
import Mathlib.Data.Fintype.Perm

/-! A kernel-level three-point permutation fact, then the ACTUAL orbit fibre.
No orbit period or transitivity premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D
set_option maxRecDepth 8192

private theorem threePoint_no_fixed_cube :
    ∀f : Equiv.Perm (Fin 3),(∀i : Fin 3,f i≠i) → ∀i : Fin 3,f (f (f i))=i := by
  decide

noncomputable section

theorem threeDart_perm_card_three_cube {A : Type*} [Fintype A]
    (hcard : Fintype.card A=3) (f : Equiv.Perm A) (hf : ∀a : A,f a≠a) (a : A) :
    f (f (f a))=a := by
  classical
  let e : A≃Fin 3 := Fintype.equivFinOfCardEq hcard
  let g : Equiv.Perm (Fin 3) := e.symm.trans (f.trans e)
  have hg : ∀i : Fin 3,g i≠i := by
    intro i he
    apply hf (e.symm i)
    apply e.injective
    change e (f (e.symm i))=e (e.symm i)
    simpa only [g,Equiv.trans_apply,Equiv.apply_symm_apply] using he
  have H := threePoint_no_fixed_cube g hg (e a)
  apply e.injective
  simpa only [g,Equiv.trans_apply,Equiv.symm_apply_apply] using H

/-- An actual length-three fibre has no fixed successor, hence its cube is
identity. This does not assume a period/card equality theorem. -/
theorem actual_orbit_length_three_cube {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX)
    (hlen : actualDartOrbitLength hX f=3) (d : ActualOrbitDart hX f) :
    ((actualFaceSuccessor hX)^3) d.val=d.val := by
  classical
  have hf : ∀a : ActualOrbitDart hX f,actualOrbitDartSuccessor hX f a≠a := by
    intro a he
    exact actualFaceSuccessor_ne hX a.val (congrArg Subtype.val he)
  have H := threeDart_perm_card_three_cube hlen (actualOrbitDartSuccessor hX f) hf d
  have HV := congrArg Subtype.val H
  have e : ∀ a : ActualOrbitDart hX f, (actualOrbitDartSuccessor hX f a).val = actualFaceSuccessor hX a.val := fun a => rfl
  simpa only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply,e] using HV

#print axioms threePoint_no_fixed_cube
#print axioms threeDart_perm_card_three_cube
#print axioms actual_orbit_length_three_cube
end
end Erdos1084.PaperBCompletion
