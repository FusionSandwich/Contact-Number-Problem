import PaperBCompletion.ActualRotationSystem
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Quotient

/-!
# Actual closed dart orbits and one occurrence account

The permutation comes from the original short graph and its actual oriented
angle order. Its orbits partition every actual dart exactly once, including
bridge returns and repeated vertices. The identification with complementary
spherical faces and Euler/sector identities is a further geometric theorem.
-/
namespace Erdos1084.PaperBCompletion

open Erdos1084.Chain3D Classical
noncomputable section

abbrev ActualDartOrbit {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :=
  Quotient (Equiv.Perm.SameCycle.setoid (actualFaceSuccessor (o := o) hX))

instance actualDartOrbitFintype {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Fintype (ActualDartOrbit (o := o) hX) := Fintype.ofFinite _

def actualDartOrbitClass {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : ActualDartOrbit (o := o) hX := Quotient.mk _ d

abbrev ActualOrbitDart {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (f : ActualDartOrbit (o := o) hX) :=
  {d : ActualStarDart X o // actualDartOrbitClass hX d = f}

def actualDartOrbitLength {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (f : ActualDartOrbit (o := o) hX) : ℕ := Fintype.card (ActualOrbitDart hX f)

theorem actualDartOrbitClass_successor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    actualDartOrbitClass hX (actualFaceSuccessor hX d) = actualDartOrbitClass hX d := by
  apply Quotient.sound
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)

theorem actualDartOrbitClass_predecessor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    actualDartOrbitClass hX ((actualFaceSuccessor hX).symm d) = actualDartOrbitClass hX d := by
  have H := actualDartOrbitClass_successor hX ((actualFaceSuccessor hX).symm d)
  simpa only [Equiv.apply_symm_apply] using H.symm

def actualOrbitDartSuccessor {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (f : ActualDartOrbit (o := o) hX) :
    Equiv.Perm (ActualOrbitDart hX f) where
  toFun d := ⟨actualFaceSuccessor hX d.1,(actualDartOrbitClass_successor hX d.1).trans d.2⟩
  invFun d := ⟨(actualFaceSuccessor hX).symm d.1,
    (actualDartOrbitClass_predecessor hX d.1).trans d.2⟩
  left_inv d := Subtype.ext ((actualFaceSuccessor hX).symm_apply_apply d.1)
  right_inv d := Subtype.ext ((actualFaceSuccessor hX).apply_symm_apply d.1)

def actualOrbitDartSigmaEquiv {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    (Σ f : ActualDartOrbit (o := o) hX, ActualOrbitDart hX f) ≃ ActualStarDart X o where
  toFun d := d.2.1
  invFun d := ⟨actualDartOrbitClass hX d,⟨d,rfl⟩⟩
  left_inv d := by
    rcases d with ⟨f,⟨d,hd⟩⟩
    cases hd
    rfl
  right_inv d := rfl

/-- One account over actual occurrences; no dart is omitted or spent twice. -/
theorem actualDartOrbitLength_sum {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    (∑ f : ActualDartOrbit (o := o) hX, actualDartOrbitLength hX f) =
      Fintype.card (ActualStarDart X o) := by
  rw [← Fintype.card_congr (actualOrbitDartSigmaEquiv hX),Fintype.card_sigma]
  rfl

theorem actualFaceSuccessor_ne {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) : actualFaceSuccessor hX d ≠ d := by
  intro he
  have H := congrArg (fun a : ActualStarDart X o => a.fst) he
  change (actualFaceSuccessor hX d).fst = d.fst at H
  rw [actualFaceSuccessor_adjacent] at H
  exact d.snd_ne_fst H

/-- Even bridge-only walks retain two distinct oriented occurrences. -/
theorem actualDartOrbitLength_ge_two {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (f : ActualDartOrbit (o := o) hX) :
    2 ≤ actualDartOrbitLength hX f := by
  refine Quotient.inductionOn f ?_
  intro d
  let a : ActualOrbitDart hX (actualDartOrbitClass hX d) := ⟨d,rfl⟩
  let b : ActualOrbitDart hX (actualDartOrbitClass hX d) :=
    ⟨actualFaceSuccessor hX d,actualDartOrbitClass_successor hX d⟩
  have hab : a ≠ b := by
    intro he
    have H := congrArg Subtype.val he
    exact actualFaceSuccessor_ne hX d H.symm
  have hs : ({a,b} : Finset (ActualOrbitDart hX (actualDartOrbitClass hX d))) ⊆
      Finset.univ := by intro x _hx; exact Finset.mem_univ x
  have hc := Finset.card_le_card hs
  rw [Finset.card_pair hab] at hc
  exact hc

#print axioms actualDartOrbitClass_successor
#print axioms actualDartOrbitLength_sum
#print axioms actualDartOrbitLength_ge_two

end
end Erdos1084.PaperBCompletion
