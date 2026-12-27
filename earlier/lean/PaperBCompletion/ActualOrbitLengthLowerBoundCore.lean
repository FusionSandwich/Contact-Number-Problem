import PaperBCompletion.ActualRotationEulerBound
import Mathlib.Data.Fintype.Perm

/-! Two-dart period and genuinely fixed full neighbour rotations.
No face, Euler, incidence or orbit-region injection premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

private theorem twoPoint_perm_square : ∀f : Equiv.Perm (Fin 2),∀i : Fin 2,f (f i)=i := by
  decide

noncomputable section

theorem twoDart_perm_card_two_square {A : Type*} [Fintype A]
    (hcard : Fintype.card A=2) (f : Equiv.Perm A) (a : A) : f (f a)=a := by
  classical
  let e : A≃Fin 2 := Fintype.equivFinOfCardEq hcard
  let g : Equiv.Perm (Fin 2) := e.symm.trans (f.trans e)
  have H := twoPoint_perm_square g (e a)
  apply e.injective
  simpa only [g,Equiv.trans_apply,Equiv.symm_apply_apply] using H

theorem actual_orbit_length_two_square {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (f : ActualDartOrbit (o:=o) hX)
    (hlen : actualDartOrbitLength hX f=2) (d : ActualOrbitDart hX f) :
    actualFaceSuccessor hX (actualFaceSuccessor hX d.val)=d.val := by
  have H := twoDart_perm_card_two_square hlen (actualOrbitDartSuccessor hX f) d
  exact congrArg Subtype.val H

theorem actual_two_successor_is_reverse {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hsq : actualFaceSuccessor hX (actualFaceSuccessor hX d)=d) :
    actualFaceSuccessor hX d=d.symm := by
  apply SimpleGraph.Dart.ext
  refine Prod.ext (actualFaceSuccessor_adjacent hX d) ?_
  have H := congrArg (fun q : ActualStarDart X o=>q.fst) hsq
  have H2 : (actualFaceSuccessor hX d).snd = d.fst := by
    simpa only [actualFaceSuccessor_adjacent] using H
  exact H2

theorem orbitLower_sameCycle_eq_fixed {A : Type*} [Fintype A]
    (σ : Equiv.Perm A) (a b : A) (ha : σ a=a) (hab : σ.SameCycle a b) : b=a := by
  have H (n : ℕ) : (σ^n) a=a := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [pow_succ',Equiv.Perm.mul_apply,ih,ha]
  obtain ⟨n,hn,he⟩ := hab.exists_pow_eq'
  exact he.symm.trans (H n)

theorem actual_rotation_fixed_neighbor_exhausts {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hfix : actualDartRotation hX d=d) :
    ∀w : ActualShortNeighbor d.fst,w.val=d.snd := by
  let n : ActualShortNeighbor d.fst := ⟨d.snd,d.adj⟩
  have hn : actualNeighborRotation hX d.fst n=n := by
    apply Subtype.ext
    exact congrArg (fun q : ActualStarDart X o=>q.snd) hfix
  intro w
  have H := orbitLower_sameCycle_eq_fixed (actualNeighborRotation hX d.fst) n w hn
    (actualNeighborRotation_sameCycle hX d.fst n w)
  exact congrArg Subtype.val H

theorem actual_rotation_fixed_neighbor_card_one {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hfix : actualDartRotation hX d=d) : Fintype.card (ActualShortNeighbor d.fst)=1 := by
  classical
  let n : ActualShortNeighbor d.fst := ⟨d.snd,d.adj⟩
  have hall := actual_rotation_fixed_neighbor_exhausts hX d hfix
  have hsub : (Finset.univ:Finset (ActualShortNeighbor d.fst))⊆{n} := by
    intro w hw
    exact Finset.mem_singleton.mpr (Subtype.ext (hall w))
  have H := Finset.card_le_card hsub
  simp only [Finset.card_univ,Finset.card_singleton] at H
  have Hpos : 0<Fintype.card (ActualShortNeighbor d.fst) := Fintype.card_pos_iff.mpr ⟨n⟩
  omega

#print axioms twoDart_perm_card_two_square
#print axioms actual_orbit_length_two_square
#print axioms actual_rotation_fixed_neighbor_exhausts
#print axioms actual_rotation_fixed_neighbor_card_one
end
end Erdos1084.PaperBCompletion
