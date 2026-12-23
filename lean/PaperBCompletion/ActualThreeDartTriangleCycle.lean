import PaperBCompletion.ActualThreeDartTriangleRotation

/-! The three ORIGINAL nodes and edges forced by an actual successor cube.
No abstract triangular face or geometric region is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem threeDart_cube_expanded {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hc : ((actualFaceSuccessor hX)^3) d=d) :
    actualFaceSuccessor hX (actualFaceSuccessor hX (actualFaceSuccessor hX d))=d := by
  simpa only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using hc

theorem threeDart_second_end {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hc : ((actualFaceSuccessor hX)^3) d=d) :
    (actualFaceSuccessor hX (actualFaceSuccessor hX d)).snd=d.fst := by
  have H := congrArg (fun e : ActualStarDart X o=>e.fst) (threeDart_cube_expanded hX d hc)
  simpa only [actualFaceSuccessor_adjacent] using H

noncomputable def actualThreeDartTriangle {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o)
    (hc : ((actualFaceSuccessor hX)^3) d=d) : ActualShortTriangle X o where
  a := d.fst
  b := d.snd
  c := (actualFaceSuccessor hX d).snd
  ab := d.adj
  bc := actualFaceSuccessor_short hX d
  ac := by
    have H := (actualFaceSuccessor hX (actualFaceSuccessor hX d)).adj
    rw [actualFaceSuccessor_adjacent,threeDart_second_end hX d hc] at H
    exact H.symm

theorem threeDart_actual_transition {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) :
    actualNeighborRotation hX d.snd ⟨d.fst,d.adj.symm⟩=
      ⟨(actualFaceSuccessor hX d).snd,actualFaceSuccessor_short hX d⟩ :=
  (rightTransport_successor_neighbor hX d).symm

theorem threeDart_exterior_corner_exhaust {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o)
    (hrot : actualNeighborRotation hX t.a ⟨t.c,t.ac⟩=⟨t.b,t.ab⟩)
    (hne : actualCyclicSectorRegion hX t.a (actualNeighborIndexEquiv hX t.a ⟨t.c,t.ac⟩)≠actualShortTriangleFace hX t) :
    ∀z : ActualShortNeighbor t.a,z.val=t.b ∨ z.val=t.c := by
  have hother := threeDart_exterior_opposite_transition hX t hne
  have H := threeDart_two_rotation_exhausts hX t.a ⟨t.b,t.ab⟩ ⟨t.c,t.ac⟩
    (fun h=>t.bc.1 (congrArg Subtype.val h)) hother hrot
  intro z
  exact (H z).elim (fun h=>Or.inl (congrArg Subtype.val h)) (fun h=>Or.inr (congrArg Subtype.val h))

#print axioms threeDart_cube_expanded
#print axioms threeDart_second_end
#print axioms actualThreeDartTriangle
#print axioms threeDart_exterior_corner_exhaust
end
end Erdos1084.PaperBCompletion
