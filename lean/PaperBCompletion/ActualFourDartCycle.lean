import PaperBCompletion.ActualFourDartTriangleExclusion
import PaperBCompletion.ActualThreeDartTriangleCycle

/-! Literal ORIGINAL four-cycle and all FOUR full-neighbour rotations,
CONSTRUCTED from an actual orbit. No cycle/face/angle/area data supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

structure ActualFourDartCycle {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) where
  a : ContactStarVertex X o
  b : ContactStarVertex X o
  c : ContactStarVertex X o
  d : ContactStarVertex X o
  ab : (contactShortGraph X o).Adj a b
  bc : (contactShortGraph X o).Adj b c
  cd : (contactShortGraph X o).Adj c d
  da : (contactShortGraph X o).Adj d a
  rotate_a : actualNeighborRotation hX a ⟨d,da.symm⟩=⟨b,ab⟩
  rotate_b : actualNeighborRotation hX b ⟨a,ab.symm⟩=⟨c,bc⟩
  rotate_c : actualNeighborRotation hX c ⟨b,bc.symm⟩=⟨d,cd⟩
  rotate_d : actualNeighborRotation hX d ⟨c,cd.symm⟩=⟨a,da⟩
  distinct : Function.Injective ![a,b,c,d]

def actualFourDartCycle {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) (e : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) e=e) : ActualFourDartCycle (o:=o) hX := by
  let v := actualFourDartVertices hX e
  let e1 := actualFaceSuccessor hX e
  let e2 := actualFaceSuccessor hX e1
  let e3 := actualFaceSuccessor hX e2
  have HR := actual_four_dart_rim_adjacencies hX e hp
  have hclose : actualFaceSuccessor hX e3=e := fourDart_fourth_expanded hX e hp
  have hend : e3.snd=e.fst := by
    have H := congrArg (fun q : ActualStarDart X o=>q.fst) hclose
    simpa only [actualFaceSuccessor_adjacent] using H
  have he3 : e3=(⟨(v 3,v 0),HR.2.2.2⟩ : ActualStarDart X o) := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact actualFaceSuccessor_adjacent hX e2
    · exact hend
  refine {
    a:=v 0
    b:=v 1
    c:=v 2
    d:=v 3
    ab:=HR.1
    bc:=HR.2.1
    cd:=HR.2.2.1
    da:=HR.2.2.2
    rotate_a:=?_
    rotate_b:=threeDart_actual_transition hX e
    rotate_c:=threeDart_actual_transition hX e1
    rotate_d:=?_
    distinct:=actual_four_dart_vertices_distinct_of_period hX hconn hfour e hp }
  · have H := threeDart_actual_transition hX e3
    rw [he3] at H
    have HS : actualFaceSuccessor hX (⟨(v 3,v 0),HR.2.2.2⟩ : ActualStarDart X o)=e := by
      rw [←he3]
      exact hclose
    apply Subtype.ext
    exact (congrArg Subtype.val H).trans (congrArg (fun q : ActualStarDart X o=>q.snd) HS)
  · have H := threeDart_actual_transition hX e2
    apply Subtype.ext
    exact (congrArg Subtype.val H).trans hend

#print axioms actualFourDartCycle
end
end Erdos1084.PaperBCompletion
