import PaperBCompletion.ActualThreeDartTriangleCycle

/-! In a connected original short graph with at least four vertices, an
actual three-step dart orbit is the bounded true minor triangle region.
No orientation/facial realization/Euler/injectivity premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped RealInnerProductSpace BigOperators
noncomputable section

theorem actual_three_dart_right_region_eq {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) (d : ActualStarDart X o)
    (hc : ((actualFaceSuccessor hX)^3) d=d) :
    actualDartRightRegion hX d=actualShortTriangleFace hX (actualThreeDartTriangle hX d hc) := by
  let t := actualThreeDartTriangle hX d hc
  let d1 := actualFaceSuccessor hX d
  let d2 := actualFaceSuccessor hX d1
  have hs2 : actualFaceSuccessor hX d2=d := threeDart_cube_expanded hX d hc
  have hd2 : d2=(⟨(t.c,t.a),t.ac.symm⟩ : ActualStarDart X o) := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · rfl
    · exact threeDart_second_end hX d hc
  by_contra hne
  have hlabela : actualCyclicSectorRegion hX t.a (actualNeighborIndexEquiv hX t.a ⟨t.c,t.ac⟩)=actualDartRightRegion hX d := by
    calc
      _=actualDartRightRegion hX d2 := by rw [hd2];rfl
      _=actualDartRightRegion hX d := (rightRegion_successor hX d1).trans (rightRegion_successor hX d)
  have hlabelb : actualCyclicSectorRegion hX t.rotate.a
      (actualNeighborIndexEquiv hX t.rotate.a ⟨t.rotate.c,t.rotate.ac⟩)=actualDartRightRegion hX d := by rfl
  have hlabelc : actualCyclicSectorRegion hX t.rotate.rotate.a
      (actualNeighborIndexEquiv hX t.rotate.rotate.a ⟨t.rotate.rotate.c,t.rotate.rotate.ac⟩)=actualDartRightRegion hX d := by
    change actualDartRightRegion hX d1=actualDartRightRegion hX d
    exact rightRegion_successor hX d
  have hnea : actualCyclicSectorRegion hX t.a (actualNeighborIndexEquiv hX t.a ⟨t.c,t.ac⟩)≠actualShortTriangleFace hX t := by
    intro he
    exact hne (hlabela.symm.trans he)
  have hneb : actualCyclicSectorRegion hX t.rotate.a
      (actualNeighborIndexEquiv hX t.rotate.a ⟨t.rotate.c,t.rotate.ac⟩)≠actualShortTriangleFace hX t.rotate := by
    intro he
    have H := hlabelb.symm.trans he
    rw [actualShortTriangleFace_rotate] at H
    exact hne H
  have hnec : actualCyclicSectorRegion hX t.rotate.rotate.a
      (actualNeighborIndexEquiv hX t.rotate.rotate.a ⟨t.rotate.rotate.c,t.rotate.rotate.ac⟩)≠actualShortTriangleFace hX t.rotate.rotate := by
    intro he
    have H := hlabelc.symm.trans he
    rw [actualShortTriangleFace_rotate,actualShortTriangleFace_rotate] at H
    exact hne H
  have hrota : actualNeighborRotation hX t.a ⟨t.c,t.ac⟩=⟨t.b,t.ab⟩ := by
    apply Subtype.ext
    let e : ActualStarDart X o := ⟨(t.c,t.a),t.ac.symm⟩
    have hse : actualFaceSuccessor hX e=d :=
      (congrArg (actualFaceSuccessor hX) hd2.symm).trans hs2
    have H := congrArg Subtype.val (threeDart_actual_transition hX e)
    exact H.trans (congrArg (fun f : ActualStarDart X o=>f.snd) hse)
  have hrotb : actualNeighborRotation hX t.rotate.a ⟨t.rotate.c,t.rotate.ac⟩=
      ⟨t.rotate.b,t.rotate.ab⟩ := threeDart_actual_transition hX d
  have hrotc : actualNeighborRotation hX t.rotate.rotate.a ⟨t.rotate.rotate.c,t.rotate.rotate.ac⟩=
      ⟨t.rotate.rotate.b,t.rotate.rotate.ab⟩ := by
    apply Subtype.ext
    have H := congrArg Subtype.val (threeDart_actual_transition hX d1)
    exact H.trans (threeDart_second_end hX d hc)
  have ha := threeDart_exterior_corner_exhaust hX t hrota hnea
  have hb := threeDart_exterior_corner_exhaust hX t.rotate hrotb hneb
  have hh := threeDart_exterior_corner_exhaust hX t.rotate.rotate hrotc hnec
  have hclosed : ∀v : ContactStarVertex X o,v=t.a ∨ v=t.b ∨ v=t.c →
      ∀w : ContactStarVertex X o,(contactShortGraph X o).Adj v w → w=t.a ∨ w=t.b ∨ w=t.c := by
    intro v hv w hvw
    rcases hv with rfl|rfl|rfl
    · rcases ha ⟨w,hvw⟩ with hw|hw
      · exact Or.inr (Or.inl hw)
      · exact Or.inr (Or.inr hw)
    · rcases hb ⟨w,hvw⟩ with hw|hw
      · exact Or.inr (Or.inr hw)
      · exact Or.inl hw
    · rcases hh ⟨w,hvw⟩ with hw|hw
      · exact Or.inl hw
      · exact Or.inr (Or.inl hw)
  have H := threeDart_connected_closed_triple_card_le (contactShortGraph X o) hconn t.a t.b t.c hclosed
  omega

#print axioms actual_three_dart_right_region_eq
end
end Erdos1084.PaperBCompletion
