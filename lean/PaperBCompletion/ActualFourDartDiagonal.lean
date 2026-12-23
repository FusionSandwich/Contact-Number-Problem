import PaperBCompletion.ActualFourDartCycle

/-! A SHORT diagonal would make the actual four-cycle component closed.
True short triangles force opposite rim-tip rotations and full three-cycles
at the diagonal endpoints. No supplied facial cycle or diagonal premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def fourDartShortDiagonalLeft {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (q : ActualFourDartCycle (o:=o) hX) (hac : (contactShortGraph X o).Adj q.a q.c) : ActualShortTriangle X o where
  a:=q.a
  b:=q.b
  c:=q.c
  ab:=q.ab
  bc:=q.bc
  ac:=hac

def fourDartShortDiagonalRight {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (q : ActualFourDartCycle (o:=o) hX) (hac : (contactShortGraph X o).Adj q.a q.c) : ActualShortTriangle X o where
  a:=q.a
  b:=q.c
  c:=q.d
  ab:=hac
  bc:=q.cd
  ac:=q.da.symm

theorem fourDart_connected_closed_four_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) (a b c d : V)
    (hclosed : ∀v : V,v=a ∨ v=b ∨ v=c ∨ v=d →
      ∀w : V,G.Adj v w → w=a ∨ w=b ∨ w=c ∨ w=d) : Fintype.card V≤4 := by
  have Hwalk : ∀{v w : V},G.Walk v w → (v=a ∨ v=b ∨ v=c ∨ v=d) →
      w=a ∨ w=b ∨ w=c ∨ w=d := by
    intro v w p
    induction p with
    | nil=>exact id
    | @cons v z w hvz p ih=>intro hv;exact ih (hclosed v hv z hvz)
  have hall (v : V) : v=a ∨ v=b ∨ v=c ∨ v=d := by
    obtain ⟨p⟩ := hconn a v
    exact Hwalk p (Or.inl rfl)
  have hsub : (Finset.univ:Finset V)⊆{a,b,c,d} := by
    intro v _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hall v
  have H := Finset.card_le_card hsub
  have hfour : ({a,b,c,d}:Finset V).card≤4 := by
    calc
      _≤({b,c,d}:Finset V).card+1 := Finset.card_insert_le _ _
      _≤(({c,d}:Finset V).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _≤((({d}:Finset V).card+1)+1)+1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _=4 := by simp
  exact (by simpa only [Finset.card_univ] using H : Fintype.card V≤({a,b,c,d}:Finset V).card).trans hfour

theorem fourDart_short_diagonal_connected_card_le_four {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (q : ActualFourDartCycle (o:=o) hX) (hac : (contactShortGraph X o).Adj q.a q.c)
    (hbext : actualCyclicSectorRegion hX q.b (actualNeighborIndexEquiv hX q.b ⟨q.a,q.ab.symm⟩)≠
      actualShortTriangleFace hX (fourDartShortDiagonalLeft q hac).rotate)
    (hdext : actualCyclicSectorRegion hX q.d (actualNeighborIndexEquiv hX q.d ⟨q.c,q.cd.symm⟩)≠
      actualShortTriangleFace hX (fourDartShortDiagonalRight q hac).rotate.rotate) :
    Fintype.card (ContactStarVertex X o)≤4 := by
  let t := fourDartShortDiagonalLeft q hac
  let s := fourDartShortDiagonalRight q hac
  have hbc : actualNeighborRotation hX q.a ⟨q.b,q.ab⟩=⟨q.c,hac⟩ := by
    rcases threeDart_bounded_corner_transition hX t with h|h
    · exact h.1
    · have H := (actualNeighborRotation hX q.a).injective (h.1.trans q.rotate_a.symm)
      exact (q.cd.1 (congrArg Subtype.val H)).elim
  have hcd : actualNeighborRotation hX q.a ⟨q.c,hac⟩=⟨q.d,q.da.symm⟩ := by
    rcases threeDart_bounded_corner_transition hX s with h|h
    · exact h.1
    · have H : q.c=q.b := congrArg Subtype.val (h.1.symm.trans q.rotate_a)
      exact (q.bc.1 H.symm).elim
  have hab : actualNeighborRotation hX q.c ⟨q.a,hac.symm⟩=⟨q.b,q.bc.symm⟩ := by
    rcases threeDart_bounded_corner_transition hX t.rotate.rotate with h|h
    · exact h.1
    · have H : q.a=q.d := congrArg Subtype.val (h.1.symm.trans q.rotate_c)
      exact (q.da.1 H.symm).elim
  have hda : actualNeighborRotation hX q.c ⟨q.d,q.cd⟩=⟨q.a,hac.symm⟩ := by
    rcases threeDart_bounded_corner_transition hX s.rotate with h|h
    · exact h.1
    · have H := (actualNeighborRotation hX q.c).injective (h.1.trans q.rotate_c.symm)
      exact (q.ab.1 (congrArg Subtype.val H)).elim
  have hbopp : actualNeighborRotation hX q.b ⟨q.c,q.bc⟩=⟨q.a,q.ab.symm⟩ :=
    threeDart_exterior_opposite_transition hX t.rotate hbext
  have hdopp : actualNeighborRotation hX q.d ⟨q.a,q.da⟩=⟨q.c,q.cd.symm⟩ :=
    threeDart_exterior_opposite_transition hX s.rotate.rotate hdext
  have HA := fourDart_neighbor_three_cycle_exhausts hX q.a
    ⟨q.b,q.ab⟩ ⟨q.c,hac⟩ ⟨q.d,q.da.symm⟩ hbc hcd q.rotate_a
  have HB := fourDart_neighbor_two_cycle_exhausts hX q.b
    ⟨q.a,q.ab.symm⟩ ⟨q.c,q.bc⟩ q.rotate_b hbopp
  have HC := fourDart_neighbor_three_cycle_exhausts hX q.c
    ⟨q.a,hac.symm⟩ ⟨q.b,q.bc.symm⟩ ⟨q.d,q.cd⟩ hab q.rotate_c hda
  have HD := fourDart_neighbor_two_cycle_exhausts hX q.d
    ⟨q.c,q.cd.symm⟩ ⟨q.a,q.da⟩ q.rotate_d hdopp
  apply fourDart_connected_closed_four_card_le (contactShortGraph X o) hconn q.a q.b q.c q.d
  intro v hv w hvw
  rcases hv with rfl|rfl|rfl|rfl
  · rcases HA ⟨w,hvw⟩ with h|h|h
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
    · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
  · rcases HB ⟨w,hvw⟩ with h|h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
  · rcases HC ⟨w,hvw⟩ with h|h|h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val h)))
  · rcases HD ⟨w,hvw⟩ with h|h
    · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
    · exact Or.inl (congrArg Subtype.val h)

theorem actual_four_dart_first_diagonal_not_short {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfive : 5≤Fintype.card (ContactStarVertex X o)) (e : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) e=e) :
    ¬(contactShortGraph X o).Adj (actualFourDartVertices hX e 0) (actualFourDartVertices hX e 2) := by
  intro hac
  let q := actualFourDartCycle hX hconn (by omega) e hp
  have hbext : actualCyclicSectorRegion hX q.b (actualNeighborIndexEquiv hX q.b ⟨q.a,q.ab.symm⟩)≠
      actualShortTriangleFace hX (fourDartShortDiagonalLeft q hac).rotate := by
    change actualDartRightRegion hX e≠actualShortTriangleFace hX (fourDartShortDiagonalLeft q hac).rotate
    exact actual_four_dart_right_region_ne_triangle hX hconn (by omega) e hp _
  have hdext : actualCyclicSectorRegion hX q.d (actualNeighborIndexEquiv hX q.d ⟨q.c,q.cd.symm⟩)≠
      actualShortTriangleFace hX (fourDartShortDiagonalRight q hac).rotate.rotate := by
    have Hneq := actual_four_dart_right_region_ne_triangle hX hconn (by omega) e hp
      (fourDartShortDiagonalRight q hac).rotate.rotate
    intro he
    apply Hneq
    have Hreg : actualCyclicSectorRegion hX q.d (actualNeighborIndexEquiv hX q.d ⟨q.c,q.cd.symm⟩)=
        actualDartRightRegion hX e :=
      (rightRegion_successor hX (actualFaceSuccessor hX e)).trans (rightRegion_successor hX e)
    exact Hreg.symm.trans he
  have H := fourDart_short_diagonal_connected_card_le_four hX hconn q hac hbext hdext
  omega

theorem actual_four_dart_diagonals_not_short {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfive : 5≤Fintype.card (ContactStarVertex X o)) (e : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) e=e) :
    ¬(contactShortGraph X o).Adj (actualFourDartVertices hX e 0) (actualFourDartVertices hX e 2) ∧
    ¬(contactShortGraph X o).Adj (actualFourDartVertices hX e 1) (actualFourDartVertices hX e 3) := by
  have hp1 : ((actualFaceSuccessor hX)^4) (actualFaceSuccessor hX e)=actualFaceSuccessor hX e := by
    have H := congrArg (actualFaceSuccessor hX) (fourDart_fourth_expanded hX e hp)
    simpa only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using H
  refine ⟨actual_four_dart_first_diagonal_not_short hX hconn hfive e hp,?_⟩
  exact actual_four_dart_first_diagonal_not_short hX hconn hfive (actualFaceSuccessor hX e) hp1

#print axioms fourDart_short_diagonal_connected_card_le_four
#print axioms actual_four_dart_first_diagonal_not_short
#print axioms actual_four_dart_diagonals_not_short
end
end Erdos1084.PaperBCompletion
