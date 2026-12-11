import PaperBCompletion.ActualFourDartRotation
import Mathlib.Tactic.FinCases

/-! A repeated opposite vertex in an actual four-step rim closes a
three-vertex component. Connected graphs with N>=4 therefore give a
literal four-distinct original cycle, without a face realization premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem fourDart_repeat_first_third_card_le {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (d : ActualStarDart X o) (hp : ((actualFaceSuccessor hX)^4) d=d)
    (hrep : (actualFaceSuccessor hX (actualFaceSuccessor hX d)).fst=d.fst) :
    Fintype.card (ContactStarVertex X o)≤3 := by
  let d1 := actualFaceSuccessor hX d
  let d2 := actualFaceSuccessor hX d1
  let d3 := actualFaceSuccessor hX d2
  have hclose : actualFaceSuccessor hX d3=d := fourDart_fourth_expanded hX d hp
  have hrev1 : d1=d.symm := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact actualFaceSuccessor_adjacent hX d
    · exact (actualFaceSuccessor_adjacent hX d1).symm.trans hrep
  have hrev3 : d3=d2.symm := by
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · exact actualFaceSuccessor_adjacent hX d2
    · have H := congrArg (fun q : ActualStarDart X o=>q.fst) hclose
      have H' : d3.snd=d.fst := by simpa only [actualFaceSuccessor_adjacent] using H
      exact H'.trans hrep.symm
  have hrot : actualDartRotation hX d=d2 := by
    change actualFaceSuccessor hX d.symm=d2
    rw [←hrev1]
  have hrot2 : actualDartRotation hX d2=d := by
    change actualFaceSuccessor hX d2.symm=d
    rw [←hrev3]
    exact hclose
  have hleaf1 : actualDartRotation hX d.symm=d.symm := by
    change actualFaceSuccessor hX d=d.symm
    exact hrev1
  have hleaf3 : actualDartRotation hX d2.symm=d2.symm := by
    change actualFaceSuccessor hX d2=d2.symm
    exact hrev3
  have hhub := fourDart_rotation_two_darts_exhausts hX d d2 hrep.symm hrot hrot2
  have hleafB := actual_rotation_fixed_neighbor_exhausts hX d.symm hleaf1
  have hleafD := actual_rotation_fixed_neighbor_exhausts hX d2.symm hleaf3
  apply threeDart_connected_closed_triple_card_le (contactShortGraph X o) hconn d.fst d.snd d2.snd
  intro v hv w hvw
  rcases hv with rfl|rfl|rfl
  · exact (hhub ⟨w,hvw⟩).elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inr (Or.inr h))
  · exact Or.inl (hleafB ⟨w,hvw⟩)
  · exact Or.inl ((hleafD ⟨w,hvw⟩).trans hrep)

theorem actual_four_dart_vertices_distinct_of_period {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) (d : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) d=d) : Function.Injective (actualFourDartVertices hX d) := by
  classical
  have HR := actual_four_dart_rim_adjacencies hX d hp
  have h01 : actualFourDartVertices hX d 0≠actualFourDartVertices hX d 1 := HR.1.1
  have h12 : actualFourDartVertices hX d 1≠actualFourDartVertices hX d 2 := HR.2.1.1
  have h23 : actualFourDartVertices hX d 2≠actualFourDartVertices hX d 3 := HR.2.2.1.1
  have h30 : actualFourDartVertices hX d 3≠actualFourDartVertices hX d 0 := HR.2.2.2.1
  have h02 : actualFourDartVertices hX d 0≠actualFourDartVertices hX d 2 := by
    intro he
    have hrep : (actualFaceSuccessor hX (actualFaceSuccessor hX d)).fst=d.fst := by
      change d.fst=(actualFaceSuccessor hX d).snd at he
      exact (actualFaceSuccessor_adjacent hX (actualFaceSuccessor hX d)).trans he.symm
    have H := fourDart_repeat_first_third_card_le hX hconn d hp hrep
    omega
  have h13 : actualFourDartVertices hX d 1≠actualFourDartVertices hX d 3 := by
    intro he
    have hp1 : ((actualFaceSuccessor hX)^4) (actualFaceSuccessor hX d)=actualFaceSuccessor hX d := by
      have H := congrArg (actualFaceSuccessor hX) (fourDart_fourth_expanded hX d hp)
      simpa only [pow_succ,pow_zero,Equiv.Perm.mul_apply,Equiv.Perm.one_apply] using H
    have hrep : (actualFaceSuccessor hX (actualFaceSuccessor hX (actualFaceSuccessor hX d))).fst=
        (actualFaceSuccessor hX d).fst := by
      change d.snd=(actualFaceSuccessor hX (actualFaceSuccessor hX d)).snd at he
      simp only [actualFaceSuccessor_adjacent]
      exact he.symm
    have H := fourDart_repeat_first_third_card_le hX hconn (actualFaceSuccessor hX d) hp1 hrep
    omega
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem actual_four_dart_vertices_distinct {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f=4) (d : ActualOrbitDart hX f) :
    Function.Injective (actualFourDartVertices hX d.val) :=
  actual_four_dart_vertices_distinct_of_period hX hconn hfour d.val
    (actual_orbit_length_four_fourth hX f hlen d)

#print axioms fourDart_repeat_first_third_card_le
#print axioms actual_four_dart_vertices_distinct_of_period
#print axioms actual_four_dart_vertices_distinct
end
end Erdos1084.PaperBCompletion
