import PaperBCompletion.ActualFourDartDistinct
import PaperBCompletion.ActualTriangularHubGeometry

/-! Four distinct ORIGINAL incoming-sector vertices cannot all bound a
true short-triangle region. Only the qualified ONE-sector hub/corner lemma
is used, not an assumed triangle-face orbit converse. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem fourDart_injective_not_in_three {A : Type*} [DecidableEq A]
    (v : Fin 4→A) (hv : Function.Injective v) (a b c : A)
    (hall : ∀i,v i=a ∨ v i=b ∨ v i=c) : False := by
  let S := Finset.univ.image v
  have hcard : S.card=4 := by
    change (Finset.univ.image v).card=4
    rw [Finset.card_image_of_injective _ hv]
    simp
  have hsub : S⊆{a,b,c} := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hall i
  have H := Finset.card_le_card hsub
  have hthree : ({a,b,c}:Finset A).card≤3 := by
    calc
      _≤({b,c}:Finset A).card+1 := Finset.card_insert_le _ _
      _≤(({c}:Finset A).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _=3 := by simp
  omega

theorem fourDart_right_region_triangle_corner {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (d : ActualStarDart X o) (t : ActualShortTriangle X o)
    (hreg : actualDartRightRegion hX d=actualShortTriangleFace hX t) :
    d.snd=t.a ∨ d.snd=t.b ∨ d.snd=t.c := by
  exact actual_triangular_sector_hub_is_corner hX d.snd
    (actualNeighborIndexEquiv hX d.snd ⟨d.fst,d.adj.symm⟩) t hreg

theorem actual_four_dart_right_region_ne_triangle {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4≤Fintype.card (ContactStarVertex X o)) (d : ActualStarDart X o)
    (hp : ((actualFaceSuccessor hX)^4) d=d) (t : ActualShortTriangle X o) :
    actualDartRightRegion hX d≠actualShortTriangleFace hX t := by
  intro hreg
  let d1 := actualFaceSuccessor hX d
  let d2 := actualFaceSuccessor hX d1
  let d3 := actualFaceSuccessor hX d2
  have hreg1 : actualDartRightRegion hX d1=actualShortTriangleFace hX t :=
    (rightRegion_successor hX d).trans hreg
  have hreg2 : actualDartRightRegion hX d2=actualShortTriangleFace hX t :=
    (rightRegion_successor hX d1).trans hreg1
  have hreg3 : actualDartRightRegion hX d3=actualShortTriangleFace hX t :=
    (rightRegion_successor hX d2).trans hreg2
  have h1 := fourDart_right_region_triangle_corner hX d t hreg
  have h2 := fourDart_right_region_triangle_corner hX d1 t hreg1
  have h3 := fourDart_right_region_triangle_corner hX d2 t hreg2
  have h0 := fourDart_right_region_triangle_corner hX d3 t hreg3
  have hend : d3.snd=d.fst := by
    have H := congrArg (fun e : ActualStarDart X o=>e.fst) (fourDart_fourth_expanded hX d hp)
    simpa only [actualFaceSuccessor_adjacent] using H
  rw [hend] at h0
  apply fourDart_injective_not_in_three (actualFourDartVertices hX d)
    (actual_four_dart_vertices_distinct_of_period hX hconn hfour d hp) t.a t.b t.c
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

#print axioms fourDart_injective_not_in_three
#print axioms fourDart_right_region_triangle_corner
#print axioms actual_four_dart_right_region_ne_triangle
end
end Erdos1084.PaperBCompletion
