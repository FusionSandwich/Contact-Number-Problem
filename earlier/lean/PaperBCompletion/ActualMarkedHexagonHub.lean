import PaperBCompletion.ActualDenseTriangleGoodVertices
import PaperBCompletion.ActualTriangularHub
import PaperBCompletion.ActualShortEdgeCount

/-! The actual seven-contact [6] branch contains a genuine triangular
hub. The hub is an ORIGINAL contact vertex u; the paid centre stays o.
No marked-face registration, fan, valence or hub premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actual_marked_hexagon_unique_nontriangle (hX : UnitSeparated X)
    (hshape : actualNontriangularLengths (o:=o) hX=[6]) :
    ∃f : ActualDartOrbit (o:=o) hX,actualNontriangularOrbits hX={f} ∧
      actualDartOrbitLength hX f=6 ∧
      ∀g : ActualDartOrbit (o:=o) hX,g≠f → actualDartOrbitLength hX g=3 := by
  have Hcount := actualDenseTriangle_sorted_list_sum (o:=o) hX (fun _=>1)
  rw [hshape] at Hcount
  have Hcard : (actualNontriangularOrbits (o:=o) hX).card=1 := by
    simpa using Hcount.symm
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp Hcard
  have Hlength := actualDenseTriangle_sorted_list_sum (o:=o) hX (fun m=>m)
  rw [hshape,hf] at Hlength
  have Hsix : actualDartOrbitLength hX f=6 := by simpa using Hlength.symm
  refine ⟨f,hf,Hsix,?_⟩
  intro g hgf
  by_contra hg
  have Hmem : g∈actualNontriangularOrbits hX :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
  rw [hf,Finset.mem_singleton] at Hmem
  exact hgf Hmem

theorem actual_marked_hexagon_edge_count (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected)
    (hseven : Fintype.card (ContactStarVertex X o)=7)
    (hshape : actualNontriangularLengths (o:=o) hX=[6]) :
    (contactShortGraph X o).edgeFinset.card=12 := by
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have H := actual_orbit_defect_balance hX hconn (by omega)
  rw [←actualNontriangularLengths_defect_sum (o:=o) hX,hshape,hseven] at H
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at H
  omega

/-- Six nontriangular occurrences can touch at most six ORIGINAL vertices.
One of the seven avoids every such occurrence, hence all its sectors are
true actual short triangles. The neighbor witness is derived from degree. -/
theorem actual_marked_hexagon_has_triangular_hub (hX : UnitSeparated X)
    (hconn : (contactShortGraph X o).Connected)
    (hseven : Fintype.card (ContactStarVertex X o)=7)
    (hshape : actualNontriangularLengths (o:=o) hX=[6]) :
    ∃u : ContactStarVertex X o,∃v0 : ActualShortNeighbor u,
      ActualTriangularHubSectors hX u := by
  have Hgood := actualDenseTriangle_good_card_lower_list (o:=o) hX
  rw [hseven,hshape] at Hgood
  norm_num at Hgood
  obtain ⟨u,hu⟩ := Hgood
  have htri := actualDenseTriangle_good_sectors hX hconn (by omega) u hu
  have hdeg := actualDenseTriangle_good_degree hX hconn (by omega) u hu
  have hnon : Nonempty (ActualShortNeighbor u) := Fintype.card_pos_iff.mp (by omega)
  exact ⟨u,Classical.choice hnon,htri⟩

/-- If the paid ORIGINAL centre belongs to X, the independently qualified
hub-income theorem pays beta there. The geometric hub u is not identified
with, or substituted for, the original paid centre o. -/
theorem actual_marked_hexagon_funded (hX : UnitSeparated X) (ho : o∈X)
    (hconn : (contactShortGraph X o).Connected)
    (hseven : Fintype.card (ContactStarVertex X o)=7)
    (hshape : actualNontriangularLengths (o:=o) hX=[6]) :
    paperBMarkPrice≤commonContactIncome X o := by
  obtain ⟨u,v0,htri⟩ := actual_marked_hexagon_has_triangular_hub hX hconn hseven hshape
  exact actual_triangular_hub_funded hX ho u v0 htri

#print axioms actual_marked_hexagon_unique_nontriangle
#print axioms actual_marked_hexagon_edge_count
#print axioms actual_marked_hexagon_has_triangular_hub
#print axioms actual_marked_hexagon_funded
end
end Erdos1084.PaperBCompletion
