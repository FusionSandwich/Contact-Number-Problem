import PaperBCompletion.ActualDisconnectedElevenArea
import PaperBCompletion.ActualIsolatedCapNumerics
import PaperBCompletion.ActualWholeWalkPerimeterMain

/-! UNQUALIFIED OFFLINE candidate. Actual ORIGINAL disconnected eleven
contacts cannot have23 short edges, using only the explicit UNIVERSAL
classical outer-isoperimetry input. Actual restriction,original isolate,
quad placement,free cap area,fourteen triangle count/area,profile and
coarse free envelope are ALL derived; no favourable admission premises. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {X : Finset Pt} {o : Pt}

theorem actual_disconnected_eleven_twenty_three_impossible
    (hOuter : GeneralSphericalOuterIsoperimetry) (hX : UnitSeparated X)
    (hN : Fintype.card (ContactStarVertex X o)=11)
    (hd : ¬(contactShortGraph X o).Connected)
    (hE : (contactShortGraph X o).edgeFinset.card=23) : False := by
  obtain ⟨D,hNY,hEY,u,hu,hIso,f,hf,hcap,hfree,htri⟩ :=
    actual_disconnected_eleven_twenty_three_isolated_quad hX hN hd hE
  let S := actualShortComponentVertices D
  let Y := actualContactStarSubsetSites S
  let hY : UnitSeparated Y := actualContactStarSubsetSites_unitSeparated hX S
  change Fintype.card (ContactStarVertex Y o)=10 at hNY
  change (contactShortGraph Y o).edgeFinset.card=23 at hEY
  letI : Nontrivial (ContactStarVertex Y o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have HC : (contactShortGraph Y o).Connected :=
    (actualContactStarSubsetGraphIso S).connected_iff.mpr (actualShortComponentVertices_connected D)
  let F := actualDartOrbitRegion hY f
  let A := solidAngle.real F.val
  let Z := solidAngle.real (F.val∩actualRFree Y o)
  have Hlen : actualWholeWalkLength hY F=4 :=
    (disconnectedEleven_wholeWalkLength_orbit hY HC f).trans hf
  have Harea : A≤4*Real.pi-14*triangleBaseArea :=
    disconnectedEleven_quad_area_after_fourteen_triangles hY HC (by omega) f hf htri
  have Hprofile := actual_whole_walk_perimeter_strict_length hOuter hY HC F
  rw [Hlen] at Hprofile
  change Real.sqrt (A*(4*Real.pi-A))<(4:ℝ)*triangleThreshold at Hprofile
  have HA0 : 0≤A := ENNReal.toReal_nonneg
  have HA := isolated_quad_area_le_twelve_fifths A HA0 Harea Hprofile
  have Hcoarse := actualWholeWalk_Rfree_coarse_upper hY HC F
  rw [Hlen] at Hcoarse
  change Z≤Real.sqrt (2/3)*A-((4:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+
    (4:ℝ)*lensClosed (1/2)/2 at Hcoarse
  have HZquad : Z≤Real.sqrt (2/3)*A-2*Real.pi*(1-Real.sqrt (2/3))+2*lensClosed (1/2) := by
    nlinarith only [Hcoarse]
  have HZ : Z<1 := isolated_quad_Rfree_lt_one A Z HA HZquad
  change 2*Real.pi*(1-Real.sqrt (2/3))≤Z at hfree
  exact (not_lt_of_ge hfree) (HZ.trans isolated_Rcap_area_gt_one)

/-- The E<=23 disconnected count is derived first; the ONLY remaining
integer case is excluded above. Universal outer-isoperimetry remains an
honest classical input,not a supplied packing-specific face admission. -/
theorem actual_disconnected_eleven_edges_le_twenty_two
    (hOuter : GeneralSphericalOuterIsoperimetry) (hX : UnitSeparated X)
    (hN : Fintype.card (ContactStarVertex X o)=11)
    (hd : ¬(contactShortGraph X o).Connected) :
    (contactShortGraph X o).edgeFinset.card≤22 := by
  have H := actual_disconnected_edge_deficit_ten hX (by omega) (by omega) hd
  by_contra hbad
  have hE : (contactShortGraph X o).edgeFinset.card=23 := by omega
  exact actual_disconnected_eleven_twenty_three_impossible hOuter hX hN hd hE

/-- The last original eleven-contact dense case is connected. This wrapper
consumes the derived disconnected bound,not a supplied connectivity premise. -/
theorem actual_eleven_dense_short_graph_connected
    (hOuter : GeneralSphericalOuterIsoperimetry) (hX : UnitSeparated X)
    (hN : Fintype.card (ContactStarVertex X o)=11)
    (hdense : 23≤(contactShortGraph X o).edgeFinset.card) :
    (contactShortGraph X o).Connected := by
  by_contra hd
  have H := actual_disconnected_eleven_edges_le_twenty_two hOuter hX hN hd
  omega

#print axioms actual_disconnected_eleven_twenty_three_impossible
#print axioms actual_disconnected_eleven_edges_le_twenty_two
#print axioms actual_eleven_dense_short_graph_connected
end
end Erdos1084.PaperBCompletion
