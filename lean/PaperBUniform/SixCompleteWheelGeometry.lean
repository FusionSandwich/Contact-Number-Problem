import PaperBUniform.SixSingleQuadrilateralExclusion
import PaperBCompletion.ActualMarkedHexagonHub

/-! At ten short edges the pentagon is the sole nontriangular face.
There is a triangular hub and the whole six-contact star is its wheel. -/
namespace Erdos1084.PaperBUniform

open Classical Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

theorem actual_six_ten_edges_complete_wheel (hOuter : GeneralSphericalOuterIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 10) :
    ∃ (u : ContactStarVertex X o) (d : Fintype.card (ActualShortNeighbor u) = 5),
      Function.Bijective (actualSortedWheelSites hX u d) ∧
      ∀ i : Fin 5, (contactShortGraph X o).Adj
        (actualSortedWheelSites hX u d i.succ) (actualSortedWheelSites hX u d (i+1).succ) := by
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hconn : (contactShortGraph X o).Connected :=
    actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  have hshape : actualNontriangularLengths (o:=o) hX = [5] := by
    rcases actual_six_dense_nontriangular_faces hOuter X hX o hd (by omega) with h | h
    · exact h.2
    · omega
  have hgood := actualDenseTriangle_good_card_lower_list (o:=o) hX
  rw [hc,hshape] at hgood
  norm_num at hgood
  obtain ⟨u,hu⟩ := hgood
  have htri := actualDenseTriangle_good_sectors hX hconn (by omega) u hu
  have hdeg := actualDenseTriangle_good_degree hX hconn (by omega) u hu
  have hnon : Nonempty (ActualShortNeighbor u) := Fintype.card_pos_iff.mp (by omega)
  let v₀ := Classical.choice hnon
  let d := actual_triangular_hub_degree hX u v₀ htri
  have hi := actualSortedWheelSites_injective hX u d
  have hbij : Function.Bijective (actualSortedWheelSites hX u d) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,(Fintype.card_fin 6).trans hc.symm⟩
  exact ⟨u,d,hbij,actual_triangular_hub_sorted_rim hX u v₀ htri⟩

#print axioms actual_six_ten_edges_complete_wheel
end
end Erdos1084.PaperBUniform
