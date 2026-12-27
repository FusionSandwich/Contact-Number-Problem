import PaperBCompletion.ActualDartRegionSurjectiveCoverage

/-! Every actual complementary region is reached by the actual dart-orbit
map when the original short graph has vertices and no isolated vertex. No
Jordan, Euler, favorable face assignment or orbit bijection premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

theorem actualRegion_is_cyclicSector {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u0 : ContactStarVertex X o)
    (hnoiso : ∀u : ContactStarVertex X o,∃v : ContactStarVertex X o,(contactShortGraph X o).Adj u v)
    (F : ActualComplementaryFace X o) :
    ∃u : ContactStarVertex X o,∃i : DartAngleIndex u,F=actualCyclicSectorRegion hX u i := by
  obtain ⟨u,p,hpF,hnear⟩ := actualRegion_meets_open_vertex_cap F u0
  obtain ⟨v,huv⟩ := hnoiso u
  have hc : p∈actualComplement X o := by
    obtain ⟨q,_,he⟩ := F.property
    rw [he] at hpF
    exact actualComplementaryRegion_subset X o q hpF
  obtain ⟨i,hpS⟩ := rightSurjective_point_in_cyclicSector hX u ⟨v,huv⟩ p hc hnear
  refine ⟨u,i,?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hne) hpF hpS

theorem actualCyclicSector_is_incoming_rightRegion {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u : ContactStarVertex X o) (i : DartAngleIndex u) :
    ∃d : ActualStarDart X o,actualDartRightRegion hX d=actualCyclicSectorRegion hX u i := by
  let v : ActualShortNeighbor u := (actualNeighborIndexEquiv hX u).symm i
  let d : ActualStarDart X o := ⟨(v.val,u),(contactShortGraph X o).adj_symm v.property⟩
  refine ⟨d,?_⟩
  change actualCyclicSectorRegion hX u (actualNeighborIndexEquiv hX u
    ((actualNeighborIndexEquiv hX u).symm i))=actualCyclicSectorRegion hX u i
  rw [Equiv.apply_symm_apply]

/-- Genuine global surjectivity; injectivity and Euler remain separate. The
explicit u0 excludes the empty contact graph, for which hnoiso is vacuous. -/
theorem actualDartOrbitRegion_surjective {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (u0 : ContactStarVertex X o)
    (hnoiso : ∀u : ContactStarVertex X o,∃v : ContactStarVertex X o,(contactShortGraph X o).Adj u v) :
    Function.Surjective (actualDartOrbitRegion (o:=o) hX) := by
  intro F
  obtain ⟨u,i,hF⟩ := actualRegion_is_cyclicSector hX u0 hnoiso F
  obtain ⟨d,hd⟩ := actualCyclicSector_is_incoming_rightRegion hX u i
  refine ⟨actualDartOrbitClass hX d,?_⟩
  rw [actualDartOrbitRegion_class,hd,←hF]

#print axioms actualRegion_is_cyclicSector
#print axioms actualDartOrbitRegion_surjective
end
end Erdos1084.PaperBCompletion
