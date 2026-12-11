import PaperBCompletion.ActualComplementaryTrace
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! Genuine complementary components, counted once as sets. This establishes a
countable measurable area partition, not the finite Euler/dart identification. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

def ActualComplementaryFace (X : Finset Pt) (o : Pt) :=
  {F : Set UnitDirections // ∃p∈actualComplement X o,F=actualComplementaryRegion X o p}

theorem actualComplementaryFace_isOpen {X : Finset Pt} {o : Pt} (F : ActualComplementaryFace X o) :
    IsOpen F.val := by
  obtain ⟨p,_,he⟩ := F.property
  rw [he]
  exact actualComplementaryRegion_isOpen X o p

theorem actualComplementaryFace_nonempty {X : Finset Pt} {o : Pt} (F : ActualComplementaryFace X o) :
    F.val.Nonempty := by
  obtain ⟨p,hp,he⟩ := F.property
  rw [he]
  exact ⟨p,mem_connectedComponentIn hp⟩

theorem actualComplementaryFace_pairwiseDisjoint (X : Finset Pt) (o : Pt) :
    Pairwise (fun F G : ActualComplementaryFace X o=>Disjoint F.val G.val) := by
  intro F G hne
  obtain ⟨p,_,hp⟩ := F.property
  obtain ⟨q,_,hq⟩ := G.property
  rcases actualComplementaryRegion_eq_or_disjoint X o p q with he|hd
  · exact False.elim (hne (Subtype.ext (hp.trans (he.trans hq.symm))))
  · rw [hp,hq]
    exact hd

instance actualComplementaryFace_countable (X : Finset Pt) (o : Pt) :
    Countable (ActualComplementaryFace X o) :=
  (actualComplementaryFace_pairwiseDisjoint X o).countable_of_isOpen_disjoint
    actualComplementaryFace_isOpen actualComplementaryFace_nonempty

theorem actualComplement_eq_union_faces (X : Finset Pt) (o : Pt) :
    actualComplement X o=⋃F : ActualComplementaryFace X o,F.val := by
  apply Set.Subset.antisymm
  · intro p hp
    exact Set.mem_iUnion.mpr ⟨⟨actualComplementaryRegion X o p,⟨p,hp,rfl⟩⟩,
      mem_connectedComponentIn hp⟩
  · intro p hp
    obtain ⟨F,hF⟩ := Set.mem_iUnion.mp hp
    obtain ⟨q,_,hq⟩ := F.property
    rw [hq] at hF
    exact actualComplementaryRegion_subset X o q hF

/-- Every actual angular area is assigned once, irrespective of disconnected
components, isolated vertices, bridges or repeated boundary occurrences. -/
theorem actualComplementaryFace_solidAngle_sum {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    (∑'F : ActualComplementaryFace X o,solidAngle F.val)=ENNReal.ofReal (4*Real.pi) := by
  rw [←measure_iUnion (actualComplementaryFace_pairwiseDisjoint X o)
    (fun F=>(actualComplementaryFace_isOpen F).measurableSet),←actualComplement_eq_union_faces]
  change solidAngle (actualSphericalTrace X o)ᶜ=_
  rw [measure_compl (actualSphericalTrace_isCompact X o).isClosed.measurableSet
    (by rw [actualSphericalTrace_solidAngle_zero hX];exact ENNReal.zero_ne_top),
    actualSphericalTrace_solidAngle_zero hX,tsub_zero,solidAngle_univ]

/-- Every actual physical free direction lies in a genuine face; no face witness
or favorable area data is supplied. -/
theorem contactFree_mem_actualComplementaryFace (X : Finset Pt) (o : Pt)
    (p : UnitDirections) (hp : p∈contactFreeUnitDirections X o) :
    ∃!F : ActualComplementaryFace X o,p∈F.val := by
  have hc := contactFree_subset_actualComplement X o hp
  let F : ActualComplementaryFace X o := ⟨actualComplementaryRegion X o p,⟨p,hc,rfl⟩⟩
  refine ⟨F,mem_connectedComponentIn hc,?_⟩
  intro G hG
  by_contra hne
  exact Set.disjoint_left.mp (actualComplementaryFace_pairwiseDisjoint X o hne) hG
    (mem_connectedComponentIn hc)

/-- Literal physical free area decomposes over genuine regions, once per point. -/
theorem actualComplementaryFace_contactFree_sum (X : Finset Pt) (o : Pt) :
    (∑'F : ActualComplementaryFace X o,
      solidAngle (F.val ∩ contactFreeUnitDirections X o))=
        solidAngle (contactFreeUnitDirections X o) := by
  have hd : Pairwise (fun F G : ActualComplementaryFace X o=>
      Disjoint (F.val ∩ contactFreeUnitDirections X o) (G.val ∩ contactFreeUnitDirections X o)) := by
    intro F G hne
    exact (actualComplementaryFace_pairwiseDisjoint X o hne).mono inter_subset_left inter_subset_left
  have hm (F : ActualComplementaryFace X o) :
      MeasurableSet (F.val ∩ contactFreeUnitDirections X o) :=
    (actualComplementaryFace_isOpen F).measurableSet.inter
      (contactFreeUnitDirections_isClosed X o).measurableSet
  rw [←measure_iUnion hd hm]
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨F,hF⟩ := Set.mem_iUnion.mp hp
    exact hF.2
  · intro hp
    obtain ⟨F,hF,_⟩ := contactFree_mem_actualComplementaryFace X o p hp
    exact Set.mem_iUnion.mpr ⟨F,hF,hp⟩

#print axioms actualComplementaryFace_countable
#print axioms actualComplementaryFace_solidAngle_sum
#print axioms contactFree_mem_actualComplementaryFace
#print axioms actualComplementaryFace_contactFree_sum
end
end Erdos1084.PaperBCompletion
