import PaperBCompletion.ActualMeshAuxPointLabels
import PaperBCompletion.ActualProperTriangleMeasure

/-! Actual auxiliary-component cells are finite unions of CLOSED actual
facets. Their free portions form a disjoint OPEN partition of the genuine
complement, derived from pointwise dual consistency. Hence every genuine
connected complementary region belongs to one actual dual component.
No path/Jordan, disk-face, or supplied region-label premise is used. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def actualAuxComponentClosedCell {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (D : ActualAuxDualComponent (o:=o) hX) : Set UnitDirections := by
  classical
  exact ⋃i : ActualOriginalMeshFacet (o:=o) hX,
    if (actualAuxDualGraph hX).connectedComponentMk i=D then
      sphericalMinorTriangle (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i).1
        (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i).2.1
        (actualMeshFacetTriple (actualOriginalPlaneMesh (o:=o) hX) i).2.2 else ∅

def actualAuxFreeCell {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (D : ActualAuxDualComponent (o:=o) hX) : Set UnitDirections :=
  actualComplement X o∩actualAuxComponentClosedCell hX D

theorem actualAuxClosedCell_mem {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (D : ActualAuxDualComponent (o:=o) hX) (p : UnitDirections) :
    p∈actualAuxComponentClosedCell hX D ↔ ∃i : ActualOriginalMeshFacet (o:=o) hX,
      (actualAuxDualGraph hX).connectedComponentMk i=D ∧ (p:Pt)∈actualFacetCone i.val := by
  classical
  constructor
  · intro hp
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    by_cases he : (actualAuxDualGraph hX).connectedComponentMk i=D
    · rw [if_pos he] at hi
      exact ⟨i,he,hi⟩
    · rw [if_neg he] at hi
      exact hi.elim
  · rintro ⟨i,he,hp⟩
    exact Set.mem_iUnion.mpr ⟨i,by rw [if_pos he];exact hp⟩

theorem actualAuxClosedCell_isClosed {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (D : ActualAuxDualComponent (o:=o) hX) : IsClosed (actualAuxComponentClosedCell hX D) := by
  classical
  apply isClosed_iUnion_of_finite
  intro i
  split_ifs
  · exact actual_proper_triangle_isClosed (actualMeshFacetTriple_proper _ i)
  · exact isClosed_empty

theorem actualAuxClosedCell_label {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (D : ActualAuxDualComponent (o:=o) hX) (p : UnitDirections) (hfree : p∉actualSphericalTrace X o) :
    p∈actualAuxComponentClosedCell hX D ↔ actualAuxPointComponent hX p=D := by
  constructor
  · intro hp
    obtain ⟨i,hi,hpi⟩ := (actualAuxClosedCell_mem hX D p).mp hp
    exact (actualAuxPointComponent_eq_of_facet hX p hfree i hpi).trans hi
  · intro he
    apply (actualAuxClosedCell_mem hX D p).mpr
    exact ⟨actualMeshPointFacet _ p,he,actualMeshPointFacet_contains _ p⟩

theorem actualAuxFreeCell_mem {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (D : ActualAuxDualComponent (o:=o) hX) (p : UnitDirections) :
    p∈actualAuxFreeCell hX D ↔ p∈actualComplement X o ∧ actualAuxPointComponent hX p=D := by
  constructor
  · rintro ⟨hp,hD⟩
    exact ⟨hp,(actualAuxClosedCell_label hX D p hp).mp hD⟩
  · rintro ⟨hp,hD⟩
    exact ⟨hp,(actualAuxClosedCell_label hX D p hp).mpr hD⟩

theorem actualAuxFreeCell_isOpen {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (D : ActualAuxDualComponent (o:=o) hX) : IsOpen (actualAuxFreeCell hX D) := by
  classical
  let other : Set UnitDirections := ⋃E : ActualAuxDualComponent (o:=o) hX,
    if E=D then ∅ else actualAuxComponentClosedCell hX E
  have hclosed : IsClosed other := by
    apply isClosed_iUnion_of_finite
    intro E;split_ifs
    · exact isClosed_empty
    · exact actualAuxClosedCell_isClosed hX E
  have heq : actualAuxFreeCell hX D=actualComplement X o∩otherᶜ := by
    ext p
    constructor
    · intro hp
      obtain ⟨hfree,hlabel⟩ := (actualAuxFreeCell_mem hX D p).mp hp
      refine ⟨hfree,?_⟩
      intro hother
      obtain ⟨E,hE⟩ := Set.mem_iUnion.mp hother
      by_cases he : E=D
      · rw [if_pos he] at hE;exact hE.elim
      · rw [if_neg he] at hE
        have hlabelE := (actualAuxClosedCell_label hX E p hfree).mp hE
        exact he (hlabelE.symm.trans hlabel)
    · rintro ⟨hfree,hnot⟩
      apply (actualAuxFreeCell_mem hX D p).mpr
      refine ⟨hfree,?_⟩
      by_contra hne
      apply hnot
      refine Set.mem_iUnion.mpr ⟨actualAuxPointComponent hX p,?_⟩
      rw [if_neg hne]
      exact (actualAuxClosedCell_label hX _ p hfree).mpr rfl
  rw [heq]
  exact (actualComplement_isOpen X o).inter hclosed.isOpen_compl

theorem actualAuxFreeCell_pairwiseDisjoint {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    Pairwise (fun D E : ActualAuxDualComponent (o:=o) hX=>Disjoint (actualAuxFreeCell hX D) (actualAuxFreeCell hX E)) := by
  intro D E hne
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hD := ((actualAuxFreeCell_mem hX D p).mp hp).2
  have hE := ((actualAuxFreeCell_mem hX E p).mp hq).2
  exact hne (hD.symm.trans hE)

theorem actualAuxFreeCells_cover {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    (⋃D : ActualAuxDualComponent (o:=o) hX,actualAuxFreeCell hX D)=actualComplement X o := by
  ext p
  constructor
  · intro hp
    obtain ⟨D,hD⟩ := Set.mem_iUnion.mp hp
    exact ((actualAuxFreeCell_mem hX D p).mp hD).1
  · intro hp
    exact Set.mem_iUnion.mpr ⟨actualAuxPointComponent hX p,(actualAuxFreeCell_mem hX _ p).mpr ⟨hp,rfl⟩⟩

theorem actualComplementaryFace_one_auxCell {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : ∃D : ActualAuxDualComponent (o:=o) hX,F.val⊆actualAuxFreeCell hX D := by
  classical
  have hsub : F.val⊆actualComplement X o := by
    obtain ⟨q,hq,he⟩ := F.property
    rw [he];exact actualComplementaryRegion_subset X o q
  have hpre : IsPreconnected F.val := by
    obtain ⟨q,hq,he⟩ := F.property
    rw [he];exact (actualComplementaryRegion_isConnected hq).2
  obtain ⟨p,hp⟩ := actualComplementaryFace_nonempty F
  let D : ActualAuxDualComponent (o:=o) hX := actualAuxPointComponent (o:=o) hX p
  have hpD : p∈actualAuxFreeCell hX D := (actualAuxFreeCell_mem hX D p).mpr ⟨hsub hp,rfl⟩
  let other : Set UnitDirections := ⋃E : ActualAuxDualComponent (o:=o) hX,
    if E=D then ∅ else actualAuxFreeCell hX E
  have hopen : IsOpen other := by
    apply isOpen_iUnion
    intro E;split_ifs
    · exact isOpen_empty
    · exact actualAuxFreeCell_isOpen hX E
  have hdisj : Disjoint (actualAuxFreeCell hX D) other := by
    apply Set.disjoint_left.mpr
    intro q hq ho
    obtain ⟨E,hE⟩ := Set.mem_iUnion.mp ho
    by_cases he : E=D
    · rw [if_pos he] at hE;exact hE.elim
    · rw [if_neg he] at hE
      exact Set.disjoint_left.mp (actualAuxFreeCell_pairwiseDisjoint hX (Ne.symm he)) hq hE
  have hcover : F.val⊆actualAuxFreeCell hX D∪other := by
    intro q hq
    have hfree := hsub hq
    by_cases he : actualAuxPointComponent hX q=D
    · exact Or.inl ((actualAuxFreeCell_mem hX D q).mpr ⟨hfree,he⟩)
    · right
      refine Set.mem_iUnion.mpr ⟨actualAuxPointComponent hX q,?_⟩
      rw [if_neg he]
      exact (actualAuxFreeCell_mem hX _ q).mpr ⟨hfree,rfl⟩
  exact ⟨D,IsPreconnected.subset_left_of_subset_union (actualAuxFreeCell_isOpen hX D) hopen
    hdisj hcover ⟨p,hp,hpD⟩ hpre⟩

#print axioms actualAuxFreeCell_isOpen
#print axioms actualAuxFreeCells_cover
#print axioms actualComplementaryFace_one_auxCell
end
end Erdos1084.PaperBCompletion
