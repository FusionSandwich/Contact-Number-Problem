import PaperBCompletion.ActualShortTriangleRegionsTrace

/-! The actual positive minor interior is a genuine complementary region,
with no Jordan/Euler or graph-face premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

/-- General component maximality across an actually blocked boundary. -/
theorem actual_component_eq_of_open_preconnected {X : Finset Pt} {o : Pt}
    (S : Set UnitDirections) (hopen : IsOpen S) (hpre : IsPreconnected S)
    (hsub : S⊆actualComplement X o)
    (hb : closure S \ S⊆actualSphericalTrace X o)
    (p : UnitDirections) (hp : p∈S) : actualComplementaryRegion X o p=S := by
  have hcomp : p∈actualComplement X o := hsub hp
  apply Set.Subset.antisymm
  · apply (actualComplementaryRegion_isConnected hcomp).isPreconnected.subset_of_closure_inter_subset hopen
    · exact ⟨p,mem_connectedComponentIn hcomp,hp⟩
    · intro q hq
      by_contra hn
      exact (actualComplementaryRegion_subset X o p hq.2) (hb ⟨hq.1,hn⟩)
  · exact hpre.subset_connectedComponentIn hp hsub

theorem actualShortTriangle_closure_boundary_subset_trace {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    closure (actualShortTriangleInterior hX t) \ actualShortTriangleInterior hX t⊆
      actualSphericalTrace X o := by
  have hclosed : closure (actualShortTriangleInterior hX t)⊆actualShortTriangleClosed hX t :=
    closure_minimal (fun p hp i=>(hp i).le) (actualShortTriangleClosed_isClosed hX t)
  intro p hp
  exact shortTriangleClosed_boundary_subset_trace hX t ⟨hclosed hp.1,hp.2⟩

theorem actualShortTriangle_component_eq {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (p : UnitDirections)
    (hp : p∈actualShortTriangleInterior hX t) :
    actualComplementaryRegion X o p=actualShortTriangleInterior hX t :=
  actual_component_eq_of_open_preconnected _ (actualShortTriangleInterior_isOpen hX t)
    (actualShortTriangleInterior_isPreconnected hX t) (actualShortTriangleInterior_subset_complement hX t)
    (actualShortTriangle_closure_boundary_subset_trace hX t) p hp

noncomputable def actualShortTriangleFace {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) : ActualComplementaryFace X o := by
  let p := Classical.choose (actualShortTriangleInterior_nonempty hX t)
  have hp := Classical.choose_spec (actualShortTriangleInterior_nonempty hX t)
  exact ⟨actualShortTriangleInterior hX t,⟨p,actualShortTriangleInterior_subset_complement hX t hp,
    (actualShortTriangle_component_eq hX t p hp).symm⟩⟩

theorem actualShortTriangleFace_val {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    (actualShortTriangleFace hX t).val=actualShortTriangleInterior hX t := by
  rfl

#print axioms actual_component_eq_of_open_preconnected
#print axioms actualShortTriangle_closure_boundary_subset_trace
#print axioms actualShortTriangle_component_eq
#print axioms actualShortTriangleFace_val
end
end Erdos1084.PaperBCompletion
