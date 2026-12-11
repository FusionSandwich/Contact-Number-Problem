import PaperBCompletion.ActualTraceSubdivisionArcEdges

/-! One original unoriented arc contributes one more refinement edge than
its strict-interior refinement vertices. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Classical
noncomputable section
set_option maxHeartbeats 600000

theorem actualArcMeshEdges_card {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    (actualArcMeshEdges hX d).card=(actualArcMeshVertices hX d).card-1 := by
  let P := actualArcMeshParameters hX d
  let f := complementaryArcPoint (contactStarRay d.fst) (contactStarRay d.snd)
  have hf : Function.Injective f := complementaryArcPoint_injective _ _ (contactStarRay_norm _)
    (contactStarRay_norm _) d.adj.2.le (contactStarRay_inner_le_half hX _ _ d.adj.1)
  have heq : actualArcMeshEdges hX d=(traceOrderSegments P).image (Finset.image f) := by
    ext e
    constructor
    · intro he
      obtain ⟨s,hs,t,ht,hst,hgap,heq⟩ := (actualArcMeshEdges_mem_iff hX d e).mp he
      apply Finset.mem_image.mpr
      refine ⟨{s,t},(traceOrderSegments_mem_iff P _).mpr ⟨s,hs,t,ht,hst,hgap,by ext x; simp⟩,?_⟩
      simpa only [Finset.image_insert,Finset.image_singleton] using heq.symm
    · intro he
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨s,hs,t,ht,hst,hgap,rfl⟩ := (traceOrderSegments_mem_iff P q).mp hq
      apply (actualArcMeshEdges_mem_iff hX d _).mpr
      exact ⟨s,hs,t,ht,hst,hgap,by
        simp only [Finset.image_insert,Finset.image_singleton]
        ext x
        simp [f]⟩
  rw [heq,Finset.card_image_of_injective _ (Finset.image_injective hf),traceOrderSegments_card,
    actualArcMeshParameters_card]

def actualArcStrictMeshVertices {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) : Finset Pt :=
  ((actualArcMeshVertices hX d).erase (contactStarRay d.fst)).erase (contactStarRay d.snd)

theorem actualArcStrictMeshVertices_mem_iff {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) (p : Pt) : p∈actualArcStrictMeshVertices hX d ↔
      p∈actualSubdivisionMeshVertices (o:=o) hX ∧ p∈contactShortArc d.fst d.snd ∧
      p≠contactStarRay d.fst ∧ p≠contactStarRay d.snd := by
  simp only [actualArcStrictMeshVertices,Finset.mem_erase,actualArcMeshVertices,Finset.mem_filter]
  tauto

theorem actualArcMeshEdges_strict_card {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (d : ActualStarDart X o) :
    (actualArcMeshEdges hX d).card=(actualArcStrictMeshVertices hX d).card+1 := by
  have hne : contactStarRay d.fst≠contactStarRay d.snd := fun H=>d.adj.1 (contactStarRay_injective X o H)
  have h0 := actualArcMeshVertices_start hX d
  have h1 := actualArcMeshVertices_end hX d
  have he1 : contactStarRay d.snd∈(actualArcMeshVertices hX d).erase (contactStarRay d.fst) :=
    Finset.mem_erase.mpr ⟨hne.symm,h1⟩
  have hc0 := Finset.card_erase_add_one h0
  have hc1 := Finset.card_erase_add_one he1
  have hcE := actualArcMeshEdges_card hX d
  unfold actualArcStrictMeshVertices
  omega

#print axioms actualArcMeshEdges_card
#print axioms actualArcStrictMeshVertices_mem_iff
#print axioms actualArcMeshEdges_strict_card
end
end Erdos1084.PaperBCompletion
