import PaperBCompletion.ActualDartRegionInjectiveMeshStep
import PaperBCompletion.ActualDartRegionInjectiveInitialConforming

/-! The genuine finite initial mesh: eight closed orthant triangles, proper,
conforming at literal common vertices and edges, covering every actual ray. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def actualInitialFacet (τ : Fin 3→Bool) : Pt×Pt×Pt :=
  (injectiveInitialVertex τ 0,injectiveInitialVertex τ 1,injectiveInitialVertex τ 2)

theorem actualInitialFacet_proper (τ : Fin 3→Bool) :
    ActualProperConeTriangle (actualInitialFacet τ).1 (actualInitialFacet τ).2.1
      (actualInitialFacet τ).2.2 := by
  refine ⟨injectiveInitialVertex_norm τ 0,injectiveInitialVertex_norm τ 1,
    injectiveInitialVertex_norm τ 2,injectiveInitialTriple_linearIndependent τ,?_,?_,?_⟩
  all_goals dsimp only [actualInitialFacet]
  · rw [injectiveInitialVertex_pair_inner τ 0 1 (by decide)]
  · rw [injectiveInitialVertex_pair_inner τ 0 2 (by decide)]
  · rw [injectiveInitialVertex_pair_inner τ 1 2 (by decide)]

def actualInitialMesh : ActualFiniteProperConformingCover := by
  classical
  let keys : Finset (Set Pt) := Finset.univ.image (fun τ : Fin 3→Bool=>actualFacetVertices (actualInitialFacet τ))
  refine ⟨keys,?_,?_,?_⟩
  · intro S hS
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨actualInitialFacet τ,actualInitialFacet_proper τ,rfl⟩
  · intro S hS T hT
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨υ,hυ,rfl⟩ := Finset.mem_image.mp hT
    have htRep := (actualFacetRepresentative_spec (actualFacetVertices (actualInitialFacet τ))
      ⟨actualInitialFacet τ,actualInitialFacet_proper τ,rfl⟩).2
    have huRep := (actualFacetRepresentative_spec (actualFacetVertices (actualInitialFacet υ))
      ⟨actualInitialFacet υ,actualInitialFacet_proper υ,rfl⟩).2
    exact meshKey_conforming_transport _ _ _ _ _ _ _ _ _ _ _ _ htRep.symm huRep.symm
      (injectiveInitialOctants_conforming τ υ)
  · apply Set.eq_univ_of_forall
    intro p
    let τ : Fin 3→Bool := fun i=>if 0≤p i then true else false
    have hp : p∈nonnegativeThreeCone (actualInitialFacet τ).1 (actualInitialFacet τ).2.1
        (actualInitialFacet τ).2.2 := by
      apply (injectiveInitialCone_iff τ p).mpr
      intro i
      by_cases hi : 0≤p i
      · simpa [τ,injectiveInitialSign,hi] using hi
      · have hn : p i≤0 := le_of_not_ge hi
        simpa [τ,injectiveInitialSign,hi] using hn
    refine Set.mem_iUnion.mpr ⟨actualFacetVertices (actualInitialFacet τ),Set.mem_iUnion.mpr ⟨?_,?_⟩⟩
    · exact Finset.mem_image.mpr ⟨τ,Finset.mem_univ _,rfl⟩
    · rw [actualFacetCone_of_proper (actualInitialFacet τ) (actualInitialFacet_proper τ)]
      exact hp

#print axioms actualInitialFacet_proper
#print axioms actualInitialMesh
end
end Erdos1084.PaperBCompletion
