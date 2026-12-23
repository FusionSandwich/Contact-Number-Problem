import PaperBCompletion.ActualShortGraph
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! An actual subset of original contact sites realizes the literal induced
short graph. This reuses original point geometry for connected components,
without assuming a component is itself supplied packing/face data. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set Classical
open scoped RealInnerProductSpace
noncomputable section
variable {X : Finset Pt} {o : Pt}

def actualContactStarSubsetSites (S : Finset (ContactStarVertex X o)) : Finset Pt :=
  S.image Subtype.val

theorem actualContactStarSubsetSites_subset (S : Finset (ContactStarVertex X o)) :
    actualContactStarSubsetSites S⊆X := by
  intro p hp
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
  exact contactStarVertex_mem u

theorem actualContactStarSubsetSites_unitSeparated (hX : UnitSeparated X)
    (S : Finset (ContactStarVertex X o)) : UnitSeparated (actualContactStarSubsetSites S) := by
  intro p hp q hq hpq
  exact hX p (actualContactStarSubsetSites_subset S hp) q (actualContactStarSubsetSites_subset S hq) hpq

def actualContactStarSubsetVertexEquiv (S : Finset (ContactStarVertex X o)) :
    ContactStarVertex (actualContactStarSubsetSites S) o ≃ ↥S := by
  let f (p : ContactStarVertex (actualContactStarSubsetSites S) o) : ↥S := by
    let u : ContactStarVertex X o := ⟨p.val,Finset.mem_filter.mpr
      ⟨actualContactStarSubsetSites_subset S (contactStarVertex_mem p),contactStarVertex_dist p⟩⟩
    have hu : u∈S := by
      obtain ⟨v,hv,hvp⟩ := Finset.mem_image.mp (contactStarVertex_mem p)
      have he : u=v := Subtype.ext hvp.symm
      exact he.symm ▸ hv
    exact ⟨u,hu⟩
  let g (u : ↥S) : ContactStarVertex (actualContactStarSubsetSites S) o :=
    ⟨u.val.val,Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨u.val,u.property,rfl⟩,contactStarVertex_dist u.val⟩⟩
  exact {
    toFun := f
    invFun := g
    left_inv := fun p=>Subtype.ext rfl
    right_inv := fun u=>Subtype.ext (Subtype.ext rfl) }

theorem actualContactStarSubsetVertex_card (S : Finset (ContactStarVertex X o)) :
    Fintype.card (ContactStarVertex (actualContactStarSubsetSites S) o)=S.card := by
  exact (Fintype.card_congr (actualContactStarSubsetVertexEquiv S)).trans (Fintype.card_coe S)

def actualContactStarSubsetGraphIso (S : Finset (ContactStarVertex X o)) :
    contactShortGraph (actualContactStarSubsetSites S) o ≃g (contactShortGraph X o).induce (S:Set _) where
  toEquiv := actualContactStarSubsetVertexEquiv S
  map_rel_iff' := by
    intro u v
    let e := actualContactStarSubsetVertexEquiv S
    have hneq : (e u).val≠(e v).val ↔ u≠v := by
      constructor
      · intro h huv
        subst v
        exact h rfl
      · intro h huv
        apply h
        apply e.injective
        exact Subtype.ext huv
    change ((e u).val≠(e v).val ∧
      (1/3:ℝ)<⟪contactStarRay (e u).val,contactStarRay (e v).val⟫) ↔
      (u≠v ∧ (1/3:ℝ)<⟪contactStarRay u,contactStarRay v⟫)
    exact and_congr hneq Iff.rfl

theorem actualContactStarSubset_edges_card (S : Finset (ContactStarVertex X o)) :
    (contactShortGraph (actualContactStarSubsetSites S) o).edgeFinset.card=
      ((contactShortGraph X o).induce (S:Set _)).edgeFinset.card :=
  (actualContactStarSubsetGraphIso S).card_edgeFinset_eq

#print axioms actualContactStarSubsetSites_unitSeparated
#print axioms actualContactStarSubsetVertex_card
#print axioms actualContactStarSubsetGraphIso
#print axioms actualContactStarSubset_edges_card
end
end Erdos1084.PaperBCompletion
