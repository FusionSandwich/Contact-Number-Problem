import PaperBUniform.Packing
import PaperBUniform.SixEightGraphCounts
import PaperBUniform.SixEightExactGeometry
import PaperBCompletion.ActualShortGraph

/-! The graph classification and Gram exclusion applied to the short graph
of an actual six-contact star with eight exact short pairs. -/
namespace Erdos1084.PaperBUniform

open Classical Finset Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

private theorem actual_exact_codegree {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (hexact : ∀ u v, (contactShortGraph X o).Adj u v → ⟪contactStarRay u,contactStarRay v⟫ = 1/2)
    (u v : ContactStarVertex X o) (huv : u ≠ v) :
    ((contactShortGraph X o).neighborFinset u ∩ (contactShortGraph X o).neighborFinset v).card ≤ 2 := by
  classical
  by_contra! H
  let G := contactShortGraph X o
  have H' : 3 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
    have h := H
    change 2 < (G.neighborFinset u ∩ G.neighborFinset v).card at h
    omega
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq H'
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hc
  have hdot {p : ContactStarVertex X o} (hp : p ∈ ({a,b,c} : Finset (ContactStarVertex X o))) :
      ⟪contactStarRay p,contactStarRay u⟫ = 1/2 ∧
      ⟪contactStarRay p,contactStarRay v⟫ = 1/2 := by
    obtain ⟨hu,hv⟩ := Finset.mem_inter.mp (hS hp)
    exact ⟨hexact p u ((G.mem_neighborFinset u p).mp hu).symm,
      hexact p v ((G.mem_neighborFinset v p).mp hv).symm⟩
  have ha := hdot (by simp : a ∈ ({a,b,c} : Finset (ContactStarVertex X o)))
  have hb := hdot (by simp : b ∈ ({a,b,c} : Finset (ContactStarVertex X o)))
  have hc' := hdot (by simp : c ∈ ({a,b,c} : Finset (ContactStarVertex X o)))
  have hup : ⟪contactStarRay u,contactStarRay v⟫ < 1 :=
    (contactStarRay_inner_le_half hX u v huv).trans_lt (by norm_num)
  have hr := exact_common_contacts_repeat (contactStarRay u) (contactStarRay v)
    (contactStarRay a) (contactStarRay b) (contactStarRay c)
    (contactStarRay_norm u) (contactStarRay_norm v) (contactStarRay_norm a)
    (contactStarRay_norm b) (contactStarRay_norm c) hup ha.1 ha.2 hb.1 hb.2 hc'.1 hc'.2
  rcases hr with h | h | h
  · exact hab ((contactStarRay_injective X o h).symm)
  · exact hac ((contactStarRay_injective X o h).symm)
  · exact hbc (contactStarRay_injective X o h)

theorem actual_eight_exact_two_triangles {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (hd : contactDegree X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 8)
    (hexact : ∀ u v, (contactShortGraph X o).Adj u v →
      ⟪contactStarRay u,contactStarRay v⟫ = 1/2) :
    2 ≤ ((contactShortGraph X o).cliqueFinset 3).card := by
  classical
  by_contra! H
  have hs : ((contactShortGraph X o).cliqueFinset 3).card ≤ 1 := by omega
  have hcard := (contactStarVertex_card X o).trans hd
  obtain ⟨g,hg⟩ := eight_edge_one_triangle_pattern (contactShortGraph X o) hcard he
    (actual_exact_codegree hX hexact) hs
  let v := contactStarRay ∘ g
  have hSep (i j : Fin 6) (hij : i ≠ j) (hn : ¬ (contactShortGraph X o).Adj (g i) (g j)) :
      ⟪v i,v j⟫ ≤ 1/3 := by
    apply le_of_not_gt
    intro h
    exact hn ⟨hg.injective.ne hij,h⟩
  exact no_exact_eight_one_triangle_graph v (fun i => contactStarRay_norm (g i))
    ((contactStarRay_injective X o).comp hg.injective)
    (hexact _ _ hg.edge03) (hexact _ _ hg.edge04) (hexact _ _ hg.edge05) (hexact _ _ hg.edge12)
    (hexact _ _ hg.edge13) (hexact _ _ hg.edge15) (hexact _ _ hg.edge23) (hexact _ _ hg.edge24)
    (hSep 0 1 (by decide) hg.nonedge01) (hSep 0 2 (by decide) hg.nonedge02)
    (hSep 3 4 (by decide) hg.nonedge34) (hSep 3 5 (by decide) hg.nonedge35)

#print axioms actual_eight_exact_two_triangles

end
end Erdos1084.PaperBUniform
