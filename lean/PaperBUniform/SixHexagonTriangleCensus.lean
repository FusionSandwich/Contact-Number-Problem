import PaperBCompletion.ActualDenseTriangleCounts
import PaperBCompletion.ActualThreeDartTriangleOrbit
import PaperBCompletion.ActualShortTriangleRegions
import PaperBCompletion.ActualDisconnectedShortGraphBounds
import PaperBUniform.ShortClique
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Card

/-! The four triangular faces in the six-contact hexagon branch give
four distinct graph triangles. Two of their edge sets must intersect
because there are only nine short edges. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace
open Classical

noncomputable section

def triangleVertices {X : Finset Pt} {o : Pt} (t : ActualShortTriangle X o) :
    Finset (ContactStarVertex X o) := {t.a,t.b,t.c}

private theorem triangle_interior_as_positive_combination {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (p : UnitDirections) :
    p ∈ actualShortTriangleInterior hX t ↔
      ∃ f : ContactStarVertex X o → ℝ, (∀ u ∈ triangleVertices t, 0 < f u) ∧
        (p:Pt) = ∑ u ∈ triangleVertices t, f u • contactStarRay u := by
  classical
  have hab := t.ab.1
  have hac := t.ac.1
  have hbc := t.bc.1
  have hsum (f : ContactStarVertex X o → ℝ) :
      (∑ u ∈ triangleVertices t, f u • contactStarRay u) =
        f t.a • contactStarRay t.a + f t.b • contactStarRay t.b + f t.c • contactStarRay t.c := by
    unfold triangleVertices
    rw [Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),Finset.sum_singleton]
    ac_rfl
  rw [actualShortTriangleInterior_iff]
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hp⟩
    let f (u : ContactStarVertex X o) := if u = t.a then A else if u = t.b then B else C
    refine ⟨f,?_,?_⟩
    · intro u hu
      simp only [triangleVertices,Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> simp [f,hab.symm,hac.symm,hbc.symm,hA,hB,hC]
    · rw [hsum]
      simpa [f,hab.symm,hac.symm,hbc.symm] using hp
  · rintro ⟨f,hf,hp⟩
    exact ⟨f t.a,f t.b,f t.c,hf _ (by simp [triangleVertices]),hf _ (by simp [triangleVertices]),
      hf _ (by simp [triangleVertices]),hp.trans (hsum f)⟩

theorem triangle_face_eq_of_vertices_eq {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t u : ActualShortTriangle X o)
    (h : triangleVertices t = triangleVertices u) :
    actualShortTriangleFace hX t = actualShortTriangleFace hX u := by
  apply Subtype.ext
  rw [actualShortTriangleFace_val,actualShortTriangleFace_val]
  ext p
  rw [triangle_interior_as_positive_combination,triangle_interior_as_positive_combination,h]

theorem dense_triangle_orbits_representatives {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4 ≤ Fintype.card (ContactStarVertex X o)) :
    ∃ t : ↥(actualDenseTriangleOrbits (o:=o) hX) → ActualShortTriangle X o,
      (∀ f, actualDartOrbitRegion hX f.val = actualShortTriangleFace hX (t f)) ∧
        Function.Injective (fun f => triangleVertices (t f)) := by
  classical
  letI : Nontrivial (ContactStarVertex X o) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let O := actualDenseTriangleOrbits (o:=o) hX
  have hlen (f : ↥O) : actualDartOrbitLength hX f.val = 3 :=
    (Finset.mem_filter.mp f.property).2
  have ht (f : ↥O) := actual_length_three_orbit_is_short_triangle hX hconn hfour f.val (hlen f)
  choose tri htri using ht
  refine ⟨tri,htri,?_⟩
  intro a b h
  have hF := triangle_face_eq_of_vertices_eq hX (tri a) (tri b) h
  have he : actualDartOrbitRegion hX a.val = actualDartOrbitRegion hX b.val := by
    rw [htri a,htri b,hF]
  apply Subtype.ext
  exact (actualDartOrbitRegionEquiv hX hconn).injective he

/-- Every triangular orbit gives a different three-vertex clique. The
vertex-set assertion is invariant under the order of the triangle. -/
theorem dense_triangle_orbits_le_clique_count {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hfour : 4 ≤ Fintype.card (ContactStarVertex X o)) :
    (actualDenseTriangleOrbits (o:=o) hX).card ≤ ((contactShortGraph X o).cliqueFinset 3).card := by
  classical
  let O := actualDenseTriangleOrbits (o:=o) hX
  let G := contactShortGraph X o
  obtain ⟨tri,_,hinj⟩ := dense_triangle_orbits_representatives hX hconn hfour
  let f (a : ↥O) : ↥(G.cliqueFinset 3) :=
    ⟨triangleVertices (tri a),SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨(tri a).ab,(tri a).ac,(tri a).bc⟩)⟩
  have h : Function.Injective f := fun _ _ he => hinj (congrArg Subtype.val he)
  simpa only [Fintype.card_coe,O,G] using Fintype.card_le_of_injective f h

theorem six_hexagon_has_four_cliques {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hShape : actualNontriangularLengths (o:=o) hX = [6]) :
    4 ≤ ((contactShortGraph X o).cliqueFinset 3).card := by
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  have hfour : 4 ≤ Fintype.card (ContactStarVertex X o) := by omega
  have H := actualDenseTriangle_count_identity_list hX hconn hfour
  rw [hShape,hc] at H
  norm_num at H
  have h := dense_triangle_orbits_le_clique_count hX hconn hfour
  omega

/-- Four triangles in a graph with nine edges cannot have pairwise
disjoint edge sets. Return the shared endpoints and both triangles. -/
theorem shared_edge_of_four_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (he : G.edgeFinset.card ≤ 9)
    (ht : 4 ≤ (G.cliqueFinset 3).card) :
    ∃ s t : Finset V, G.IsNClique 3 s ∧ G.IsNClique 3 t ∧ s ≠ t ∧
      ∃ a b : V, a ∈ s ∧ b ∈ s ∧ a ∈ t ∧ b ∈ t ∧ G.Adj a b := by
  classical
  let T := G.cliqueFinset 3
  let E (s : Finset V) := s.offDiag.image Sym2.mk.uncurry
  have hSubset (s : Finset V) (hs : s ∈ T) : E s ⊆ G.edgeFinset := by
    intro e he'
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he'
    have hmem := Finset.mem_offDiag.mp hp
    have hcl := SimpleGraph.mem_cliqueFinset_iff.mp hs
    exact (G.mem_edgeFinset).mpr (hcl.isClique hmem.1 hmem.2.1 hmem.2.2)
  have hCard (s : Finset V) (hs : s ∈ T) : (E s).card = 3 := by
    have H := (SimpleGraph.mem_cliqueFinset_iff.mp hs).card_eq
    simp [E,Sym2.card_image_offDiag,H]
  have hShare : ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ ∃ e ∈ E s, e ∈ E t := by
    by_contra! hNo
    have hd : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → Disjoint (E s) (E t) := by
      intro s hs t ht' hne
      apply Finset.disjoint_left.mpr
      intro e hes het
      exact hNo s hs t ht' hne e hes het
    have hUnion : T.biUnion E ⊆ G.edgeFinset := by
      intro e h
      obtain ⟨s,hs,he'⟩ := Finset.mem_biUnion.mp h
      exact hSubset s hs he'
    have hTotal := Finset.card_le_card hUnion
    rw [Finset.card_biUnion hd] at hTotal
    have hSum : (∑ s ∈ T, (E s).card) = 3*T.card := by
      calc
        _ = ∑ _s ∈ T, (3:ℕ) := Finset.sum_congr rfl hCard
        _ = _ := by simp [Nat.mul_comm]
    rw [hSum] at hTotal
    change 4 ≤ T.card at ht
    omega
  obtain ⟨s,hs,t,ht',hne,e,hes,het⟩ := hShare
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hes
  obtain ⟨⟨c,d⟩,hcd,heq⟩ := Finset.mem_image.mp het
  have hS := Finset.mem_offDiag.mp hab
  have hT := Finset.mem_offDiag.mp hcd
  have hSC := SimpleGraph.mem_cliqueFinset_iff.mp hs
  have hTC := SimpleGraph.mem_cliqueFinset_iff.mp ht'
  have hT' : a ∈ t ∧ b ∈ t := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hT.1,hT.2.1⟩
    · exact ⟨hT.2.1,hT.1⟩
  exact ⟨s,t,hSC,hTC,hne,a,b,hS.1,hS.2.1,hT'.1,hT'.2,
    hSC.isClique hS.1 hS.2.1 hS.2.2⟩

private theorem third_vertex_of_card_three {V : Type*} [DecidableEq V] {s : Finset V}
    {a b : V} (hs : s.card = 3) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    ∃ c : V, c ∈ s ∧ c ≠ a ∧ c ≠ b ∧ s = {a,b,c} := by
  let T := (s.erase a).erase b
  have hbm : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hCard : T.card = 1 := by
    unfold T
    rw [Finset.card_erase_of_mem hbm,Finset.card_erase_of_mem ha,hs]
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hCard
  have hcT : c ∈ T := by simp [hc]
  have hcb := (Finset.mem_erase.mp hcT).1
  have hca := (Finset.mem_erase.mp (Finset.mem_erase.mp hcT).2).1
  have hcs := (Finset.mem_erase.mp (Finset.mem_erase.mp hcT).2).2
  have hSub : ({a,b,c} : Finset V) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hcs
  have hC : ({a,b,c} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨a,b,c,hab,hca.symm,hcb.symm,rfl⟩
  exact ⟨c,hcs,hca,hcb,(Finset.eq_of_subset_of_card_le hSub (by rw [hs,hC])).symm⟩

/-- Register the two triangles at slots 012 and 013 on the actual star.
The opposite diagonal 23 is absent by the short four-clique bound. -/
theorem normalize_six_short_shared_triangles {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (hShare : let G := contactShortGraph X o
      ∃ s t : Finset (ContactStarVertex X o), G.IsNClique 3 s ∧ G.IsNClique 3 t ∧ s ≠ t ∧
        ∃ a b : ContactStarVertex X o, a ∈ s ∧ b ∈ s ∧ a ∈ t ∧ b ∈ t ∧ G.Adj a b) :
    let G := contactShortGraph X o
    ∃ v : Fin 6 ≃ ContactStarVertex X o,
      G.Adj (v 0) (v 1) ∧ G.Adj (v 0) (v 2) ∧ G.Adj (v 0) (v 3) ∧
      G.Adj (v 1) (v 2) ∧ G.Adj (v 1) (v 3) ∧ ¬ G.Adj (v 2) (v 3) := by
  classical
  let G := contactShortGraph X o
  obtain ⟨s,t,hs,ht,hst,a,b,has,hbs,hat,hbt,hab⟩ := hShare
  obtain ⟨c,hcs,hca,hcb,hs'⟩ := third_vertex_of_card_three hs.card_eq has hbs hab.ne
  obtain ⟨d,hdt,hda,hdb,ht'⟩ := third_vertex_of_card_three ht.card_eq hat hbt hab.ne
  have hcd : c ≠ d := fun h => hst (by rw [hs',ht',h])
  have hac := hs.isClique has hcs hca.symm
  have hbc := hs.isClique hbs hcs hcb.symm
  have had := ht.isClique hat hdt hda.symm
  have hbd := ht.isClique hbt hdt hdb.symm
  have hNo : ¬G.Adj c d := by
    intro hCD
    let r : Fin 4 → ContactStarVertex X o := ![a,b,c,d]
    have hAdj (i j : Fin 4) (hij : i ≠ j) : G.Adj (r i) (r j) := by
      fin_cases i <;> fin_cases j <;>
        simp_all [G,r,hab,hab.symm,hac,hac.symm,had,had.symm,hbc,hbc.symm,hbd,hbd.symm,hCD,hCD.symm]
    exact no_short_four_clique (fun i => contactStarRay (r i)) (fun _ => contactStarRay_norm _)
      (fun i j hij => (hAdj i j hij).2.le)
      (fun i j hij => contactStarRay_inner_le_half hX _ _ (hAdj i j hij).ne)
  let C : Finset (ContactStarVertex X o) := {a,b,c,d}
  have hC : C.card = 4 := by
    unfold C
    rw [Finset.card_insert_of_notMem (by simp [hab.ne,hca.symm,hda.symm])]
    exact congrArg (·+1) (Finset.card_eq_three.mpr ⟨b,c,d,hcb.symm,hdb.symm,hcd,rfl⟩)
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hLeft : ((Finset.univ : Finset (ContactStarVertex X o)) \ C).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C),Finset.card_univ,hc,hC]
  obtain ⟨e,f,hef,hEF⟩ := Finset.card_eq_two.mp hLeft
  have heC : e ∉ C := (Finset.mem_sdiff.mp (show e ∈ Finset.univ \ C by rw [hEF]; simp)).2
  have hfC : f ∉ C := (Finset.mem_sdiff.mp (show f ∈ Finset.univ \ C by rw [hEF]; simp)).2
  simp only [C,Finset.mem_insert,Finset.mem_singleton,not_or] at heC hfC
  let z : Fin 6 → ContactStarVertex X o := ![a,b,c,d,e,f]
  have hz : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [z,hab.ne,hab.ne.symm,hca,hca.symm,hcb,hcb.symm,hda,hda.symm,hdb,hdb.symm,
        hcd,hcd.symm,hef,hef.symm,heC.1,(Ne.symm heC.1),heC.2.1,(Ne.symm heC.2.1),heC.2.2.1,(Ne.symm heC.2.2.1),
        heC.2.2.2,(Ne.symm heC.2.2.2),hfC.1,(Ne.symm hfC.1),hfC.2.1,(Ne.symm hfC.2.1),hfC.2.2.1,(Ne.symm hfC.2.2.1),
        hfC.2.2.2,(Ne.symm hfC.2.2.2)]
  let v := Equiv.ofBijective z ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hz,(Fintype.card_fin 6).trans hc.symm⟩)
  exact ⟨v,hab,hac,had,hbc,hbd,hNo⟩

theorem six_hexagon_normalize_shared_triangles {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hShape : actualNontriangularLengths (o:=o) hX = [6]) :
    let G := contactShortGraph X o
    ∃ v : Fin 6 ≃ ContactStarVertex X o,
      G.Adj (v 0) (v 1) ∧ G.Adj (v 0) (v 2) ∧ G.Adj (v 0) (v 3) ∧
      G.Adj (v 1) (v 2) ∧ G.Adj (v 1) (v 3) ∧ ¬ G.Adj (v 2) (v 3) :=
  normalize_six_short_shared_triangles hX hd
    (shared_edge_of_four_cliques _ he.le (six_hexagon_has_four_cliques hX hd he hShape))

#print axioms six_hexagon_has_four_cliques
#print axioms shared_edge_of_four_cliques
#print axioms six_hexagon_normalize_shared_triangles

end
end Erdos1084.PaperBUniform
