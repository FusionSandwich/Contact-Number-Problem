import PaperBUniform.SixQuadPentagonCensusGrid
import PaperBUniform.SixHexagonCensus
import PaperBUniform.ShortTriangleOrbitAdmission
import PaperBUniform.ShortFlipPair
import PaperBUniform.FarPairCommonNeighbors

/-! Register the actual quadrilateral–pentagon graph in the checked
census. Three pairwise edge-disjoint triangles on six vertices would
force a fourth triangle, so the hexagon's mask normalization applies. -/
namespace Erdos1084.PaperBUniform

open Classical Chain3D Chain3D.PaperB PaperBCompletion SixHexagonCensusGrid

noncomputable section

private theorem shared_edge_of_exactly_three_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V ≤ 6)
    (hK : (G.cliqueFinset 3).card = 3) :
    ∃ s t : Finset V, G.IsNClique 3 s ∧ G.IsNClique 3 t ∧ s ≠ t ∧
      ∃ a b : V, a ∈ s ∧ b ∈ s ∧ a ∈ t ∧ b ∈ t ∧ G.Adj a b := by
  classical
  by_contra hNo
  obtain ⟨s,t,r,hst,hsr,htr,hSet⟩ := Finset.card_eq_three.mp hK
  have hs : s ∈ G.cliqueFinset 3 := by simp [hSet]
  have ht : t ∈ G.cliqueFinset 3 := by simp [hSet]
  have hr : r ∈ G.cliqueFinset 3 := by simp [hSet]
  have hS := SimpleGraph.mem_cliqueFinset_iff.mp hs
  have hT := SimpleGraph.mem_cliqueFinset_iff.mp ht
  have hR := SimpleGraph.mem_cliqueFinset_iff.mp hr
  have small (A B : Finset V) (hA : G.IsNClique 3 A) (hB : G.IsNClique 3 B) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra hab
    obtain ⟨haA,haB⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbA,hbB⟩ := Finset.mem_inter.mp hb
    exact hNo ⟨A,B,hA,hB,hne,a,b,haA,hbA,haB,hbB,hA.isClique haA hbA hab⟩
  have hST := small s t hS hT hst
  have hSR := small s r hS hR hsr
  have hTR := small t r hT hR htr
  have h₀ := Finset.card_union_add_card_inter s t
  have h₁ := Finset.card_union_add_card_inter (s ∪ t) r
  have h₂ := Finset.card_union_add_card_inter (s ∩ r) (t ∩ r)
  have hUni := (Finset.card_le_univ (s ∪ t ∪ r)).trans hV
  rw [hS.card_eq,hT.card_eq] at h₀
  rw [Finset.union_inter_distrib_right,hR.card_eq] at h₁
  have hST₁ : (s ∩ t).card = 1 := by omega
  have hSR₁ : (s ∩ r).card = 1 := by omega
  have hTR₁ : (t ∩ r).card = 1 := by omega
  have hEmpty : (s ∩ r) ∩ (t ∩ r) = ∅ := Finset.card_eq_zero.mp (by omega)
  obtain ⟨a,hA⟩ := Finset.card_eq_one.mp hST₁
  obtain ⟨b,hB⟩ := Finset.card_eq_one.mp hSR₁
  obtain ⟨c,hC⟩ := Finset.card_eq_one.mp hTR₁
  have ⟨haS,haT⟩ := Finset.mem_inter.mp (show a ∈ s ∩ t by simp [hA])
  have ⟨hbS,hbR⟩ := Finset.mem_inter.mp (show b ∈ s ∩ r by simp [hB])
  have ⟨hcT,hcR⟩ := Finset.mem_inter.mp (show c ∈ t ∩ r by simp [hC])
  have impossible (x : V) (hs' : x ∈ s) (ht' : x ∈ t) (hr' : x ∈ r) : False := by
    have H := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hs',hr'⟩,
      Finset.mem_inter.mpr ⟨ht',hr'⟩⟩
    exact Finset.notMem_empty x (hEmpty ▸ H)
  have haR : a ∉ r := impossible a haS haT
  have hbT : b ∉ t := fun h => impossible b hbS h hbR
  have hcS : c ∉ s := fun h => impossible c h hcT hcR
  have hab : a ≠ b := fun h => haR (by simpa only [h] using hbR)
  have hac : a ≠ c := fun h => haR (by simpa only [h] using hcR)
  have hbc : b ≠ c := fun h => hbT (by simpa only [h] using hcT)
  have hFourth : ({a,b,c} : Finset V) ∈ G.cliqueFinset 3 :=
    SimpleGraph.mem_cliqueFinset_iff.mpr (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hS.isClique haS hbS hab,hT.isClique haT hcT hac,hR.isClique hbR hcR hbc⟩)
  simp only [hSet,Finset.mem_insert,Finset.mem_singleton] at hFourth
  rcases hFourth with h | h | h
  · exact hcS (by rw [←h]; simp)
  · exact hbT (by rw [←h]; simp)
  · exact haR (by rw [←h]; simp)

theorem six_quad_pentagon_has_three_cliques {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5]) :
    ((contactShortGraph X o).cliqueFinset 3).card = 3 := by
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  have hfour : 4 ≤ Fintype.card (ContactStarVertex X o) := by omega
  have hCount := actualDenseTriangle_count_identity_list hX hconn hfour
  rw [hShape,hc] at hCount
  norm_num at hCount
  have hLower := dense_triangle_orbits_le_clique_count hX hconn hfour
  have hUpper := clique_count_le_dense_triangle_orbits (o:=o) hX
  omega

/-- The one short graph left after the actual face count, normalization,
and exclusion of the three-common-neighbour configurations. -/
theorem six_quad_pentagon_short_graph_shape {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5]) :
    ∃ v : Fin 6 ≃ ContactStarVertex X o,
      ∀ i j, SixQuadPentagonCensusGrid.quadPentagonEdge i j = true ↔
        (contactShortGraph X o).Adj (v i) (v j) := by
  classical
  let G := contactShortGraph X o
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hClique := six_quad_pentagon_has_three_cliques hX hd he hShape
  obtain ⟨v,h01,h02,h03,h12,h13,h23⟩ := normalize_six_short_shared_triangles hX hd
    (shared_edge_of_exactly_three_cliques G hc.le hClique)
  obtain ⟨m,hM⟩ := mask_of_normalized_graph G v h01 h02 h03 h12 h13 h23
  have hBits := mask_bit_count_of_nine_edges G v m hM he
  have hDeg (i : Fin 6) : degreeCount m.val i ≤ 4 := by
    rw [mask_degree_eq G v m hM,←G.card_neighborSet_eq_degree]
    exact hMax (v i)
  have hTri : triangleCount m.val = 3 := (mask_triangle_count_eq G v m hM).trans hClique
  let w := SixQuadPentagonCensusGrid.witness m.val
  obtain ⟨hInj,hWitness⟩ : SixQuadPentagonCensusGrid.Relabels m.val w :=
    SixQuadPentagonCensusGrid.census_gate m ⟨hBits,hDeg⟩ hTri
  let u (i : Fin 6) := v (SixQuadPentagonCensusGrid.label w i)
  have hu : Function.Injective u := fun _ _ h => hInj _ _ (v.injective h)
  cases hw : w.flipTriple
  · simp [hw] at hWitness
    let U := Equiv.ofBijective u
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hu,(Fintype.card_fin 6).trans hc.symm⟩)
    refine ⟨U,fun i j => ?_⟩
    rw [←hWitness i j]
    exact hM _ _
  · simp [hw] at hWitness
    have hBase : G.Adj (u 2) (u 3) := (hM _ _).mp hWitness.1
    have hAdj (j : Fin 6) (hj : j ∈ ([2,3,4] : List (Fin 6))) :
        G.Adj (u 0) (u j) ∧ G.Adj (u 1) (u j) := by
      simp at hj
      rcases hj with rfl | rfl | rfl
      · exact ⟨(hM _ _).mp hWitness.2.1.1,(hM _ _).mp hWitness.2.1.2⟩
      · exact ⟨(hM _ _).mp hWitness.2.2.1.1,(hM _ _).mp hWitness.2.2.1.2⟩
      · exact ⟨(hM _ _).mp hWitness.2.2.2.1,(hM _ _).mp hWitness.2.2.2.2⟩
    have h₂ := hAdj 2 (by decide)
    have h₃ := hAdj 3 (by decide)
    have h₄ := hAdj 4 (by decide)
    have hFar := short_flip_pair_dot_le hX (u 2) (u 3) (u 0) (u 1)
      hBase h₂.1.symm h₃.1.symm h₂.2.symm h₃.2.symm
      (fun h => (by decide : (0:Fin 6) ≠ 1) (hu h))
    exact False.elim (far_pair_no_three_common_short_neighbours hX (u 0) (u 1) (u 2) (u 3) (u 4)
      hFar h₂.1 h₂.2 h₃.1 h₃.2 h₄.1 h₄.2
      (fun h => (by decide : (2:Fin 6) ≠ 3) (hu h))
      (fun h => (by decide : (2:Fin 6) ≠ 4) (hu h))
      (fun h => (by decide : (3:Fin 6) ≠ 4) (hu h)))

#print axioms six_quad_pentagon_has_three_cliques
#print axioms six_quad_pentagon_short_graph_shape

end
end Erdos1084.PaperBUniform
