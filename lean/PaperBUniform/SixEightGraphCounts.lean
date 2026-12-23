import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Count the edges of an eight-edge graph through a cut. The intersection
of any two distinct neighbourhoods has size at most two. Under that
condition a six-vertex graph with eight edges has a triangle. -/
namespace Erdos1084.PaperBUniform

open Finset BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def adjacencyCount (A B : Finset V) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0

private theorem adjacency_indicator_comm (a b : V) :
    (if G.Adj a b then 1 else 0 : ℕ) = if G.Adj b a then 1 else 0 := by
  by_cases h : G.Adj a b
  · simp only [if_pos h,if_pos h.symm]
  · have hn : ¬ G.Adj b a := fun H => h H.symm
    simp only [if_neg h,if_neg hn]

private theorem adjacencyCount_eq_sum (A B : Finset V) :
    adjacencyCount G A B = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_boole (R:=ℕ) (G.Adj a) B

private theorem adjacencyCount_comm (A B : Finset V) :
    adjacencyCount G A B = adjacencyCount G B A := by
  unfold adjacencyCount
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  exact adjacency_indicator_comm G a b

private theorem adjacencyCount_zero {A B : Finset V}
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : adjacencyCount G A B = 0 := by
  unfold adjacencyCount
  apply Finset.sum_eq_zero
  intro a ha
  exact Finset.sum_eq_zero (fun b hb => if_neg (h a ha b hb))

private theorem adjacencyCount_cut {A B : Finset V} (hd : Disjoint A B) :
    adjacencyCount G (A ∪ B) (A ∪ B) =
      adjacencyCount G A A + 2 * adjacencyCount G B A + adjacencyCount G B B := by
  have h (L R S : Finset V) (hRS : Disjoint R S) :
      adjacencyCount G L (R ∪ S) =
        adjacencyCount G L R + adjacencyCount G L S := by
    unfold adjacencyCount
    simp_rw [Finset.sum_union hRS, Finset.sum_add_distrib]
  rw [h _ _ _ hd, adjacencyCount_comm G (A ∪ B) A, adjacencyCount_comm G (A ∪ B) B,
    h _ _ _ hd, h _ _ _ hd, adjacencyCount_comm G A B]
  omega

private theorem adjacencyCount_all :
    adjacencyCount G univ univ = 2 * G.edgeFinset.card := by
  rw [adjacencyCount_eq_sum]
  rw [← G.sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro a _
  rw [← G.card_neighborFinset_eq_degree a]
  exact congrArg Finset.card (by ext b; simp)

private theorem adjacencyCount_singleton_neighborFinset (u : V) :
    adjacencyCount G {u} (G.neighborFinset u) = G.degree u := by
  rw [adjacencyCount_eq_sum, Finset.sum_singleton,
    show (G.neighborFinset u).filter (G.Adj u) = G.neighborFinset u by ext x; simp]
  exact G.card_neighborFinset_eq_degree u

private theorem exists_degree_three (hV : Fintype.card V = 6)
    (hG : G.edgeFinset.card = 8) : ∃ u, 3 ≤ G.degree u := by
  by_contra! h
  have H := Finset.sum_le_sum (s := (univ : Finset V)) (fun x _ => show G.degree x ≤ 2 by
    have hx := h x
    omega)
  rw [G.sum_degrees_eq_twice_card_edges, hG] at H
  simp [hV] at H

/-- If two vertices have three distinct common neighbours, the stipulated
neighbourhood-intersection bound fails. -/
theorem no_three_common_neighbors
    (hcodeg : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2)
    {u v i j k : V} (huv : u ≠ v) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hui : G.Adj u i) (huj : G.Adj u j) (huk : G.Adj u k)
    (hvi : G.Adj v i) (hvj : G.Adj v j) (hvk : G.Adj v k) : False := by
  have hsub : ({i,j,k} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
    intro l hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr hui,(G.mem_neighborFinset v _).mpr hvi⟩
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr huj,(G.mem_neighborFinset v _).mpr hvj⟩
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr huk,(G.mem_neighborFinset v _).mpr hvk⟩
  have H := (Finset.card_le_card hsub).trans (hcodeg u v huv)
  have hc : ({i,j,k}:Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩
  omega

theorem eight_edge_triangle (hV : Fintype.card V = 6) (hG : G.edgeFinset.card = 8)
    (hcodeg : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2) :
    (G.cliqueFinset 3).Nonempty := by
  by_contra hnone
  have hfree (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
    fun hbc => hnone ⟨{a,b,c}, SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)⟩
  obtain ⟨u,hu⟩ := exists_degree_three G hV hG
  let A := G.neighborFinset u
  let R := (univ : Finset V) \ A
  let B := R.erase u
  have huR : u ∈ R := by simp [R,A]
  have hAB : Disjoint A R := Finset.disjoint_left.mpr (fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 hx)
  have hAR : A ∪ R = univ := by
    ext x
    by_cases hx : x ∈ A <;> simp [R,hx]
  have hR : R = {u} ∪ B := by
    ext x
    by_cases hx : x = u
    · subst x
      simp [huR]
    · simp [B,hx]
  have hBcard : A.card + B.card = 5 := by
    have h := congrArg Finset.card hAR
    rw [Finset.card_union_of_disjoint hAB,Finset.card_univ,hV] at h
    rw [show B = R.erase u from rfl,Finset.card_erase_of_mem huR]
    have hRpos : 0 < R.card := Finset.card_pos.mpr ⟨u,huR⟩
    omega
  have hAde : A.card = G.degree u := G.card_neighborFinset_eq_degree u
  have hAA : adjacencyCount G A A = 0 := by
    apply adjacencyCount_zero
    exact fun a ha b hb => hfree u a b ((G.mem_neighborFinset u a).mp ha)
      ((G.mem_neighborFinset u b).mp hb)
  have hsep : Disjoint ({u}:Finset V) B := by simp [B]
  have hBu : adjacencyCount G B {u} = 0 := by
    apply adjacencyCount_zero
    intro b hb x hx H
    have he := Finset.mem_singleton.mp hx
    subst x
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2 ((G.mem_neighborFinset u b).mpr H.symm)
  have hRR : adjacencyCount G R R = adjacencyCount G B B := by
    rw [hR,adjacencyCount_cut G hsep,hBu]
    simp [adjacencyCount]
  have hRA : adjacencyCount G R A = A.card + adjacencyCount G B A := by
    calc
      _ = adjacencyCount G {u} A + adjacencyCount G B A := by
        rw [hR]
        exact Finset.sum_union hsep
      _ = _ := by rw [adjacencyCount_singleton_neighborFinset G u,hAde]
  have h := adjacencyCount_cut G hAB
  rw [hAR,adjacencyCount_all G,hG,hAA,hRA,hRR] at h
  have hbound : adjacencyCount G B A ≤ 2 * B.card := by
    rw [adjacencyCount_eq_sum]
    calc
      _ ≤ ∑ _b∈B, (2:ℕ) := by
        apply Finset.sum_le_sum
        intro b hb
        have hn := (Finset.mem_erase.mp hb).1
        have he : A.filter (G.Adj b) = G.neighborFinset u ∩ G.neighborFinset b := by
          ext a
          simp [A]
        rw [he]
        exact hcodeg u b hn.symm
      _ = _ := by simp [Nat.mul_comm]
  by_cases hbedge : ∃ x∈B, ∃ y∈B, G.Adj x y
  · obtain ⟨x,hx,y,hy,hxy⟩ := hbedge
    have hpair : ({x,y}:Finset V) ⊆ B := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    have hpaircard : ({x,y}:Finset V).card = 2 := Finset.card_eq_two.mpr ⟨x,y,hxy.ne,rfl⟩
    have hmin := Finset.card_le_card hpair
    have htwo : B.card = 2 := by omega
    have hB : {x,y} = B := Finset.eq_of_subset_of_card_le hpair (by omega)
    have hBB : adjacencyCount G B B = 2 := by
      have hsplit : ({x,y}:Finset V) = ({x}:Finset V) ∪ {y} := by
        ext i
        simp
      rw [← hB,hsplit,adjacencyCount_cut G (by simp [hxy.ne] : Disjoint ({x}:Finset V) {y})]
      simp only [adjacencyCount,Finset.sum_singleton,G.irrefl,if_false,if_pos hxy.symm,
        Nat.mul_one,zero_add,add_zero]
    have hdis : Disjoint (A.filter (G.Adj x)) (A.filter (G.Adj y)) := by
      apply Finset.disjoint_left.mpr
      intro a hxa hya
      exact hfree a x y (Finset.mem_filter.mp hxa).2.symm (Finset.mem_filter.mp hya).2.symm hxy
    have hcross : adjacencyCount G B A ≤ A.card := by
      rw [adjacencyCount_eq_sum, ← hB, Finset.sum_insert (by simpa using hxy.ne),
        Finset.sum_singleton, ← Finset.card_union_of_disjoint hdis]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  · have hBB : adjacencyCount G B B = 0 := adjacencyCount_zero G
      (fun x hx y hy hxy => hbedge ⟨x,hx,y,hy,hxy⟩)
    omega

private theorem adjacencyCount_triple {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    adjacencyCount G {x,y,z} {x,y,z} =
      2 * ((if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) +
        (if G.Adj y z then 1 else 0)) := by
  have hx : x ∉ ({y,z} : Finset V) := by simp [hxy,hxz]
  have hy : y ∉ ({z} : Finset V) := by simpa using hyz
  simp only [adjacencyCount,Finset.sum_insert hx,Finset.sum_insert hy,Finset.sum_singleton,
    G.irrefl,if_false,zero_add,add_zero]
  rw [adjacency_indicator_comm G y x,adjacency_indicator_comm G z x,adjacency_indicator_comm G z y]
  omega

private theorem triangle_free_three_vertices {B : Finset V} (hB : B.card = 3)
    (hfree : ¬ G.IsNClique 3 B) :
    adjacencyCount G B B ≤ 4 ∧ (adjacencyCount G B B = 4 →
      ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ B = {x,y,z} ∧ G.Adj x y ∧ G.Adj x z) := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hB
  have H := adjacencyCount_triple G hxy hxz hyz
  by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z
  all_goals simp only [h1,h2,h3,if_true,if_false] at H
  · exact (hfree (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1,h2,h3⟩)).elim
  · exact ⟨by omega,fun _ => ⟨x,y,z,hxy,hxz,hyz,rfl,h1,h2⟩⟩
  · exact ⟨by omega,fun _ => ⟨y,x,z,hxy.symm,hyz,hxz,by simp [insert_comm],h1.symm,h3⟩⟩
  · exact ⟨by omega,by intro he; omega⟩
  · exact ⟨by omega,fun _ => ⟨z,x,y,hxz.symm,hyz.symm,hxy,by
      ext i
      simp [or_left_comm,or_comm],
      h2.symm,h3.symm⟩⟩
  all_goals exact ⟨by omega,by intro he; omega⟩

/-- Relabel the unique one-triangle pattern. The four nonedges are the
diagonals needed for the geometric exclusion. -/
structure EightOneTrianglePattern (v : Fin 6 → V) : Prop where
  injective : Function.Injective v
  edge03 : G.Adj (v 0) (v 3)
  edge04 : G.Adj (v 0) (v 4)
  edge05 : G.Adj (v 0) (v 5)
  edge12 : G.Adj (v 1) (v 2)
  edge13 : G.Adj (v 1) (v 3)
  edge15 : G.Adj (v 1) (v 5)
  edge23 : G.Adj (v 2) (v 3)
  edge24 : G.Adj (v 2) (v 4)
  nonedge01 : ¬ G.Adj (v 0) (v 1)
  nonedge02 : ¬ G.Adj (v 0) (v 2)
  nonedge34 : ¬ G.Adj (v 3) (v 4)
  nonedge35 : ¬ G.Adj (v 3) (v 5)

theorem eight_edge_one_triangle_pattern (hV : Fintype.card V = 6)
    (hG : G.edgeFinset.card = 8)
    (hcodeg : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 2)
    (hsmall : (G.cliqueFinset 3).card ≤ 1) :
    ∃ g : Fin 6 → V, EightOneTrianglePattern G g := by
  obtain ⟨A,hA⟩ := eight_edge_triangle G hV hG hcodeg
  let B := (univ : Finset V) \ A
  have hAc := SimpleGraph.mem_cliqueFinset_iff.mp hA
  have hApart : A ∪ B = univ := by
    ext w
    by_cases hw : w ∈ A <;> simp [B,hw]
  have hout {x : V} (hx : x ∈ B) : x ∉ A := (Finset.mem_sdiff.mp hx).2
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun _ ha hb => hout hb ha
  have hBc : B.card = 3 := by
    rw [show B = _ from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,hV,hAc.card_eq]
  have hAA : adjacencyCount G A A = 6 := by
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := SimpleGraph.is3Clique_iff.mp hAc
    rw [adjacencyCount_triple G hab.ne hac.ne hbc.ne]
    simp [hab,hac,hbc]
  have hsame (T : Finset V) (ht : G.IsNClique 3 T) : T = A :=
    Finset.card_le_one.mp hsmall T (SimpleGraph.mem_cliqueFinset_iff.mpr ht) A hA
  have hBfree : ¬ G.IsNClique 3 B := by
    intro H
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    exact hout hx (hsame B H ▸ hx)
  have hlink (x : V) (hx : x ∈ B) : (A.filter (G.Adj x)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    by_contra hn
    have hya := Finset.mem_filter.mp hy
    have hza := Finset.mem_filter.mp hz
    have htri := SimpleGraph.is3Clique_triple_iff.mpr ⟨hya.2,hza.2,hAc.isClique hya.1 hza.1 hn⟩
    exact hout hx (hsame {x,y,z} htri ▸ Finset.mem_insert_self _ _)
  have hBA : adjacencyCount G B A ≤ 3 := by
    rw [adjacencyCount_eq_sum, ← hBc]
    simpa using (Finset.sum_le_sum (s := B) hlink)
  obtain ⟨hBB,hpath⟩ := triangle_free_three_vertices G hBc hBfree
  have hall := adjacencyCount_cut G hdis
  rw [hApart,adjacencyCount_all G,hG,hAA] at hall
  have hexact : adjacencyCount G B A = 3 := by omega
  have hBexact : adjacencyCount G B B = 4 := by omega
  have hneighbor (w : V) (hw : w ∈ B) : ∃ a ∈ A, G.Adj w a := by
    have hsum := Finset.sum_erase_add B (fun b => (A.filter (G.Adj b)).card) hw
    have hbound : (∑ b ∈ B.erase w, (A.filter (G.Adj b)).card) ≤ 2 := by
      have H := Finset.sum_le_sum (s := B.erase w) (fun b hb => hlink b (Finset.mem_erase.mp hb).2)
      simpa [Finset.card_erase_of_mem hw,hBc] using H
    have hsum' := hsum.trans ((adjacencyCount_eq_sum G B A).symm.trans hexact)
    have hpos : 0 < (A.filter (G.Adj w)).card := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a,(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  obtain ⟨x,y,z,hxy,hxz,hyz,hB,hxy',hxz'⟩ := hpath hBexact
  have hxB : x ∈ B := by simp [hB]
  have hyB : y ∈ B := by simp [hB]
  have hzB : z ∈ B := by simp [hB]
  obtain ⟨a,ha,hxa⟩ := hneighbor x hxB
  obtain ⟨b,hb,hyb⟩ := hneighbor y hyB
  obtain ⟨c,hc,hzc⟩ := hneighbor z hzB
  have hnone {w t t' : V} (hw : w ∈ B)
      (ht : t ∈ A) (ht' : t' ∈ A) (hwt : G.Adj w t) (hne : t ≠ t') : ¬ G.Adj w t' :=
    fun H => hne (Finset.card_le_one.mp (hlink w hw) _ (Finset.mem_filter.mpr ⟨ht,hwt⟩)
      _ (Finset.mem_filter.mpr ⟨ht',H⟩))
  have hdiffer {w w' s : V} (hw : w ∈ B)
      (hww' : G.Adj w w') (hws : G.Adj w s) (hw's : G.Adj w' s) : False :=
    hout hw (hsame {w,w',s} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hww',hws,hw's⟩) ▸
      Finset.mem_insert_self _ _)
  have hab : a ≠ b := by
    intro h
    exact hdiffer hxB hxy' hxa (h.symm ▸ hyb)
  have hac : a ≠ c := by
    intro h
    exact hdiffer hxB hxz' hxa (h.symm ▸ hzc)
  have hbc : b ≠ c := by
    intro H
    have hzb : G.Adj z b := H.symm ▸ hzc
    exact no_three_common_neighbors G hcodeg (fun he : x=b => hout hxB (he.symm ▸ hb))
      hyz (fun he => hout hyB (he.symm ▸ ha)) (fun he => hout hzB (he.symm ▸ ha))
      hxy' hxz' hxa hyb.symm hzb.symm (hAc.isClique hb ha hab.symm)
  have hAeq : ({a,b,c} : Finset V) = A := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    · rw [hAc.card_eq, Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩]
  let g : Fin 6 → V := ![x,c,b,a,y,z]
  have himage : (univ : Finset (Fin 6)).image g = univ := by
    rw [← hApart,← hAeq,hB]
    ext w
    constructor
    · rintro hw
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      fin_cases i <;> simp [g]
    · intro hw
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact Finset.mem_image.mpr ⟨3,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨2,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨1,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨4,Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨5,Finset.mem_univ _,rfl⟩
  have hcard : ((univ : Finset (Fin 6)).image g).card = (univ : Finset (Fin 6)).card := by
    rw [himage,Finset.card_univ,hV,Finset.card_univ,Fintype.card_fin]
  have hinj : Function.Injective g := by
    intro i j he
    exact Finset.injOn_of_card_image_eq hcard (Finset.mem_univ i) (Finset.mem_univ j) he
  exact ⟨g,hinj,hxa,hxy',hxz',hAc.isClique hc hb hbc.symm,hAc.isClique hc ha hac.symm,hzc.symm,
    hAc.isClique hb ha hab.symm,hyb.symm,hnone hxB ha hc hxa hac,hnone hxB ha hb hxa hab,
    fun H => hnone hyB hb ha hyb hab.symm H.symm,fun H => hnone hzB hc ha hzc hac.symm H.symm⟩

#print axioms no_three_common_neighbors
#print axioms eight_edge_triangle
#print axioms eight_edge_one_triangle_pattern

end Erdos1084.PaperBUniform
