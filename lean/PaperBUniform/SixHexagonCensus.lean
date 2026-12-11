import PaperBUniform.SixHexagonCensusGrid
import PaperBUniform.SixHexagonTriangleCensus
import PaperBUniform.FourWheelRays
import PaperBUniform.CompleteWheelPanelTransfer
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset

/-! Transfer the finite hexagon census to the actual short-edge graph.
Both statistics used in the certificate are derived from the graph
after relabelling. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace
open Classical

noncomputable section

namespace SixHexagonCensusGrid

private def packBits : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*packBits bs

private theorem pack_bits_lt (bits : List Bool) : packBits bits < 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b bs ih =>
    simp only [packBits,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.false_eq_true,if_true,if_false,zero_add] <;> omega

private theorem pack_bits_get (bits : List Bool) (n : ℕ) (hn : n < bits.length) :
    (packBits bits).testBit n = bits[n] := by
  induction bits generalizing n with
  | nil => simp at hn
  | cons b bs ih =>
    cases n with
    | zero =>
      simp only [packBits,Nat.testBit_zero,List.getElem_cons_zero]
      cases b <;> simp <;> omega
    | succ k =>
      have hdiv : packBits (b::bs)/2 = packBits bs := by
        cases b <;> simp only [packBits,Bool.false_eq_true,if_true,if_false,zero_add] <;> omega
      rw [Nat.testBit_succ,hdiv]
      exact ih k (by simpa using hn)

theorem mask_of_normalized_graph {V : Type*} (G : SimpleGraph V) (v : Fin 6 → V)
    (h01 : G.Adj (v 0) (v 1)) (h02 : G.Adj (v 0) (v 2)) (h03 : G.Adj (v 0) (v 3))
    (h12 : G.Adj (v 1) (v 2)) (h13 : G.Adj (v 1) (v 3)) (h23 : ¬G.Adj (v 2) (v 3)) :
    ∃ m : Fin 512, ∀ i j : Fin 6, edge m.val i j = true ↔ G.Adj (v i) (v j) := by
  classical
  let B (i j : Fin 6) : Bool := decide (G.Adj (v i) (v j))
  let bits := [B 0 4,B 0 5,B 1 4,B 1 5,B 2 4,B 2 5,B 3 4,B 3 5,B 4 5]
  have hmlt : packBits bits < 512 := lt_of_lt_of_eq (pack_bits_lt bits) (by simp [bits])
  let m : Fin 512 := ⟨packBits bits,hmlt⟩
  have hb0 : m.val.testBit 0 = B 0 4 := pack_bits_get bits 0 (by simp [bits])
  have hb1 : m.val.testBit 1 = B 0 5 := pack_bits_get bits 1 (by simp [bits])
  have hb2 : m.val.testBit 2 = B 1 4 := pack_bits_get bits 2 (by simp [bits])
  have hb3 : m.val.testBit 3 = B 1 5 := pack_bits_get bits 3 (by simp [bits])
  have hb4 : m.val.testBit 4 = B 2 4 := pack_bits_get bits 4 (by simp [bits])
  have hb5 : m.val.testBit 5 = B 2 5 := pack_bits_get bits 5 (by simp [bits])
  have hb6 : m.val.testBit 6 = B 3 4 := pack_bits_get bits 6 (by simp [bits])
  have hb7 : m.val.testBit 7 = B 3 5 := pack_bits_get bits 7 (by simp [bits])
  have hb8 : m.val.testBit 8 = B 4 5 := pack_bits_get bits 8 (by simp [bits])
  have hSym (i j : Fin 6) : B i j = B j i := by
    unfold B
    rw [G.adj_comm]
  have hEdge (i j : Fin 6) : edge m.val i j = B i j := by
    fin_cases i <;> fin_cases j <;>
      simp [edge,hb0,hb1,hb2,hb3,hb4,hb5,hb6,hb7,hb8,hSym 4 0,hSym 5 0,hSym 4 1,hSym 5 1,hSym 4 2,hSym 5 2,hSym 4 3,hSym 5 3,hSym 5 4,
        B,G.irrefl,h01,h01.symm,h02,h02.symm,h03,h03.symm,h12,h12.symm,h13,h13.symm,h23,
        show ¬G.Adj (v 3) (v 2) from fun h => h23 h.symm]
  exact ⟨m,fun i j => by rw [hEdge i j]; simp [B]⟩

theorem list_toFinset_card {α : Type*} [DecidableEq α] {l : List α} (h : l.Nodup) :
    l.toFinset.card = l.length := by
  rw [←List.toFinset_eq h]
  rfl

private theorem vertex_list_eq_ofFn : vertices = List.ofFn (fun i : Fin 6 => i) := by decide
private theorem vertices_nodup : vertices.Nodup := by decide
private theorem vertices_mem : ∀ i : Fin 6, i ∈ vertices := by decide

theorem mask_degree_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : Fin 6 ≃ V) (m : Fin 512)
    (hEdge : ∀ i j, edge m.val i j = true ↔ G.Adj (v i) (v j)) (a : Fin 6) :
    degreeCount m.val a = G.degree (v a) := by
  let B := vertices.filter (edge m.val a)
  have hB : B.toFinset.image v = G.neighborFinset (v a) := by
    ext x
    obtain ⟨i,rfl⟩ := v.surjective x
    constructor
    · intro H
      obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp H
      have hj' := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
      rw [v.injective hv] at hj'
      exact (G.mem_neighborFinset _ _).mpr ((hEdge a i).mp hj')
    · intro H
      have ha := (G.mem_neighborFinset _ _).mp H
      exact Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨vertices_mem i,(hEdge a i).mpr ha⟩),rfl⟩
  have H := congrArg Finset.card hB
  rw [Finset.card_image_of_injective _ v.injective,list_toFinset_card (vertices_nodup.filter _),
    G.card_neighborFinset_eq_degree] at H
  exact H

theorem mask_bit_count_of_nine_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 6 ≃ V) (m : Fin 512)
    (hEdge : ∀ i j, edge m.val i j = true ↔ G.Adj (v i) (v j)) (he : G.edgeFinset.card = 9) :
    bitCount m.val = 4 := by
  have H := degree_sum_gate m
  unfold DegreeGate at H
  rw [vertex_list_eq_ofFn,List.map_ofFn,panel_sum_ofFn_eq_finset_sum] at H
  change (∑ i : Fin 6, degreeCount m.val i) = 2*(5+bitCount m.val) at H
  simp_rw [mask_degree_eq G v m hEdge] at H
  rw [Equiv.sum_comp v (fun x => G.degree x),G.sum_degrees_eq_twice_card_edges,he] at H
  omega

def triangleKey (t : Fin 6 × Fin 6 × Fin 6) : Finset (Fin 6) := {t.1,t.2.1,t.2.2}

private theorem triangle_slot_keys :
    triangleSlots.toFinset.image triangleKey = (Finset.univ : Finset (Fin 6)).powersetCard 3 := by decide

theorem triangle_slot_key_inj :
    ∀ (a b : ↥triangleSlots.toFinset), triangleKey a.val = triangleKey b.val → a = b := by decide

private theorem triangle_slots_nodup : triangleSlots.Nodup := by decide

def triangleTest (E : Fin 6 → Fin 6 → Bool) (t : Fin 6 × Fin 6 × Fin 6) : Bool :=
  E t.1 t.2.1 && E t.1 t.2.2 && E t.2.1 t.2.2

theorem labelled_triangle_slots_eq_cliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 6 ≃ V) (E : Fin 6 → Fin 6 → Bool)
    (hEdge : ∀ i j, E i j = true ↔ G.Adj (v i) (v j)) :
    (triangleSlots.filter (triangleTest E)).toFinset.image (fun t => (triangleKey t).image v) =
      G.cliqueFinset 3 := by
  let T := triangleSlots.filter (triangleTest E)
  let S (t : Fin 6 × Fin 6 × Fin 6) := (triangleKey t).image v
  have hSI (a b c : Fin 6) : S (a,b,c) = {v a,v b,v c} := by simp [S,triangleKey]
  change T.toFinset.image S = G.cliqueFinset 3
  have hMap : T.toFinset.image S = G.cliqueFinset 3 := by
    ext u
    constructor
    · intro h
      obtain ⟨⟨a,b,c⟩,hb,rfl⟩ := Finset.mem_image.mp h
      have hb' := (List.mem_filter.mp (List.mem_toFinset.mp hb)).2
      change (E a b && E a c && E b c) = true at hb'
      simp only [Bool.and_eq_true,and_assoc] at hb'
      rw [hSI]
      exact SimpleGraph.mem_cliqueFinset_iff.mpr (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(hEdge _ _).mp hb'.1,(hEdge _ _).mp hb'.2.1,(hEdge _ _).mp hb'.2.2⟩)
    · intro hu
      have hU := SimpleGraph.mem_cliqueFinset_iff.mp hu
      let q := u.image v.symm
      have hq : q ∈ triangleSlots.toFinset.image triangleKey := by
        rw [triangle_slot_keys]
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
          unfold q; rw [Finset.card_image_of_injective _ v.symm.injective,hU.card_eq]⟩
      obtain ⟨⟨a,b,c⟩,hmem,hKey⟩ := Finset.mem_image.mp hq
      have hS : S (a,b,c) = u := by
        unfold S
        rw [hKey]
        unfold q
        rw [Finset.image_image]
        simp
      have hABC := hU
      rw [←hS,hSI] at hABC
      have hB := SimpleGraph.is3Clique_triple_iff.mp hABC
      refine Finset.mem_image.mpr ⟨(a,b,c),List.mem_toFinset.mpr (List.mem_filter.mpr ⟨
        List.mem_toFinset.mp hmem,?_⟩),hS⟩
      simp only [triangleTest,Bool.and_eq_true,and_assoc]
      exact ⟨(hEdge _ _).mpr hB.1,(hEdge _ _).mpr hB.2.1,(hEdge _ _).mpr hB.2.2⟩
  exact hMap

theorem mask_triangle_count_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin 6 ≃ V) (m : Fin 512)
    (hEdge : ∀ i j, edge m.val i j = true ↔ G.Adj (v i) (v j)) :
    triangleCount m.val = (G.cliqueFinset 3).card := by
  let T := triangleSlots.filter (triangleTest (edge m.val))
  let S (t : Fin 6 × Fin 6 × Fin 6) := (triangleKey t).image v
  have hMap : T.toFinset.image S = G.cliqueFinset 3 :=
    labelled_triangle_slots_eq_cliques G v (edge m.val) hEdge
  have hinj : Set.InjOn S ↑T.toFinset := by
    intro a ha b hb hab
    have ha' : a ∈ triangleSlots.toFinset := List.mem_toFinset.mpr
      (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hb' : b ∈ triangleSlots.toFinset := List.mem_toFinset.mpr
      (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    have H : triangleKey a = triangleKey b := by
      have heq := congrArg (fun p : Finset V => p.image v.symm) hab
      simpa [S,Finset.image_image,Function.comp_apply] using heq
    exact congrArg Subtype.val (triangle_slot_key_inj ⟨a,ha'⟩ ⟨b,hb'⟩ H)
  rw [←hMap,(Finset.card_image_iff).mpr hinj,list_toFinset_card (triangle_slots_nodup.filter _)]
  rfl

end SixHexagonCensusGrid

open SixHexagonCensusGrid

/-- Every actual six-contact hexagon with maximum short degree four
has one of the two labelled short graphs used in the lens calculation. -/
theorem six_hexagon_short_graph_shapes {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [6]) :
    let G := contactShortGraph X o
    ∃ v : Fin 6 → ContactStarVertex X o, Function.Injective v ∧
      ((∀ i j, G.Adj (v i) (v j) ↔ centralEdge i j = true) ∨
        (∀ i j, G.Adj (v i) (v j) ↔ pathEdge i j = true)) := by
  classical
  let G := contactShortGraph X o
  obtain ⟨v,h01,h02,h03,h12,h13,h23⟩ := six_hexagon_normalize_shared_triangles hX hd he hShape
  obtain ⟨m,hM⟩ := mask_of_normalized_graph G v h01 h02 h03 h12 h13 h23
  have hBits := mask_bit_count_of_nine_edges G v m hM he
  have hDeg (i : Fin 6) : degreeCount m.val i ≤ 4 := by
    rw [mask_degree_eq G v m hM,←G.card_neighborSet_eq_degree]
    exact hMax (v i)
  have hTri : 4 ≤ triangleCount m.val := by
    rw [mask_triangle_count_eq G v m hM]
    exact six_hexagon_has_four_cliques hX hd he hShape
  let w := witness m.val
  obtain ⟨hInj,hWitness⟩ : Relabels m.val w := census_gate m ⟨hBits,hDeg⟩ hTri
  let u (i : Fin 6) := v (label w i)
  have hu : Function.Injective u := fun _ _ h => hInj _ _ (v.injective h)
  cases hK : w.shape
  · exfalso
    simp only [hK] at hWitness
    let r (i : Fin 4) := u (firstFour i)
    have hShort (i j : Fin 4) (hij : i ≠ j) : G.Adj (r i) (r j) :=
      (hM _ _).mp (hWitness i j hij)
    exact no_short_four_clique (fun i => contactStarRay (r i)) (fun _ => contactStarRay_norm _)
      (fun i j hij => (hShort i j hij).2.le)
      (fun i j hij => contactStarRay_inner_le_half hX _ _ (hShort i j hij).ne)
  · exfalso
    simp only [hK] at hWitness
    let r (i : Fin 4) := u (rimSlot i)
    have hSpoke (i : Fin 4) : G.Adj (u 0) (r i) := (hM _ _).mp (hWitness i).1
    have hRim (i : Fin 4) : G.Adj (r i) (r (i+1)) := (hM _ _).mp (hWitness i).2
    have hr : Function.Injective r := by
      intro i j H
      have heq := congrArg Fin.val (hu H)
      change i.val+1 = j.val+1 at heq
      exact Fin.ext (by omega)
    exact impossible_four_wheel_quarter (contactStarRay (u 0)) (fun i => contactStarRay (r i))
      (contactStarRay_norm _) (fun _ => contactStarRay_norm _)
      (fun i => ⟨(by norm_num : (1/4:ℝ) ≤ 1/3).trans_lt (hSpoke i).2,
        contactStarRay_inner_le_half hX _ _ (hSpoke i).ne⟩)
      (fun i j hij => contactStarRay_inner_le_half hX _ _ (fun H => hij (hr H)))
      (fun i => (by norm_num : (1/4:ℝ) ≤ 1/3).trans_lt (hRim i).2)
  · simp only [hK] at hWitness
    exact ⟨u,hu,Or.inl (fun i j => (hM _ _).symm.trans (by rw [hWitness i j]))⟩
  · simp only [hK] at hWitness
    exact ⟨u,hu,Or.inr (fun i j => (hM _ _).symm.trans (by rw [hWitness i j]))⟩

#print axioms six_hexagon_short_graph_shapes

end
end Erdos1084.PaperBUniform
