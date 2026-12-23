import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.ShortDistortionChord
import PaperBUniform.SixHexagonCensus
import PaperBUniform.SixHexagonIncidenceGrid
import PaperBUniform.ActualTriangleLoss
import PaperBCompletion.ActualDenseTriangleBudget
import PaperBCompletion.ActualMarkedHexagonHub

/-! Charge each of the nine short edges to a genuine triangular face
of a six-contact hexagon. Two occurrences of an interior diagonal
give a nonnegative extra term and are not required for the bound. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion SixHexagonCensusGrid
open scoped BigOperators RealInnerProductSpace
open Classical

noncomputable section

def triangleOfShape {X : Finset Pt} {o : Pt} (central : Bool)
    (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : ∀ a b, shapeEdge central a b = true ↔ (contactShortGraph X o).Adj (v a) (v b))
    (k : Fin 4) : ActualShortTriangle X o := by
  let p := shapeTriangle central k
  have H := shape_triangle_short central k
  change (shapeEdge central p.1 p.2.1 && shapeEdge central p.1 p.2.2 &&
    shapeEdge central p.2.1 p.2.2) = true at H
  simp only [Bool.and_eq_true,and_assoc] at H
  exact ⟨v p.1,v p.2.1,v p.2.2,(hEdge _ _).mp H.1,(hEdge _ _).mp H.2.1,(hEdge _ _).mp H.2.2⟩

def shortIndexPair {X : Finset Pt} {o : Pt} (a b : ContactStarVertex X o) :
    ActualRCapIndex X o × ActualRCapIndex X o :=
  let u := (actualRCapEnumeration X o).symm a
  let v := (actualRCapEnumeration X o).symm b
  if u < v then (u,v) else (v,u)

theorem short_index_pair_mem {X : Finset Pt} {o : Pt} {a b : ContactStarVertex X o}
    (h : (contactShortGraph X o).Adj a b) : shortIndexPair a b ∈ actualRShortPairs X o := by
  let E := actualRCapEnumeration X o
  have hne : E.symm a ≠ E.symm b := fun e => h.ne (E.symm.injective e)
  rcases lt_or_gt_of_ne hne with hab | hba
  · unfold shortIndexPair
    rw [if_pos hab]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,by simpa only [E,Equiv.apply_symm_apply] using h⟩
  · unfold shortIndexPair
    rw [if_neg (not_lt_of_ge hba.le)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hba,by simpa only [E,Equiv.apply_symm_apply] using h.symm⟩

theorem short_index_pair_distortion {X : Finset Pt} {o : Pt} (a b : ContactStarVertex X o) :
    starShortDistortion (shortIndexPair a b) = (1/2:ℝ)-⟪contactStarRay a,contactStarRay b⟫ := by
  unfold shortIndexPair starShortDistortion starPairDot
  dsimp only
  split_ifs <;> simp only [Equiv.apply_symm_apply,real_inner_comm]

theorem short_index_pair_eq_endpoints {X : Finset Pt} {o : Pt} {a b c d : ContactStarVertex X o}
    (h : shortIndexPair a b = shortIndexPair c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let E := (actualRCapEnumeration X o).symm
  change (if E a < E b then (E a,E b) else (E b,E a)) =
    (if E c < E d then (E c,E d) else (E d,E c)) at h
  split_ifs at h
  · exact Or.inl ⟨E.injective (congrArg Prod.fst h),E.injective (congrArg Prod.snd h)⟩
  · exact Or.inr ⟨E.injective (congrArg Prod.fst h),E.injective (congrArg Prod.snd h)⟩
  · exact Or.inr ⟨E.injective (congrArg Prod.snd h),E.injective (congrArg Prod.fst h)⟩
  · exact Or.inl ⟨E.injective (congrArg Prod.snd h),E.injective (congrArg Prod.fst h)⟩

/-- All three sides were contacts in the original packing. -/
def ExactShortTriangle {X : Finset Pt} {o : Pt} (t : ActualShortTriangle X o) : Prop :=
  ⟪contactStarRay t.a,contactStarRay t.b⟫ = (1/2:ℝ) ∧
  ⟪contactStarRay t.a,contactStarRay t.c⟫ = (1/2:ℝ) ∧
  ⟪contactStarRay t.b,contactStarRay t.c⟫ = (1/2:ℝ)

private theorem short_triangle_distorted_pair {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) (h : ¬ ExactShortTriangle t) :
    ∃ p ∈ starDistortedShortPairs X o,
      actualRCapEnumeration X o p.1 ∈ triangleVertices t ∧
      actualRCapEnumeration X o p.2 ∈ triangleVertices t := by
  have emit (a b : ContactStarVertex X o) (hab : (contactShortGraph X o).Adj a b)
      (ha : a ∈ triangleVertices t) (hb : b ∈ triangleVertices t)
      (hne : ⟪contactStarRay a,contactStarRay b⟫ ≠ (1/2:ℝ)) :
      ∃ p ∈ starDistortedShortPairs X o,
        actualRCapEnumeration X o p.1 ∈ triangleVertices t ∧
        actualRCapEnumeration X o p.2 ∈ triangleVertices t := by
    refine ⟨shortIndexPair a b,Finset.mem_filter.mpr ⟨short_index_pair_mem hab,?_⟩,?_⟩
    · rw [short_index_pair_distortion]
      exact sub_pos.mpr (lt_of_le_of_ne (contactStarRay_inner_le_half hX _ _ hab.1) hne)
    · unfold shortIndexPair
      dsimp only
      split_ifs <;> simp only [Equiv.apply_symm_apply]
      · exact ⟨ha,hb⟩
      · exact ⟨hb,ha⟩
  by_cases hab : ⟪contactStarRay t.a,contactStarRay t.b⟫ = (1/2:ℝ)
  · by_cases hac : ⟪contactStarRay t.a,contactStarRay t.c⟫ = (1/2:ℝ)
    · exact emit t.b t.c t.bc (by simp [triangleVertices]) (by simp [triangleVertices])
        (fun hbc => h ⟨hab,hac,hbc⟩)
    · exact emit t.a t.c t.ac (by simp [triangleVertices]) (by simp [triangleVertices]) hac
  · exact emit t.a t.b t.ab (by simp [triangleVertices]) (by simp [triangleVertices]) hab

/-- Two distinct short triangles sharing at most one vertex cannot both
use the lone distorted edge of the actual star. -/
theorem one_distortion_exact_triangle {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (t r : ActualShortTriangle X o) (u : ContactStarVertex X o)
    (hMeet : ∀ z ∈ triangleVertices t, z ∈ triangleVertices r → z = u)
    (hFew : (starDistortedShortPairs X o).card ≤ 1) :
    ExactShortTriangle t ∨ ExactShortTriangle r := by
  classical
  by_contra h
  obtain ⟨p,hp,hpa,hpb⟩ := short_triangle_distorted_pair hX t (fun H => h (.inl H))
  obtain ⟨q,hq,hqa,hqb⟩ := short_triangle_distorted_pair hX r (fun H => h (.inr H))
  have he : p = q := Finset.card_le_one.mp hFew p hp q hq
  subst q
  have hne : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  exact hne.ne ((actualRCapEnumeration X o).injective
    ((hMeet _ hpa hqa).trans (hMeet _ hpb hqb).symm))

private def shapeSlot {X : Finset Pt} {o : Pt} (central : Bool)
    (v : Fin 6 ≃ ContactStarVertex X o) (p : Fin 4 × Fin 3) :
    ActualRCapIndex X o × ActualRCapIndex X o :=
  shortIndexPair (v (shapeSide central p.1 p.2).1) (v (shapeSide central p.1 p.2).2)

private theorem distortion_le_sum_triangle_sides {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (central : Bool) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : ∀ a b, shapeEdge central a b = true ↔ (contactShortGraph X o).Adj (v a) (v b)) :
    starTotalShortDistortion X o ≤
      ∑ i : Fin 4, ∑ j : Fin 3, starShortDistortion (shapeSlot central v (i,j)) := by
  classical
  let S := actualRShortPairs X o
  let occ : Finset (Fin 4 × Fin 3) := Finset.univ ×ˢ Finset.univ
  let f := shapeSlot central v
  have hMap (p : Fin 4 × Fin 3) (_hp : p ∈ occ) : f p ∈ S :=
    short_index_pair_mem ((hEdge _ _).mp (shape_side_short central p.1 p.2))
  have hCover (p : ActualRCapIndex X o × ActualRCapIndex X o) (hp : p ∈ S) : ∃ q ∈ occ, f q = p := by
    let E := actualRCapEnumeration X o
    let i := v.symm (E p.1)
    let j := v.symm (E p.2)
    have hij := (Finset.mem_filter.mp hp).2.1
    have hab := (Finset.mem_filter.mp hp).2.2
    have hShort : shapeEdge central i j = true := (hEdge _ _).mpr (by
      simpa [i,j,v.apply_symm_apply] using hab)
    obtain ⟨k,s,hs | hs⟩ := shape_short_edges_covered central i j hShort
    · refine ⟨(k,s),by simp [occ],?_⟩
      unfold f shapeSlot
      rw [hs]
      simp [shortIndexPair,i,j,E,Equiv.apply_symm_apply,Equiv.symm_apply_apply,hij]
    · refine ⟨(k,s),by simp [occ],?_⟩
      unfold f shapeSlot
      rw [hs]
      simp [shortIndexPair,i,j,E,Equiv.apply_symm_apply,Equiv.symm_apply_apply,
        not_lt_of_ge hij.le]
  have hfibre := Finset.sum_fiberwise_of_maps_to hMap (fun q => starShortDistortion (f q))
  rw [←Finset.sum_product (f := fun q : Fin 4 × Fin 3 => starShortDistortion (shapeSlot central v q))]
  change (∑ p ∈ S, starShortDistortion p) ≤ ∑ q ∈ occ, starShortDistortion (f q)
  rw [←hfibre]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨q,hq,hf⟩ := hCover p hp
  have hSub : ({q} : Finset (Fin 4 × Fin 3)) ⊆ occ.filter (fun r => f r = p) :=
    Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hq,hf⟩)
  calc
    _ = ∑ r ∈ ({q} : Finset (Fin 4 × Fin 3)), starShortDistortion (f r) := by simp [hf]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun r hr _ =>
      (star_short_distortion_bounds hX (f r) (hMap r (Finset.mem_filter.mp hr).1)).1)

private theorem shape_triangle_list_nodup : ∀ central : Bool,
    (List.ofFn (shapeTriangle central)).Nodup := by decide

private theorem shape_triangle_mem (central : Bool) (j : Fin 4) :
    shapeTriangle central j ∈ triangleSlots.toFinset := by
  have H : shapeTriangle central j ∈ List.ofFn (shapeTriangle central) := List.mem_ofFn.mpr ⟨j,rfl⟩
  rw [←shape_triangle_slots] at H
  exact List.mem_toFinset.mpr (List.mem_filter.mp H).1

/-- Number the actual triangular orbits by the four triangles in the
hexagon pattern, preserving the genuine open triangular regions. -/
theorem shape_triangle_orbit_numbering {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (hc : Fintype.card (ContactStarVertex X o) = 6)
    (hShape : actualNontriangularLengths (o:=o) hX = [6])
    (central : Bool) (v : Fin 6 ≃ ContactStarVertex X o)
    (hEdge : ∀ a b, shapeEdge central a b = true ↔ (contactShortGraph X o).Adj (v a) (v b)) :
    ∃ e : Fin 4 ≃ ↥(actualDenseTriangleOrbits (o:=o) hX), ∀ k,
      actualDartOrbitRegion hX (e k).val = actualShortTriangleFace hX (triangleOfShape central v hEdge k) := by
  classical
  let G := contactShortGraph X o
  let O := actualDenseTriangleOrbits (o:=o) hX
  let K := G.cliqueFinset 3
  let T := triangleOfShape central v hEdge
  have hfour : 4 ≤ Fintype.card (ContactStarVertex X o) := by omega
  have hO : O.card = 4 := by
    have H := actualDenseTriangle_count_identity_list hX hconn hfour
    rw [hShape,hc] at H
    norm_num at H
    exact H
  obtain ⟨rep,hRegion,hInj⟩ := dense_triangle_orbits_representatives hX hconn hfour
  let repClique (a : ↥O) : ↥K :=
    ⟨triangleVertices (rep a),SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨(rep a).ab,(rep a).ac,(rep a).bc⟩)⟩
  have hp : Function.Injective repClique := fun _ _ h => hInj (congrArg Subtype.val h)
  have hK : K.card ≤ 4 := by
    have H := labelled_triangle_slots_eq_cliques G v (shapeEdge central) hEdge
    change (triangleSlots.filter (shapeTriangleTest central)).toFinset.image
      (fun t => (triangleKey t).image v) = K at H
    rw [shape_triangle_slots] at H
    rw [←H]
    have c := Finset.card_image_le (s := (List.ofFn (shapeTriangle central)).toFinset)
      (f := fun t => (triangleKey t).image v)
    rw [list_toFinset_card (shape_triangle_list_nodup central),List.length_ofFn] at c
    exact c
  have hCards : Fintype.card ↥O = Fintype.card ↥K := by
    have H := Fintype.card_le_of_injective repClique hp
    simp only [Fintype.card_coe] at H ⊢
    omega
  let P := Equiv.ofBijective repClique
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hp,hCards⟩)
  let kClique (k : Fin 4) : ↥K :=
    ⟨triangleVertices (T k),SimpleGraph.mem_cliqueFinset_iff.mpr
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨(T k).ab,(T k).ac,(T k).bc⟩)⟩
  have hkClique : Function.Injective kClique := by
    intro i j u
    have hvi : triangleVertices (T i) = (triangleKey (shapeTriangle central i)).image v := by
      simp [triangleVertices,T,triangleOfShape,triangleKey,id,Finset.image_insert]
    have hvj : triangleVertices (T j) = (triangleKey (shapeTriangle central j)).image v := by
      simp [triangleVertices,T,triangleOfShape,triangleKey,id,Finset.image_insert]
    have hv : triangleVertices (T i) = triangleVertices (T j) := congrArg Subtype.val u
    rw [hvi,hvj] at hv
    have H := congrArg (fun t : Finset (ContactStarVertex X o) => t.image v.symm) hv
    have hKey : triangleKey (shapeTriangle central i) = triangleKey (shapeTriangle central j) := by
      simpa [Finset.image_image,Function.comp_apply] using H
    have hs := triangle_slot_key_inj ⟨shapeTriangle central i,shape_triangle_mem central i⟩
      ⟨shapeTriangle central j,shape_triangle_mem central j⟩ hKey
    exact shape_triangle_injective central i j (congrArg Subtype.val hs)
  let f (k : Fin 4) := P.symm (kClique k)
  have hf : Function.Injective f := P.symm.injective.comp hkClique
  have hFo : Fintype.card (Fin 4) = Fintype.card ↥O := by simp [hO]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,hFo⟩)
  refine ⟨e,fun k => ?_⟩
  have he : triangleVertices (rep (f k)) = triangleVertices (T k) :=
    congrArg Subtype.val (P.apply_symm_apply (kClique k))
  exact (hRegion (f k)).trans (triangle_face_eq_of_vertices_eq hX (rep (f k)) (T k) he)

/-- Each actual short edge contributes at least once to the joint area
loss of the four genuine triangular faces. -/
theorem six_hexagon_triangular_area_lower {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [6]) :
    4*triangleBaseArea+starTotalShortDistortion X o/3 ≤
      ∑ r ∈ actualDenseTriangleOrbits (o:=o) hX, actualDenseTriangleFaceArea hX r := by
  classical
  obtain ⟨vs,hvs,hCases⟩ := six_hexagon_short_graph_shapes hX hd he hMax hShape
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  let v := Equiv.ofBijective vs
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hvs,(Fintype.card_fin 6).trans hc.symm⟩)
  obtain ⟨central,hEdge⟩ : ∃ central : Bool, ∀ i j : Fin 6,
      shapeEdge central i j = true ↔ (contactShortGraph X o).Adj (v i) (v j) := by
    rcases hCases with h | h
    · exact ⟨true,fun i j => (h i j).symm⟩
    · exact ⟨false,fun i j => (h i j).symm⟩
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  obtain ⟨e,heq⟩ := shape_triangle_orbit_numbering hX hconn hc hShape central v hEdge
  let t := triangleOfShape central v hEdge
  have hLoss (k : Fin 4) :
      triangleBaseArea+(∑ j : Fin 3, starShortDistortion (shapeSlot central v (k,j)))/3 ≤
        actualDenseTriangleFaceArea hX (e k).val := by
    have H := short_triangle_joint_distortion_loss (contactStarRay (t k).a)
      (contactStarRay (t k).b) (contactStarRay (t k).c)
      (contactStarRay_norm _) (contactStarRay_norm _) (contactStarRay_norm _)
      (t k).ab.2.le (contactStarRay_inner_le_half hX _ _ (t k).ab.1)
      (t k).ac.2.le (contactStarRay_inner_le_half hX _ _ (t k).ac.1)
      (t k).bc.2.le (contactStarRay_inner_le_half hX _ _ (t k).bc.1)
    rw [triangleArea_equilateral_base,←threeDart_triangle_face_measure_eq_closed hX (t k)] at H
    unfold actualDenseTriangleFaceArea
    rw [heq k]
    have hSide :
        (∑ j : Fin 3, starShortDistortion (shapeSlot central v (k,j))) =
          (1/2-⟪contactStarRay (t k).a,contactStarRay (t k).b⟫) +
          (1/2-⟪contactStarRay (t k).a,contactStarRay (t k).c⟫) +
          (1/2-⟪contactStarRay (t k).b,contactStarRay (t k).c⟫) := by
      simp [Fin.sum_univ_succ,shapeSlot,shapeSide,short_index_pair_distortion,t,triangleOfShape,add_assoc,id] <;> ring
    rw [hSide]
    change _ ≤ (solidAngle (actualShortTriangleFace hX (t k)).val).toReal
    linarith only [H]
  have hSum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => hLoss k)
  rw [Finset.sum_add_distrib,←Finset.sum_div] at hSum
  have hBase : (∑ _k : Fin 4,triangleBaseArea) = 4*triangleBaseArea := by
    simp [Finset.sum_const,nsmul_eq_mul]
  rw [hBase,Equiv.sum_comp e (fun r => actualDenseTriangleFaceArea hX r.val)] at hSum
  have hOrbits := Finset.sum_subtype (F:=inferInstance) (actualDenseTriangleOrbits (o:=o) hX)
    (fun _ => Iff.rfl) (actualDenseTriangleFaceArea hX)
  rw [←hOrbits] at hSum
  have hDist := distortion_le_sum_triangle_sides hX central v hEdge
  linarith only [hDist,hSum]

/-- Deduct the four triangular faces, with their joint distortion
losses, from the one hexagonal region. -/
theorem six_hexagon_face_area_upper {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ u : ContactStarVertex X o, Fintype.card (ActualShortNeighbor u) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [6])
    (f : ActualDartOrbit (o:=o) hX) (hf : actualDartOrbitLength hX f = 6) :
    actualDenseTriangleFaceArea hX f ≤
      4*Real.pi-4*triangleBaseArea-starTotalShortDistortion X o/3 := by
  classical
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  have hFour : 4 ≤ Fintype.card (ContactStarVertex X o) := by omega
  obtain ⟨g,hg,_,_⟩ := actual_marked_hexagon_unique_nontriangle hX hShape
  have hfg : f = g := by
    have h : f ∈ actualNontriangularOrbits (o:=o) hX :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hf]; decide⟩
    rwa [hg,Finset.mem_singleton] at h
  have hSplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ActualDartOrbit (o:=o) hX))
    (fun r => actualDartOrbitLength hX r = 3) (actualDenseTriangleFaceArea hX)
  change (∑ r ∈ actualDenseTriangleOrbits (o:=o) hX, actualDenseTriangleFaceArea hX r) +
    (∑ r ∈ actualNontriangularOrbits (o:=o) hX, actualDenseTriangleFaceArea hX r) = _ at hSplit
  rw [hg,Finset.sum_singleton,actualDenseTriangle_orbit_area_sum hX hconn hFour,←hfg] at hSplit
  have H := six_hexagon_triangular_area_lower hX hd he hMax hShape
  linarith only [H,hSplit]

#print axioms six_hexagon_triangular_area_lower
#print axioms six_hexagon_face_area_upper
#print axioms one_distortion_exact_triangle

end
end Erdos1084.PaperBUniform
