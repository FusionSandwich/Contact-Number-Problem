import PaperBUniform.SixDenseFaceCensus
import PaperBCompletion.ActualDenseFacePricesData

/-! A connected six-contact star cannot have only triangles and quadrilaterals.
The perimeter bound forces each quadrilateral onto one of two area intervals.
The actual face partition rules out both having a large quadrilateral and
having every quadrilateral small. -/
namespace Erdos1084.PaperBUniform

open Classical BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 800000

private theorem short_triangle_corner_le_half_pi {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (a b c : ContactStarVertex X o)
    (hab : (contactShortGraph X o).Adj a b) (hac : (contactShortGraph X o).Adj a c)
    (hbc : (contactShortGraph X o).Adj b c) :
    actualTriangleAngle (contactStarRay a) (contactStarRay b) (contactStarRay c) ≤ Real.pi/2 := by
  have H := actualTriangleAngle_cos_bounds _ _ _ (contactStarRay_norm a)
    (contactStarRay_norm b) (contactStarRay_norm c) hab.2.le
    (contactStarRay_inner_le_half hX a b hab.1) hac.2.le
    (contactStarRay_inner_le_half hX a c hac.1) hbc.2.le
    (contactStarRay_inner_le_half hX b c hbc.1)
  unfold actualTriangleAngle at H ⊢
  rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)]
  exact Real.arccos_le_pi_div_two.mpr ((by norm_num : (0 : ℝ) ≤ 1/9).trans H.1)

private theorem short_triangle_orbit_area_upper {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hconn : (contactShortGraph X o).Connected)
    (h4 : 4 ≤ Fintype.card (ContactStarVertex X o))
    (f : ActualDartOrbit (o:=o) hX) (hf : f ∈ actualDenseTriangleOrbits hX) :
    actualDenseTriangleFaceArea hX f ≤ Real.pi/2 := by
  obtain ⟨t,_,hA⟩ := actual_length_three_orbit_measured_girard hX hconn h4 f
    (Finset.mem_filter.mp hf).2
  have h1 := short_triangle_corner_le_half_pi hX t.a t.b t.c t.ab t.ac t.bc
  have h2 := short_triangle_corner_le_half_pi hX t.b t.a t.c t.ab.symm t.bc t.ac
  have h3 := short_triangle_corner_le_half_pi hX t.c t.a t.b t.ac.symm t.bc.symm t.ab
  change solidAngle.real (actualDartOrbitRegion hX f).val ≤ _
  linarith only [hA,h1,h2,h3]

private theorem orbit_walk_length {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (f : ActualDartOrbit (o:=o) hX) :
    actualWholeWalkLength hX (actualDartOrbitRegion hX f) = actualDartOrbitLength hX f := by
  let E := actualDartOrbitRegionEquiv hX hconn
  have H := actualWholeWalkLength_eq_orbitLength hX hconn (E f)
  change actualWholeWalkLength hX (E f) = actualDartOrbitLength hX (E.symm (E f)) at H
  rw [Equiv.symm_apply_apply] at H
  exact H

theorem quadrilateral_area_intervals {X : Finset Pt} {o : Pt}
    (hOuter : GeneralSphericalOuterIsoperimetry) (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (f : ActualDartOrbit (o:=o) hX) (hlen : actualDartOrbitLength hX f = 4) :
    actualDenseTriangleFaceArea hX f < Real.pi ∨ 3*Real.pi < actualDenseTriangleFaceArea hX f := by
  let F := actualDartOrbitRegion hX f
  let A := solidAngle.real F.val
  change A < Real.pi ∨ 3*Real.pi < A
  by_contra hn
  push_neg at hn
  have hprod := mul_nonneg (sub_nonneg.mpr hn.1) (sub_nonneg.mpr hn.2)
  have hsq : 3*Real.pi^2 ≤ A*(4*Real.pi-A) := by nlinarith only [hprod]
  have hP := actual_whole_walk_perimeter_strict_length hOuter hX hconn F
  change Real.sqrt (A*(4*Real.pi-A)) < (actualWholeWalkLength hX (actualDartOrbitRegion hX f):ℝ)*_ at hP
  rw [orbit_walk_length hX hconn f, hlen] at hP
  have hη := wheelLossEta_pos
  unfold wheelLossEta triangleThreshold at hη
  have hPa : Real.sqrt (A*(4*Real.pi-A)) < 8*Real.pi/5 := by
    change Real.sqrt (A*(4*Real.pi-A)) < _ at hP
    linarith only [hP,hη]
  have hsq' := pow_lt_pow_left₀ hPa (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [Real.sq_sqrt ((by positivity : 0 ≤ 3*Real.pi^2).trans hsq)] at hsq'
  nlinarith only [hsq,hsq',sq_nonneg Real.pi]

theorem actual_six_quadrilaterals_only_impossible (hOuter : GeneralSphericalOuterIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (hconn : (contactShortGraph X o).Connected)
    (hfaces : ∀ m ∈ actualNontriangularLengths (o:=o) hX, m = 4) : False := by
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h4 : 4 ≤ Fintype.card (ContactStarVertex X o) := by omega
  let Q := actualNontriangularOrbits (o:=o) hX
  let T := actualDenseTriangleOrbits (o:=o) hX
  let A := actualDenseTriangleFaceArea (o:=o) hX
  have hQ : Q.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have H := actual_dense_nontriangular_list_nonempty hX hconn h4 (by omega)
    exact H (by simp [actualNontriangularLengths, show actualNontriangularOrbits hX = ∅ from he])
  have hlen (f : ActualDartOrbit (o:=o) hX) (hf : f ∈ Q) : actualDartOrbitLength hX f = 4 := by
    apply hfaces
    exact (Multiset.mem_sort (·≤·)).mpr (Multiset.mem_map.mpr ⟨f,hf,rfl⟩)
  have hcnt : (T.card:ℝ)+2*(Q.card:ℝ)=8 := by
    have H := actualDenseTriangle_count_identity hX hconn h4
    have Hq : (∑ f ∈ Q, (actualDartOrbitLength hX f-2)) = 2*Q.card := by
      calc
        _ = ∑ _f ∈ Q, (2:ℕ) := Finset.sum_congr rfl (fun f hf => by rw [hlen f hf])
        _ = _ := by simp [Nat.mul_comm]
    change T.card + (∑ f ∈ Q, (actualDartOrbitLength hX f-2)) + 4 = _ at H
    rw [Hq,hc] at H
    have Hn : T.card+2*Q.card=8 := by omega
    exact_mod_cast Hn
  have hpart : (∑ f ∈ Q,A f)+(∑ f ∈ T,A f)=4*Real.pi :=
    actualDenseTriangle_area_partition hX hconn h4
  have hfloor (f : ActualDartOrbit (o:=o) hX) (hf : f∈Q) : (1.1:ℝ) ≤ A f := by
    have hl := (orbit_walk_length hX hconn f).trans (hlen f hf)
    have h := actualWholeWalk_area_rational_floor hX hconn (by omega : 5≤Fintype.card (ContactStarVertex X o))
      (actualDartOrbitRegion hX f) (by rw [hl]) (by rw [hl]; decide)
    rw [hl] at h
    exact (show (1.1:ℝ) ≤ actualFaceAreaFloor 4 by norm_num [actualFaceAreaFloor]).trans h
  by_cases hlarge : ∃ f∈Q,3*Real.pi < A f
  · obtain ⟨f,hf,hbig⟩ := hlarge
    have hQfloor := Finset.sum_le_sum (s := Q.erase f)
      (fun g hg => hfloor g (Finset.mem_of_mem_erase hg))
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hf,
      Nat.cast_sub (Finset.card_pos.mpr hQ), Nat.cast_one] at hQfloor
    have hTfloor := Finset.sum_le_sum (s := T) (f := fun _ => (0.55:ℝ)) (g := A) (by
      intro g hg
      have H := actualDenseTriangle_joint_original_corners hX hconn h4 g hg
      have hnonneg : 0 ≤ ∑ d : ActualStarDart X o, actualDenseTriangleCredit hX (g,d) :=
        Finset.sum_nonneg (fun d _ => actualDenseTriangle_credit_nonneg hX hconn h4 g hg d)
      change _ ≤ A g at H
      linarith only [H,hnonneg,actual_triangle_base_area_lower])
    simp only [Finset.sum_const, nsmul_eq_mul] at hTfloor
    have hsum := Finset.sum_erase_add (s:=Q) A hf
    linarith only [hpart,hsum,hTfloor,hQfloor,hbig,hcnt,Real.pi_lt_d20]
  · push_neg at hlarge
    have hsmall (f : ActualDartOrbit (o:=o) hX) (hf : f∈Q) : A f < Real.pi :=
      (quadrilateral_area_intervals hOuter hX hconn f (hlen f hf)).resolve_right
        (not_lt_of_ge (hlarge f hf))
    have hq := Finset.sum_lt_sum (s:=Q) (f:=A) (g:=fun _=>Real.pi)
      (fun f hf => (hsmall f hf).le) (by obtain ⟨f,hf⟩ := hQ; exact ⟨f,hf,hsmall f hf⟩)
    have ht := Finset.sum_le_sum (s:=T) (f:=A) (g:=fun _=>Real.pi/2)
      (fun f hf => short_triangle_orbit_area_upper hX hconn h4 f hf)
    simp only [Finset.sum_const, nsmul_eq_mul] at hq ht
    have H := congrArg (fun x : ℝ => x*(Real.pi/2)) hcnt
    try dsimp only at H
    nlinarith only [hpart,hq,ht,H]

theorem actual_six_eleven_short_impossible (hOuter : GeneralSphericalOuterIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 11) : False := by
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  apply actual_six_quadrilaterals_only_impossible hOuter hX hd hconn
  have H := actual_six_dense_face_census X hX o hd (by omega)
  dsimp only at H
  rcases H with h | h | h
  · rw [h.2]; simp
  · omega
  · omega

theorem actual_six_short_edges_le_ten (hOuter : GeneralSphericalOuterIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (hd : contactDeg X o = 6) :
    (contactShortGraph X o).edgeFinset.card ≤ 10 := by
  by_contra hend
  have hs := actual_six_dense_face_census X hX o hd (by omega)
  dsimp only at hs
  rcases hs with h | h | h
  · exact actual_six_eleven_short_impossible hOuter X hX o hd h.1
  · omega
  · omega

theorem actual_six_dense_nontriangular_faces (hOuter : GeneralSphericalOuterIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (hd : contactDeg X o = 6)
    (he : 9 ≤ (contactShortGraph X o).edgeFinset.card) :
    let e := (contactShortGraph X o).edgeFinset.card
    let f := actualNontriangularLengths (o:=o) hX
    (e = 10 ∧ f = [5]) ∨ (e = 9 ∧ (f = [4,5] ∨ f = [6])) := by
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  have hs := actual_six_dense_face_census X hX o hd he
  dsimp only at hs ⊢
  rcases hs with ⟨he,hq⟩ | ⟨he,hq | hp⟩ | ⟨he,hq | hm | hh⟩
  · exact False.elim (actual_six_eleven_short_impossible hOuter X hX o hd he)
  · exact False.elim (actual_six_quadrilaterals_only_impossible hOuter hX hd hconn (by rw [hq]; simp))
  · exact Or.inl ⟨he,hp⟩
  · exact False.elim (actual_six_quadrilaterals_only_impossible hOuter hX hd hconn (by rw [hq]; simp))
  · exact Or.inr ⟨he,Or.inl hm⟩
  · exact Or.inr ⟨he,Or.inr hh⟩

#print axioms actual_six_eleven_short_impossible
#print axioms actual_six_short_edges_le_ten
#print axioms actual_six_quadrilaterals_only_impossible
#print axioms actual_six_dense_nontriangular_faces
end
end Erdos1084.PaperBUniform
