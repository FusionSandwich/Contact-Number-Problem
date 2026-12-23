import PaperBUniform.SixQuadPentagonWalks
import PaperBUniform.SixSingleQuadrilateralExclusion
import PaperBUniform.ShortDistortionChord
import PaperBCompletion.ActualWholeWalkDartLens
import PaperBCompletion.ActualRegionHoleAdmission
import PaperBCompletion.ActualSparseLocalPricesNumerics
import Mathlib.Analysis.Convex.Jensen

/-! Apply the recovered whole-walk formula to the two original dart
fibres. At radius R every listed side contributes half of its original
lens, with the loss linear in the distortion of that side. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open SixQuadPentagonCensusGrid SixQuadPentagonWalkGrid
open scoped BigOperators RealInnerProductSpace

noncomputable section

variable {X : Finset Pt} {o : Pt}

def walkShortDistortion {I : Type*} [Fintype I] (d : I → ActualStarDart X o) : ℝ :=
  ∑ i, ((1/2:ℝ)-⟪contactStarRay (d i).fst,contactStarRay (d i).snd⟫)

def orbitDartsAsRegionDarts (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)]
    (hconn : (contactShortGraph X o).Connected) (r : ActualDartOrbit (o:=o) hX) :
    ActualOrbitDart hX r ≃ ActualWholeWalkFaceDart hX (actualDartOrbitRegion hX r) := by
  let E := actualDartOrbitRegionEquiv hX hconn
  have hEquiv (d : ActualStarDart X o) :
      actualDartOrbitClass hX d = r ↔ actualDartOrbitRegion hX r = actualDartRightRegion hX d := by
    rw [←actualDartOrbitRegion_class]
    exact ⟨fun h => congrArg E h.symm,fun h => (E.injective h).symm⟩
  exact {
    toFun := fun d => ⟨d.val,(hEquiv d.val).mp d.property⟩
    invFun := fun d => ⟨d.val,(hEquiv d.val).mpr d.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl }

private theorem region_dart_sum {I : Type*} [Fintype I]
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (r : ActualDartOrbit (o:=o) hX) (e : I ≃ ActualOrbitDart hX r)
    (d : I → ActualStarDart X o) (hd : ∀ i, (e i).val = d i) (f : ActualStarDart X o → ℝ) :
    (∑ a : ActualWholeWalkFaceDart hX (actualDartOrbitRegion hX r), f a.val) = ∑ i, f (d i) := by
  let g := e.trans (orbitDartsAsRegionDarts hX hconn r)
  rw [←g.sum_comp (fun a => f a.val)]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (hd i))

/-- Original face area, four or five real side lenses, and their
joint distortion. This estimate also applies to any enumerated orbit. -/
theorem actual_orbit_Rfree_le_of_darts {I : Type*} [Fintype I]
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (r : ActualDartOrbit (o:=o) hX) (e : I ≃ ActualOrbitDart hX r)
    (d : I → ActualStarDart X o) (hd : ∀ i, (e i).val = d i) :
    let F := actualDartOrbitRegion hX r
    solidAngle.real (F.val ∩ actualRFree X o) ≤
      Real.sqrt (2/3)*solidAngle.real F.val-
        ((Fintype.card I:ℝ)-2)*Real.pi*(1-Real.sqrt (2/3))+
        ((Fintype.card I:ℝ)/2-3*walkShortDistortion d)*lensClosed (1/2) := by
  dsimp only
  let F := actualDartOrbitRegion hX r
  have hCount : actualDartOrbitLength hX r = Fintype.card I := (Fintype.card_congr e).symm
  have hIndex : (actualDartOrbitRegionEquiv hX hconn).symm F = r :=
    (actualDartOrbitRegionEquiv hX hconn).symm_apply_apply r
  have H := actualWholeWalk_Rfree_orbit_exact hX hconn F
  rw [hIndex,hCount,actualWholeWalk_side_income_eq_dart_lenses,
    region_dart_sum hX hconn r e d hd (fun x => lensClosed ⟪contactStarRay x.toProd.1,contactStarRay x.toProd.2⟫/2)] at H
  let z (i : I) := ⟪contactStarRay (d i).fst,contactStarRay (d i).snd⟫
  have hSide (i : I) : lensClosed (z i)/2 ≤ ((1/2:ℝ)-3*(1/2-z i))*lensClosed (1/2) := by
    have ha : (1/3:ℝ) ≤ z i := (d i).adj.2.le
    have hb : z i ≤ (1/2:ℝ) := contactStarRay_inner_le_half hX _ _ (d i).adj.ne
    linarith only [lensClosed_dot_chord (z i) ha hb]
  have hSum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hSide i)
  rw [←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at hSum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hSum
  have hLens :
      (∑ i, lensClosed (z i)/2) ≤
        ((Fintype.card I:ℝ)/2-3*walkShortDistortion d)*lensClosed (1/2) := by
    simpa only [walkShortDistortion,z,div_eq_mul_inv,one_mul] using hSum
  exact H.le.trans (add_le_add_right hLens _)

/-- The five-sided face and the three triangles together exclude the
large-area branch of the quadrilateral. -/
theorem actual_quad_pentagon_quad_small (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) (hd : contactDeg X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5])
    (q p : ActualDartOrbit (o:=o) hX) (hq : actualDartOrbitLength hX q = 4)
    (hp : actualDartOrbitLength hX p = 5) :
    solidAngle.real (actualDartOrbitRegion hX q).val < Real.pi := by
  have hc : Fintype.card (ContactStarVertex X o) = 6 := (contactStarVertex_card X o).trans hd
  letI : Nontrivial (ContactStarVertex X o) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn := actual_dense_short_graph_connected hX (o:=o) (by omega) (by omega) (by omega)
  have hFour : 4 ≤ Fintype.card (ContactStarVertex X o) := by omega
  have hqp : q ≠ p := by intro h; rw [h,hp] at hq; omega
  let F := actualDartOrbitRegion hX p
  have hLen := actualWholeWalkLength_eq_orbitLength hX hconn F
  rw [show (actualDartOrbitRegionEquiv hX hconn).symm F = p from
    (actualDartOrbitRegionEquiv hX hconn).symm_apply_apply p,hp] at hLen
  have hPent := actualWholeWalk_long_area_rational_floor hX hconn F (by omega) (by omega)
  rw [hLen] at hPent
  have hT := actualDenseTriangle_count_identity_list hX hconn hFour
  rw [hShape,hc] at hT
  norm_num at hT
  have hCount : (actualDenseTriangleOrbits (o:=o) hX).card = 3 := by omega
  have hBudget := actualDenseTriangle_shared_actual_budget hX hconn hFour
  rw [hCount] at hBudget
  push_cast at hBudget
  have hGood : 0 ≤ ((actualDenseTriangleGoodVertices (o:=o) hX).card:ℝ)*cornerPayment wheelLossEta :=
    mul_nonneg (Nat.cast_nonneg _) (cornerPayment_nonneg _ actualDenseTriangle_eta_domain)
  have hSub : {q,p} ⊆ actualNontriangularOrbits (o:=o) hX := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hq]; decide⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hp]; decide⟩
  have hSum := Finset.sum_le_sum_of_subset_of_nonneg hSub
    (f := fun r => solidAngle.real (actualDartOrbitRegion hX r).val)
    (fun _ _ _ => ENNReal.toReal_nonneg)
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hqp),Finset.sum_singleton] at hSum
  have hπ := Real.pi_lt_d20
  have hTriangle := actual_triangle_base_area_lower
  change (actualFaceAreaFloor 5) ≤ solidAngle.real (actualDartOrbitRegion hX p).val at hPent
  norm_num [actualFaceAreaFloor] at hPent
  have hSmall := quadrilateral_area_intervals hOuter hX hconn q hq
  unfold actualDenseTriangleFaceArea at hSmall
  rcases hSmall with h | h
  · exact h
  · exfalso
    nlinarith only [h,hPent,hSum,hBudget,hGood,hπ,hTriangle]

def quadPerimeterBound (W : ℝ) : ℝ := 4*Real.arccos (1/2-W/4)

def smallSphericalAreaBound (P : ℝ) : ℝ := 2*Real.pi-Real.sqrt (4*Real.pi^2-P^2)

def quadRFreeUpper (W : ℝ) : ℝ :=
  Real.sqrt (2/3)*smallSphericalAreaBound (quadPerimeterBound W)-
    2*Real.pi*(1-Real.sqrt (2/3))+(2-3*W)*lensClosed (1/2)

/-- Jensen on the four original angles gives the distortion-dependent
perimeter bound used in the quadrilateral price. -/
theorem actual_quad_walk_perimeter_le (hX : UnitSeparated X)
    [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (q : ActualDartOrbit (o:=o) hX) (e : Fin 4 ≃ ActualOrbitDart hX q)
    (d : Fin 4 → ActualStarDart X o) (hd : ∀ i, (e i).val = d i) :
    actualWholeWalkPerimeter hX (actualDartOrbitRegion hX q) ≤
      quadPerimeterBound (walkShortDistortion d) := by
  let z (i : Fin 4) := ⟪contactStarRay (d i).fst,contactStarRay (d i).snd⟫
  let a (i : Fin 4) := Real.arccos (z i)
  let A : ℝ := ∑ i, a i
  have hZ (i : Fin 4) : 0 ≤ z i ∧ z i ≤ 1 :=
    ⟨(by norm_num : (0:ℝ) ≤ 1/3).trans (d i).adj.2.le,
      (contactStarRay_inner_le_half hX _ _ (d i).adj.ne).trans (by norm_num)⟩
  have hA (i : Fin 4) : 0 ≤ a i ∧ a i ≤ Real.pi/2 :=
    ⟨Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr (hZ i).1⟩
  have hDom (i : Fin 4) : a i ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨(by linarith only [Real.pi_pos] : -(Real.pi/2) ≤ 0).trans (hA i).1,(hA i).2⟩
  have hCos (i : Fin 4) : Real.cos (a i) = z i :=
    Real.cos_arccos (by linarith only [(hZ i).1]) (hZ i).2
  have hWeights : (∑ _i : Fin 4,(1/4:ℝ)) = 1 := by
    norm_num [Finset.sum_const,nsmul_eq_mul]
  have hJ := strictConcaveOn_cos_Icc.concaveOn.le_map_sum
    (t := (Finset.univ : Finset (Fin 4))) (w := fun _ => (1/4:ℝ)) (p := a)
    (fun _ _ => by norm_num) hWeights (fun i _ => hDom i)
  simp only [smul_eq_mul,hCos,←Finset.mul_sum] at hJ
  have hAvg : (1/4:ℝ)*(∑ i, z i) = 1/2-walkShortDistortion d/4 := by
    unfold walkShortDistortion
    rw [Finset.sum_sub_distrib]
    change (1/4:ℝ)*_ = 1/2-((∑ _i : Fin 4,(1/2:ℝ))-(∑ i, z i))/4
    norm_num [Finset.sum_const,nsmul_eq_mul] <;> ring
  rw [hAvg] at hJ
  have hA₀ : 0 ≤ A := Finset.sum_nonneg (fun i _ => (hA i).1)
  have hA₁ : A ≤ 2*Real.pi := by
    unfold A
    calc
      _ ≤ ∑ _i : Fin 4,Real.pi/2 := Finset.sum_le_sum (fun i _ => (hA i).2)
      _ = _ := by norm_num [Finset.sum_const,nsmul_eq_mul] <;> ring
  have hP := Real.arccos_le_arccos hJ
  change Real.arccos (Real.cos ((1/4)*A)) ≤ Real.arccos (1/2-walkShortDistortion d/4) at hP
  rw [Real.arccos_cos (by linarith only [hA₀]) (by linarith only [hA₁,Real.pi_pos])] at hP
  unfold actualWholeWalkPerimeter quadPerimeterBound
  rw [region_dart_sum hX hconn q e d hd (fun x => Real.arccos ⟪contactStarRay x.toProd.1,contactStarRay x.toProd.2⟫)]
  change A ≤ _
  linarith only [hP]

/-- Radius-R exposure in the actual quadrilateral, with the perimeter
constraint and side-distortion loss already substituted. -/
theorem actual_quad_Rfree_perimeter_bound (hOuter : GeneralSphericalOuterIsoperimetry)
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (q : ActualDartOrbit (o:=o) hX) (e : Fin 4 ≃ ActualOrbitDart hX q)
    (d : Fin 4 → ActualStarDart X o) (hd : ∀ i, (e i).val = d i)
    (hSmall : solidAngle.real (actualDartOrbitRegion hX q).val < Real.pi) :
    solidAngle.real ((actualDartOrbitRegion hX q).val ∩ actualRFree X o) ≤
      quadRFreeUpper (walkShortDistortion d) := by
  let F := actualDartOrbitRegion hX q
  let A := solidAngle.real F.val
  let P := quadPerimeterBound (walkShortDistortion d)
  have hP : Real.sqrt (A*(4*Real.pi-A)) ≤ P :=
    (actual_whole_walk_perimeter_isoperimetry hOuter hX hconn F).trans
      (actual_quad_walk_perimeter_le hX hconn q e d hd)
  have hA₀ : 0 ≤ A := (actual_region_spherical_area_bounds F).1
  have hA₁ : A ≤ 4*Real.pi := (actual_region_spherical_area_bounds F).2
  have hRad : 0 ≤ A*(4*Real.pi-A) := mul_nonneg hA₀ (sub_nonneg.mpr hA₁)
  have hP₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hP 2
  rw [Real.sq_sqrt hRad] at hP₂
  have hArea : A ≤ smallSphericalAreaBound P := by
    have hSq : 4*Real.pi^2-P^2 ≤ (2*Real.pi-A)^2 := by nlinarith only [hP₂]
    have H := Real.sqrt_le_sqrt hSq
    have hPos : 0 ≤ 2*Real.pi-A := by
      have ha : A < Real.pi := hSmall
      linarith only [ha,Real.pi_pos]
    rw [Real.sqrt_sq hPos] at H
    unfold smallSphericalAreaBound
    linarith only [H]
  have H := actual_orbit_Rfree_le_of_darts hX hconn q e d hd
  simp only [Fintype.card_fin,Nat.cast_ofNat] at H
  have hScaled := mul_le_mul_of_nonneg_left hArea (Real.sqrt_nonneg (2/3:ℝ))
  change solidAngle.real (F.val ∩ actualRFree X o) ≤
    Real.sqrt (2/3)*smallSphericalAreaBound P-2*Real.pi*(1-Real.sqrt (2/3))+
      (2-3*walkShortDistortion d)*lensClosed (1/2)
  linarith only [H,hScaled]

/-- The older per-component erosion theorem transfers the computed
radius-R upper bound to this same physical quadrilateral. -/
theorem actual_quad_physical_exposure_bound
    (hOuter : GeneralSphericalOuterIsoperimetry) (hInner : GeneralSphericalInnerIsoperimetry)
    (hX : UnitSeparated X) [Nontrivial (ContactStarVertex X o)] (hconn : (contactShortGraph X o).Connected)
    (q : ActualDartOrbit (o:=o) hX) (e : Fin 4 ≃ ActualOrbitDart hX q)
    (d : Fin 4 → ActualStarDart X o) (hd : ∀ i, (e i).val = d i)
    (hSmall : solidAngle.real (actualDartOrbitRegion hX q).val < Real.pi) :
    solidAngle.real ((actualDartOrbitRegion hX q).val ∩ contactFreeUnitDirections X o) ≤
      holePhi paperBFaceEpsilon (quadRFreeUpper (walkShortDistortion d)) := by
  let W := walkShortDistortion d
  let G := quadRFreeUpper W
  have hR := actual_quad_Rfree_perimeter_bound hOuter hX hconn q e d hd hSmall
  have hG₀ : 0 ≤ G := ENNReal.toReal_nonneg.trans hR
  have hG₁ : G ≤ 12 := by
    have hW : 0 ≤ W := by
      unfold W walkShortDistortion
      exact Finset.sum_nonneg (fun i _ => sub_nonneg.mpr
        (contactStarRay_inner_le_half hX _ _ (d i).adj.ne))
    have hU : smallSphericalAreaBound (quadPerimeterBound W) ≤ 2*Real.pi := by
      unfold smallSphericalAreaBound
      exact sub_le_self _ (Real.sqrt_nonneg _)
    let g : ℝ := Real.sqrt (2/3)
    have hg : 0 ≤ g := Real.sqrt_nonneg _
    have hg₁ : g ≤ 1 := by
      have H := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/3)
      change g^2 = 2/3 at H
      nlinarith only [H,hg]
    have hArea := (mul_le_mul_of_nonneg_left hU hg).trans
      (show g*(2*Real.pi) ≤ 2*Real.pi by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hg₁ (by positivity : 0 ≤ 2*Real.pi))
    have hC := mul_nonneg (by positivity : 0 ≤ 2*Real.pi) (sub_nonneg.mpr hg₁)
    have hLens : (2-3*W)*lensClosed (1/2) ≤ 2*lensClosed (1/2) :=
      mul_le_mul_of_nonneg_right (by linarith only [hW]) (lensClosed_nonneg (1/2) (by norm_num) le_rfl)
    change g*smallSphericalAreaBound (quadPerimeterBound W)-2*Real.pi*(1-g)+
      (2-3*W)*lensClosed (1/2) ≤ 12
    linarith only [hArea,hC,hLens,sparse_contact_lens_upper,Real.pi_lt_d20]
  exact actual_region_contact_hole_at_upper hInner (actualDartOrbitRegion hX q) G hR hG₀ hG₁

#print axioms actual_orbit_Rfree_le_of_darts
#print axioms actual_quad_pentagon_quad_small
#print axioms actual_quad_walk_perimeter_le
#print axioms actual_quad_Rfree_perimeter_bound
#print axioms actual_quad_physical_exposure_bound

end
end Erdos1084.PaperBUniform
