import PaperBCompletion.ActualRegionHoleAdmissionTrace

/-! A constructed normalized line path keeps every epsilon-neighbor in the
same genuine complementary component. No angular-neighborhood admission. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem region_near_inner_gt (p q : UnitDirections)
    (hnear : InnerProductGeometry.angle (p:Pt) (q:Pt)<paperBFaceEpsilon) :
    Real.cos paperBFaceEpsilon<⟪(p:Pt),(q:Pt)⟫ := by
  rw [←unit_angle_cos _ _ (direction_norm p) (direction_norm q)]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
    (by linarith [paperBFaceEpsilon_bounds.2,Real.pi_pos]) hnear

theorem region_near_inner_third (p q : UnitDirections)
    (hnear : InnerProductGeometry.angle (p:Pt) (q:Pt)<paperBFaceEpsilon) :
    (1/3 : ℝ)≤⟪(p:Pt),(q:Pt)⟫ := by
  have H := region_near_inner_gt p q hnear
  have hc := paperBFaceEpsilon_trig.1
  linarith only [H,hc]

theorem region_near_path_stays_near (p q : UnitDirections)
    (hnear : InnerProductGeometry.angle (p:Pt) (q:Pt)<paperBFaceEpsilon)
    (t : ComplementaryArcInterval) :
    InnerProductGeometry.angle (p:Pt)
      (complementarySphereArcPoint (p:Pt) (q:Pt) (direction_norm p) (direction_norm q)
        (region_near_inner_third p q hnear) t : Pt)<paperBFaceEpsilon := by
  let v := complementaryArcVector (p:Pt) (q:Pt) t
  have hnpos : 0<‖v‖ := complementaryArcVector_norm_pos _ _ (direction_norm p)
    (direction_norm q) (region_near_inner_third p q hnear) t
  have hnorm : ‖v‖≤1 := by
    have H := norm_add_le ((1-(t:ℝ)) • (p:Pt)) ((t:ℝ) • (q:Pt))
    change ‖v‖≤_ at H
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1,
      direction_norm p,direction_norm q] at H
    linarith only [H]
  have hpp : ⟪(p:Pt),(p:Pt)⟫=(1:ℝ) := by
    rw [real_inner_self_eq_norm_sq,direction_norm];norm_num
  have hpq1 : ⟪(p:Pt),(q:Pt)⟫≤1 := by
    simpa only [direction_norm,one_mul] using real_inner_le_norm (p:Pt) (q:Pt)
  have hnum : ⟪(p:Pt),(q:Pt)⟫≤⟪(p:Pt),v⟫ := by
    change _≤⟪(p:Pt),(1-(t:ℝ)) • (p:Pt)+(t:ℝ) • (q:Pt)⟫
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,hpp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hpq1)]
  have hnum0 : 0≤⟪(p:Pt),v⟫ := (by norm_num : (0:ℝ)≤1/3).trans
    ((region_near_inner_third p q hnear).trans hnum)
  have hdiv : ⟪(p:Pt),v⟫≤⟪(p:Pt),v⟫/‖v‖ := by
    apply (le_div_iff₀ hnpos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hnorm hnum0
  let z := complementarySphereArcPoint (p:Pt) (q:Pt) (direction_norm p) (direction_norm q)
    (region_near_inner_third p q hnear) t
  have hdot : Real.cos paperBFaceEpsilon<⟪(p:Pt),(z:Pt)⟫ := by
    change _<⟪(p:Pt),rayPoint v⟫
    rw [rayPoint_inner]
    exact (region_near_inner_gt p q hnear).trans_le (hnum.trans hdiv)
  have hz1 : ⟪(p:Pt),(z:Pt)⟫≤1 := by
    simpa only [direction_norm,one_mul] using real_inner_le_norm (p:Pt) (z:Pt)
  have H := Real.arccos_lt_arccos (Real.neg_one_le_cos paperBFaceEpsilon) hdot hz1
  rw [Real.arccos_cos paperBFaceEpsilon_bounds.1
    (by linarith [paperBFaceEpsilon_bounds.2,Real.pi_pos])] at H
  change InnerProductGeometry.angle (p:Pt) (z:Pt)<paperBFaceEpsilon
  rw [InnerProductGeometry.angle,direction_norm,direction_norm,one_mul,div_one]
  exact H

/-- Membership in the original actual region is derived along the full path. -/
theorem physical_region_neighborhood_mem {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) (p : UnitDirections)
    (hpF : p∈F.val) (hp : p∈contactFreeUnitDirections X o)
    (q : UnitDirections)
    (hnear : InnerProductGeometry.angle (p:Pt) (q:Pt)<paperBFaceEpsilon) : q∈F.val := by
  let f := complementarySphereArcPoint (p:Pt) (q:Pt) (direction_norm p) (direction_norm q)
    (region_near_inner_third p q hnear)
  have hc : Continuous f :=
    (complementaryArcPoint_continuous _ _ (direction_norm p) (direction_norm q)
      (region_near_inner_third p q hnear)).subtype_mk _
  have hpR : p∈Set.range f := by
    refine ⟨⟨0,by norm_num⟩,?_⟩
    apply Subtype.ext
    exact complementaryArcPoint_zero _ _ (direction_norm p)
  have hqR : q∈Set.range f := by
    refine ⟨⟨1,by norm_num⟩,?_⟩
    apply Subtype.ext
    exact complementaryArcPoint_one _ _ (direction_norm q)
  have hsub : Set.range f⊆actualComplement X o := by
    rintro z ⟨t,rfl⟩
    apply actual_Rfree_subset_complement X o
    exact physical_contact_free_neighborhood_Rfree p hp (f t)
      (region_near_path_stays_near p q hnear t)
  letI : PreconnectedSpace ComplementaryArcInterval :=
    isPreconnected_iff_preconnectedSpace.mp (convex_Icc (0:ℝ) 1).isPreconnected
  have H := (isPreconnected_range hc).subset_connectedComponentIn hpR hsub hqR
  rw [actualComplementaryFace_eq_region F hpF]
  exact H

#print axioms region_near_inner_third
#print axioms region_near_path_stays_near
#print axioms physical_region_neighborhood_mem
end
end Erdos1084.PaperBCompletion
