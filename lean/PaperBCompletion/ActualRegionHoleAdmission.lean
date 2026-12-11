import PaperBCompletion.ActualRegionHoleAdmissionPath

/-! Actual per-component erosion and measured hole bound. Only the GENERAL
classical spherical inner-isoperimetric proposition remains external. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
noncomputable section

/-- Genuine region membership is derived for every angular neighbor. -/
theorem physical_region_free_subset_inner_erosion {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) :
    F.val ∩ contactFreeUnitDirections X o⊆
      sphericalInnerErosion (F.val ∩ actualRFree X o) paperBFaceEpsilon := by
  intro p hp
  refine ⟨⟨hp.1,physical_contact_free_subset_Rfree hp.2⟩,?_⟩
  intro q hq
  exact ⟨physical_region_neighborhood_mem F p hp.1 hp.2 q hq,
    physical_contact_free_neighborhood_Rfree p hp.2 q hq⟩

theorem actual_region_Rfree_measurable {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) : MeasurableSet (F.val ∩ actualRFree X o) :=
  (actualComplementaryFace_isOpen F).measurableSet.inter (actual_RFree_measurable X o)

/-- A single actual contact excludes the whole-sphere counterexample. -/
theorem actual_Rfree_proper_of_contact {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : solidAngle.real (actualRFree X o)<4*Real.pi := by
  have hg0 : 0<Real.sqrt (2/3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hgsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have hg1 : Real.sqrt (2/3 : ℝ)<1 := by nlinarith
  have hM : MeasurableSet (actualRCap u) :=
    (unitCap_isClosed (contactStarRay u) (Real.sqrt (2/3))).measurableSet
  have harea : solidAngle.real (actualRCap u)=2*Real.pi*(1-Real.sqrt (2/3)) :=
    unitCap_real_area _ (contactStarRay_norm u) _ hg0 hg1.le
  have hpos : 0<solidAngle.real (actualRCap u) := by
    rw [harea]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hg1)
  have H := measureReal_inter_add_sdiff (μ:=solidAngle) (s:=Set.univ) hM
    (measure_ne_top solidAngle Set.univ)
  simp only [Set.univ_inter,←Set.compl_eq_univ_diff] at H
  have hU : solidAngle.real Set.univ=4*Real.pi := by
    rw [Measure.real,solidAngle_univ,ENNReal.toReal_ofReal (by positivity)]
  rw [hU] at H
  have hsub : actualRFree X o⊆(actualRCap u)ᶜ := by
    intro p hp hu
    exact hp (Set.mem_iUnion.mpr ⟨u,hu⟩)
  have hle : solidAngle.real (actualRFree X o)≤solidAngle.real (actualRCap u)ᶜ :=
    measureReal_mono hsub
  linarith only [H,hpos,hle]

/-- Exact actual area bound in a genuine complementary component. The
proper-area condition is the legitimate general isoperimetric domain. -/
theorem actual_region_contact_hole_bound
    (hIso : GeneralSphericalInnerIsoperimetry) {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o)
    (hproper : solidAngle.real (F.val ∩ actualRFree X o)<4*Real.pi) :
    solidAngle.real (F.val ∩ contactFreeUnitDirections X o)≤
      holePhi paperBFaceEpsilon (solidAngle.real (F.val ∩ actualRFree X o)) := by
  have H := hIso (F.val ∩ actualRFree X o) (actual_region_Rfree_measurable F)
    ENNReal.toReal_nonneg hproper paperBFaceEpsilon
    paperBFaceEpsilon_bounds.1 paperBFaceEpsilon_bounds.2
  exact (measureReal_mono (physical_region_free_subset_inner_erosion F)).trans H

/-- No region-area premise is needed when any actual contact exists. -/
theorem actual_region_contact_hole_of_contact
    (hIso : GeneralSphericalInnerIsoperimetry) {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) (u : ContactStarVertex X o) :
    solidAngle.real (F.val ∩ contactFreeUnitDirections X o)≤
      holePhi paperBFaceEpsilon (solidAngle.real (F.val ∩ actualRFree X o)) := by
  exact actual_region_contact_hole_bound hIso F
    ((measureReal_mono Set.inter_subset_right).trans_lt (actual_Rfree_proper_of_contact u))

/-- A later independently derived region free-area cap can be consumed
without supplying any neighborhood or face-membership premise. -/
theorem actual_region_contact_hole_at_upper
    (hIso : GeneralSphericalInnerIsoperimetry) {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) (G : ℝ)
    (hfree : solidAngle.real (F.val ∩ actualRFree X o)≤G) (hG : 0≤G) (hG12 : G≤12) :
    solidAngle.real (F.val ∩ contactFreeUnitDirections X o)≤holePhi paperBFaceEpsilon G := by
  have hp : solidAngle.real (F.val ∩ actualRFree X o)<4*Real.pi :=
    (hfree.trans hG12).trans_lt paperBFaceHole_range.2
  exact (actual_region_contact_hole_bound hIso F hp).trans
    (actual_hole_le_at_upper _ G hfree hG hG12)

#print axioms physical_region_free_subset_inner_erosion
#print axioms actual_Rfree_proper_of_contact
#print axioms actual_region_contact_hole_bound
#print axioms actual_region_contact_hole_of_contact
#print axioms actual_region_contact_hole_at_upper
end
end Erdos1084.PaperBCompletion
