import PaperBCompletion.ActualRegionLensAccounting
import PaperBCompletion.ActualRegionCapSectors
import PaperBCompletion.ActualFiniteHoleAccounting

/-! A derived geometric free-area envelope for EVERY genuine original
region. Every original contact gap and both sides of every original short
edge are retained. No face/Euler/Gauss--Bonnet/numerical price premise. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators
noncomputable section

def actualRegionCornerAngleSum {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : ℝ :=
  ∑ k : ActualRCapIndex X o,
    ∑ i : DartAngleIndex (actualRCapEnumeration X o k),
      (dartCyclicSectorEnd (actualRCapEnumeration X o k) i-
        dartAngleIndexValue (actualRCapEnumeration X o k) i)*
      (if actualCyclicSectorRegion hX (actualRCapEnumeration X o k) i=F then (1:ℝ) else 0)

def actualRegionGeometricEnvelope {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : ℝ :=
  solidAngle.real F.val-(1-Real.sqrt (2/3))*actualRegionCornerAngleSum hX F+
    actualRegionRShortSideIncome hX F

theorem actual_region_R_cap_sum_lower {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    (1-Real.sqrt (2/3))*actualRegionCornerAngleSum hX F≤
      ∑ k : ActualRCapIndex X o,
        solidAngle.real (F.val∩actualRCap (actualRCapEnumeration X o k)) := by
  unfold actualRegionCornerAngleSum
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _=>actual_region_R_cap_sector_lower_bound hX
    (actualRCapEnumeration X o k) F)

theorem actual_region_R_free_le_geometric_envelope {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val∩actualRFree X o)≤actualRegionGeometricEnvelope hX F := by
  have H := actual_region_R_cap_sum_lower hX F
  rw [actual_region_R_free_side_identity hX F]
  unfold actualRegionGeometricEnvelope
  linarith only [H]

theorem actual_Rfree_le_twelve_of_contact {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) : solidAngle.real (actualRFree X o)≤12 := by
  have hM : MeasurableSet (actualRCap u) := (unitCap_isClosed _ _).measurableSet
  have H := measureReal_inter_add_sdiff (μ:=solidAngle) (s:=Set.univ) hM
    (measure_ne_top solidAngle Set.univ)
  simp only [Set.univ_inter,←Set.compl_eq_univ_diff] at H
  have hU : solidAngle.real Set.univ=4*Real.pi := by
    rw [Measure.real,solidAngle_univ,ENNReal.toReal_ofReal (by positivity)]
  rw [hU,actual_R_cap_real_area] at H
  have hsub : actualRFree X o⊆(actualRCap u)ᶜ := by
    intro p hp hu
    exact hp (Set.mem_iUnion.mpr ⟨u,hu⟩)
  have hle : solidAngle.real (actualRFree X o)≤solidAngle.real (actualRCap u)ᶜ :=
    measureReal_mono hsub
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have hn := Real.sqrt_nonneg (2/3:ℝ)
  have hg : Real.sqrt (2/3:ℝ)≤5/6 := by nlinarith only [hsq,hn]
  have hprod := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hg)
  have hp := Real.pi_lt_d20
  nlinarith only [H,hle,hprod,hp]

def actualRegionClippedEnvelope {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (F : ActualComplementaryFace X o) : ℝ := min 12 (actualRegionGeometricEnvelope hX F)

theorem actual_region_clipped_envelope_bounds {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) (u : ContactStarVertex X o) :
    solidAngle.real (F.val∩actualRFree X o)≤actualRegionClippedEnvelope hX F ∧
      0≤actualRegionClippedEnvelope hX F ∧ actualRegionClippedEnvelope hX F≤12 := by
  have H : solidAngle.real (F.val∩actualRFree X o)≤actualRegionClippedEnvelope hX F :=
    le_min ((measureReal_mono Set.inter_subset_right).trans (actual_Rfree_le_twelve_of_contact u))
      (actual_region_R_free_le_geometric_envelope hX F)
  exact ⟨H,ENNReal.toReal_nonneg.trans H,min_le_left _ _⟩

theorem actual_region_contact_hole_at_geometric_envelope
    (hIso : GeneralSphericalInnerIsoperimetry) {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (F : ActualComplementaryFace X o) (u : ContactStarVertex X o) :
    solidAngle.real (F.val∩contactFreeUnitDirections X o)≤
      holePhi paperBFaceEpsilon (actualRegionClippedEnvelope hX F) := by
  obtain ⟨hfree,hzero,htwelve⟩ := actual_region_clipped_envelope_bounds hX F u
  exact actual_region_contact_hole_at_upper hIso F _ hfree hzero htwelve

/-- Physical measured area is paid by the DERIVED actual regional envelopes.
There is exactly one physical r² factor, outside the complete original sum. -/
theorem actual_contact_area_le_sum_geometric_envelopes
    (hIso : GeneralSphericalInnerIsoperimetry) {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    letI := actualComplementaryFaceFintype (o:=o) hX
    actualContactArea X o≤(158731/100000:ℝ)^2*
      ∑ F : ActualComplementaryFace X o,holePhi paperBFaceEpsilon (actualRegionClippedEnvelope hX F) := by
  letI := actualComplementaryFaceFintype (o:=o) hX
  rw [actual_contact_area_exact_region_sum hX]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.sum_le_sum (fun F _=>actual_region_contact_hole_at_geometric_envelope hIso hX F u)

#print axioms actual_region_R_free_le_geometric_envelope
#print axioms actual_Rfree_le_twelve_of_contact
#print axioms actual_region_clipped_envelope_bounds
#print axioms actual_region_contact_hole_at_geometric_envelope
#print axioms actual_contact_area_le_sum_geometric_envelopes
end
end Erdos1084.PaperBCompletion
