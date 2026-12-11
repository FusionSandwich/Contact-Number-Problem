import PaperBCompletion.ActualRegionHoleAdmission
import PaperBCompletion.ActualComplementaryFinite

/-! The actual finite measured area bank and physical hole-price sum.
No boundary-walk, Euler, numerical envelope or favorable local price is
assumed. The only external geometric input is GENERAL inner isoperimetry. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped BigOperators
noncomputable section

theorem actual_regions_real_area_sum {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) :
    letI := actualComplementaryFaceFintype (o:=o) hX
    (∑ F : ActualComplementaryFace X o, solidAngle.real F.val)=4*Real.pi := by
  letI := actualComplementaryFaceFintype (o:=o) hX
  have H := congrArg ENNReal.toReal (actualComplementaryFace_solidAngle_finite_sum (o:=o) hX)
  rw [ENNReal.toReal_sum (fun F _ => measure_ne_top solidAngle _),
    ENNReal.toReal_ofReal (by positivity)] at H
  exact H

theorem actual_contact_area_exact_region_sum {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) :
    letI := actualComplementaryFaceFintype (o:=o) hX
    actualContactArea X o=(158731/100000 : ℝ)^2*
      ∑ F : ActualComplementaryFace X o,
        solidAngle.real (F.val ∩ contactFreeUnitDirections X o) := by
  letI := actualComplementaryFaceFintype (o:=o) hX
  rw [actualComplementaryFace_contactFree_real_finite_sum hX]
  rfl

theorem actual_region_R_free_le_area {X : Finset Pt} {o : Pt}
    (F : ActualComplementaryFace X o) :
    solidAngle.real (F.val ∩ actualRFree X o)≤solidAngle.real F.val :=
  measureReal_mono Set.inter_subset_left

/-- Actual physical contact area is paid by the actual finite region holes.
One genuine original contact derives every proper-area domain condition. -/
theorem actual_contact_area_le_sum_actual_region_holes
    (hIso : GeneralSphericalInnerIsoperimetry) {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (u : ContactStarVertex X o) :
    letI := actualComplementaryFaceFintype (o:=o) hX
    actualContactArea X o≤(158731/100000 : ℝ)^2*
      ∑ F : ActualComplementaryFace X o,
        holePhi paperBFaceEpsilon (solidAngle.real (F.val ∩ actualRFree X o)) := by
  letI := actualComplementaryFaceFintype (o:=o) hX
  rw [actual_contact_area_exact_region_sum hX]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.sum_le_sum (fun F _ => actual_region_contact_hole_of_contact hIso F u)

#print axioms actual_regions_real_area_sum
#print axioms actual_contact_area_exact_region_sum
#print axioms actual_region_R_free_le_area
#print axioms actual_contact_area_le_sum_actual_region_holes
end
end Erdos1084.PaperBCompletion
