import PaperBCompletion.ActualLensHalfMeasureGeometry

/-! Each actual closed equal-R lens half has exactly half its actual area.
No face assignment, half-area formula or integration premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace

theorem actualRLensHalf_measure_eq (u v n : Pt)
    (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0) :
    solidAngle (actualRLensHalfPos u v n)=solidAngle (actualRLensHalfNeg u v n) := by
  have H := solidAngle_isometry_preimage (lensPlaneReflection n) (actualRLensHalfNeg u v n)
    (actualRLensHalfNeg_measurable u v n)
  rwa [actualRLensHalf_reflection_preimage u v n hnu hnv] at H

theorem actualRLensHalf_real_sum (u v n : Pt) (hn : n≠0) :
    solidAngle.real (unitLens u v (Real.sqrt (2/3)))=
      solidAngle.real (actualRLensHalfPos u v n)+solidAngle.real (actualRLensHalfNeg u v n) := by
  have H := measure_union_add_inter (μ:=solidAngle) (actualRLensHalfPos u v n)
    (actualRLensHalfNeg_measurable u v n)
  rw [actualRLensHalf_union,actualRLensHalf_seam_null u v n hn,add_zero] at H
  have h := congrArg ENNReal.toReal H
  rw [ENNReal.toReal_add (measure_ne_top solidAngle _) (measure_ne_top solidAngle _)] at h
  exact h

/-- Reflection and the null actual seam split the true lens, for every
pair fixed by the supporting-plane reflection. -/
theorem actualRLensHalf_real_area_half (u v n : Pt) (hn : n≠0)
    (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0) :
    solidAngle.real (actualRLensHalfPos u v n)=
      solidAngle.real (unitLens u v (Real.sqrt (2/3)))/2 ∧
    solidAngle.real (actualRLensHalfNeg u v n)=
      solidAngle.real (unitLens u v (Real.sqrt (2/3)))/2 := by
  have H := actualRLensHalf_real_sum u v n hn
  have he := congrArg ENNReal.toReal (actualRLensHalf_measure_eq u v n hnu hnv)
  change solidAngle.real (actualRLensHalfPos u v n)=solidAngle.real (actualRLensHalfNeg u v n) at he
  constructor <;> linarith only [H,he]

/-- Exact half of the already proved FULL actual equal-R lens formula,
including the tangent endpoint dot=1/3. -/
theorem actual_R_lens_half_real_area (u v n : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hb : (1/3 : ℝ)≤⟪u,v⟫) (hb1 : ⟪u,v⟫≤1/2) (hn : n≠0)
    (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0) :
    solidAngle.real (actualRLensHalfPos u v n)=lensClosed ⟪u,v⟫/2 ∧
      solidAngle.real (actualRLensHalfNeg u v n)=lensClosed ⟪u,v⟫/2 := by
  have H := actualRLensHalf_real_area_half u v n hn hnu hnv
  rwa [actual_pair_lens_real_area u v hu hv hb hb1] at H

/-- Both closed tangent halves are actually angular-null; the seam stays
in both sets and is removed only through its proved null measure. -/
theorem actual_R_lens_half_tangent_null (u v n : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hb : ⟪u,v⟫=(1/3 : ℝ)) (hn : n≠0)
    (hnu : ⟪n,u⟫=0) (hnv : ⟪n,v⟫=0) :
    solidAngle (actualRLensHalfPos u v n)=0 ∧ solidAngle (actualRLensHalfNeg u v n)=0 := by
  have H := actual_R_lens_half_real_area u v n hu hv (by rw [hb]) (by rw [hb];norm_num) hn hnu hnv
  rw [hb,lensClosed_tangent,zero_div] at H
  constructor
  · exact ((ENNReal.toReal_eq_zero_iff _).mp H.1).resolve_right (measure_ne_top solidAngle _)
  · exact ((ENNReal.toReal_eq_zero_iff _).mp H.2).resolve_right (measure_ne_top solidAngle _)

#print axioms actualRLensHalf_measure_eq
#print axioms actualRLensHalf_real_sum
#print axioms actualRLensHalf_real_area_half
#print axioms actual_R_lens_half_real_area
#print axioms actual_R_lens_half_tangent_null
end Erdos1084.PaperBCompletion
