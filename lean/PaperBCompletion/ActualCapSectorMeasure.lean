import PaperBCompletion.ActualCapSectorMeasureCone
import PaperBCompletion.SphericalTriangleMeasureIsometry
import PaperBCompletion.OrientedTangentFrame

/-! Actual sectors in an explicitly determinant-positive tangent frame. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory Classical
open scoped RealInnerProductSpace

noncomputable def actualCapSector (u : Pt) (c theta : ℝ) : Set UnitDirections :=
  triangleSphereMap (orientedTangentFrame u).symm ⁻¹' capSectorUnit c theta

theorem actualCapSector_mem_iff (u : Pt) (hu : ‖u‖=1) (c theta : ℝ) (p : UnitDirections) :
    p∈actualCapSector u c theta ↔ c≤⟪(p:Pt),u⟫ ∧
      capSectorSpatialArg ((orientedTangentFrame u).symm (p:Pt))∈Icc (-theta/2) (theta/2) := by
  have H := (orientedTangentFrame u).inner_map_map
    ((orientedTangentFrame u).symm (p:Pt)) (EuclideanSpace.single 0 1)
  rw [(orientedTangentFrame u).apply_symm_apply,orientedTangentFrame_axis u hu] at H
  change (c≤⟪(orientedTangentFrame u).symm (p:Pt),EuclideanSpace.single 0 1⟫ ∧ _)↔_
  rw [←H]
  rfl

theorem actualCapSector_full (u : Pt) (hu : ‖u‖=1) (c : ℝ) :
    actualCapSector u c (2*Real.pi)=unitCap u c := by
  ext p
  rw [actualCapSector_mem_iff u hu c (2*Real.pi) p]
  constructor
  · exact fun hp=>hp.1
  · intro hp
    refine ⟨hp,?_⟩
    have H := Complex.arg_mem_Ioc (⟨((orientedTangentFrame u).symm (p:Pt)) 1,
      ((orientedTangentFrame u).symm (p:Pt)) 2⟩ : ℂ)
    change -(2*Real.pi)/2≤Complex.arg _ ∧ Complex.arg _≤(2*Real.pi)/2
    constructor <;> linarith [H.1,H.2]

theorem actualCapSector_oriented (u : Pt) :
    LinearMap.det (orientedTangentFrame u).toLinearMap=1 := orientedTangentFrame_det u

theorem actualCapSector_real_area (u : Pt) (_hu : ‖u‖=1)
    (c : ℝ) (hc : 0<c) (hc1 : c≤1) (theta : ℝ) (ht0 : 0≤theta) (ht2 : theta≤2*Real.pi) :
    solidAngle.real (actualCapSector u c theta)=(1-c)*theta := by
  change (solidAngle (triangleSphereMap (orientedTangentFrame u).symm ⁻¹'
    capSectorUnit c theta)).toReal=_
  rw [solidAngle_isometry_preimage _ _ (capSectorUnit_measurable c theta)]
  exact capSectorUnit_real_area c hc hc1 theta ht0 ht2

/-- The actual R-cap corner-sector term, including zero and full turns. -/
theorem actual_R_cap_sector_real_area (u : Pt) (hu : ‖u‖=1)
    (theta : ℝ) (ht0 : 0≤theta) (ht2 : theta≤2*Real.pi) :
    solidAngle.real (actualCapSector u (Real.sqrt (2/3)) theta)=
      (1-Real.sqrt (2/3))*theta := by
  apply actualCapSector_real_area u hu (Real.sqrt (2/3)) (Real.sqrt_pos.mpr (by norm_num))
  · have H := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
    have H0 := Real.sqrt_nonneg (2/3 : ℝ)
    nlinarith
  · exact ht0
  · exact ht2

/-- The zero-angle sector, including its axis/meridian, is actually null. -/
theorem actualCapSector_zero_null (u : Pt) (hu : ‖u‖=1)
    (c : ℝ) (hc : 0<c) (hc1 : c≤1) :
    solidAngle (actualCapSector u c 0)=0 := by
  have H := actualCapSector_real_area u hu c hc hc1 0 (by norm_num) (by positivity)
  rw [mul_zero] at H
  exact ((ENNReal.toReal_eq_zero_iff _).mp H).resolve_right (measure_ne_top solidAngle _)

/-- The complete oriented-frame meridian is an actual null equator. -/
theorem actualCapSector_meridian_null (u : Pt) :
    solidAngle {p : UnitDirections | ((orientedTangentFrame u).symm (p:Pt)) 2=0}=0 := by
  have he : {p : UnitDirections | ((orientedTangentFrame u).symm (p:Pt)) 2=0}=
      triangleSphereMap (orientedTangentFrame u).symm ⁻¹'
        triangleEquator (EuclideanSpace.single 2 1) := by
    ext p
    simp [triangleEquator,triangleSphereMap,EuclideanSpace.inner_single_right]
  rw [he,solidAngle_isometry_preimage _ _ (triangleEquator_isClosed _).measurableSet]
  apply solidAngle_equator_zero
  intro h
  have H := congrArg (fun p:Pt=>p 2) h
  norm_num [PiLp.single_apply] at H

theorem actualCapSector_axis_null (u : Pt) :
    solidAngle {p : UnitDirections | ((orientedTangentFrame u).symm (p:Pt)) 1=0 ∧
      ((orientedTangentFrame u).symm (p:Pt)) 2=0}=0 :=
  measure_mono_null (fun _p hp=>hp.2) (actualCapSector_meridian_null u)

theorem actualCapSector_slit_null (u : Pt) :
    solidAngle {p : UnitDirections |
      capSectorSpatialArg ((orientedTangentFrame u).symm (p:Pt))=Real.pi}=0 := by
  apply measure_mono_null (t:={p : UnitDirections |
    ((orientedTangentFrame u).symm (p:Pt)) 2=0}) _ (actualCapSector_meridian_null u)
  intro p hp
  let z : ℂ := ⟨((orientedTangentFrame u).symm (p:Pt)) 1,
    ((orientedTangentFrame u).symm (p:Pt)) 2⟩
  change Complex.arg z=Real.pi at hp
  have H := Complex.norm_mul_sin_arg z
  rw [hp,Real.sin_pi,mul_zero] at H
  exact H.symm

theorem actualCapSector_equator_null (u : Pt) (hu : ‖u‖=1) :
    solidAngle (triangleEquator u)=0 := by
  apply solidAngle_equator_zero
  intro h
  rw [h,norm_zero] at hu
  norm_num at hu

#print axioms actualCapSector_axis_null
#print axioms actualCapSector_slit_null
#print axioms actualCapSector_equator_null
#print axioms actualCapSector_mem_iff
#print axioms actualCapSector_full
#print axioms actualCapSector_oriented
#print axioms actualCapSector_real_area
#print axioms actual_R_cap_sector_real_area
#print axioms actualCapSector_zero_null
end Erdos1084.PaperBCompletion
