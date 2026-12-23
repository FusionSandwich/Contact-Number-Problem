import PaperBCompletion.ActualRegionCapSectorsMeasure
import PaperBCompletion.ActualLensHalfMeasureGeometry

/-! Area of an actual latitude band with a measurable range of longitudes.
The southern chart reflects the axial coordinate while keeping the two
transverse coordinates, and hence the longitudes, fixed. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

theorem wheel_frame_height (u p : Pt) (hu : ‖u‖ = 1) :
    (orientedTangentFrame u).symm p 0 = ⟪p,u⟫ := by
  have H := (orientedTangentFrame u).inner_map_map ((orientedTangentFrame u).symm p)
    (EuclideanSpace.single 0 1)
  rw [LinearIsometryEquiv.apply_symm_apply,orientedTangentFrame_axis u hu] at H
  simpa only [EuclideanSpace.inner_single_right,one_mul,mul_one,conj_trivial] using H.symm

/-- The signed height in the north/south chart. The longitude is read in
the same frame for both charts. -/
def signedLatitudeHeight (south : Bool) (u p : Pt) : ℝ :=
  if south then -⟪p,u⟫ else ⟪p,u⟫

def wheelLongitude (u p : Pt) : ℝ :=
  Complex.arg (orientedTangentComplex u p)

def signedLatitudeBand (south : Bool) (u : Pt) (a b : ℝ) (E : Set ℝ) : Set UnitDirections :=
  {p | signedLatitudeHeight south u (p:Pt) ∈ Ico a b ∧ wheelLongitude u (p:Pt) ∈ E}

private def latitudeFrame (south : Bool) (u : Pt) : Pt ≃ₗᵢ[ℝ] Pt :=
  if south then (orientedTangentFrame u).symm.trans
    (lensPlaneReflection (EuclideanSpace.single 0 1)) else (orientedTangentFrame u).symm

private theorem polar_axis_flip_height (p : Pt) :
    lensPlaneReflection (EuclideanSpace.single 0 1) p 0 = -p 0 := by
  have H := lensPlaneReflection_normal_inner (EuclideanSpace.single 0 1) p
  simpa only [EuclideanSpace.inner_single_right,one_mul,mul_one,conj_trivial] using H

private theorem polar_axis_flip_coordinate (p : Pt) (i : Fin 3) (hi : i ≠ 0) :
    lensPlaneReflection (EuclideanSpace.single 0 1) p i = p i := by
  have H := lensPlaneReflection_fixed_inner (EuclideanSpace.single 0 1)
    (EuclideanSpace.single i 1) p (by
      simp [EuclideanSpace.inner_single_right,PiLp.single_apply,hi,hi.symm])
  simpa only [EuclideanSpace.inner_single_right,one_mul,mul_one,conj_trivial] using H

private theorem latitudeFrame_height (south : Bool) (u p : Pt) (hu : ‖u‖ = 1) :
    latitudeFrame south u p 0 = signedLatitudeHeight south u p := by
  cases south
  · exact wheel_frame_height u p hu
  · change lensPlaneReflection (EuclideanSpace.single 0 1) ((orientedTangentFrame u).symm p) 0 =
      -⟪p,u⟫
    rw [polar_axis_flip_height,wheel_frame_height u p hu]

private theorem latitudeFrame_longitude (south : Bool) (u p : Pt) :
    capSectorSpatialArg (latitudeFrame south u p) = wheelLongitude u p := by
  cases south
  · rfl
  · change capSectorPlaneArg
      (lensPlaneReflection (EuclideanSpace.single 0 1) ((orientedTangentFrame u).symm p) 1,
       lensPlaneReflection (EuclideanSpace.single 0 1) ((orientedTangentFrame u).symm p) 2) = _
    rw [polar_axis_flip_coordinate _ 1 (by decide),polar_axis_flip_coordinate _ 2 (by decide)]
    rfl

private theorem signedLatitudeBand_eq_preimage (south : Bool) (u : Pt) (hu : ‖u‖ = 1)
    (a b : ℝ) (E : Set ℝ) :
    signedLatitudeBand south u a b E = triangleSphereMap (latitudeFrame south u) ⁻¹'
      (regionAzimuthUnit a E \ regionAzimuthUnit b E) := by
  ext p
  change (signedLatitudeHeight south u (p:Pt) ∈ Ico a b ∧ wheelLongitude u (p:Pt) ∈ E) ↔
    (a ≤ ⟪latitudeFrame south u (p:Pt),EuclideanSpace.single 0 1⟫ ∧
      capSectorSpatialArg (latitudeFrame south u (p:Pt)) ∈ E) ∧
    ¬ (b ≤ ⟪latitudeFrame south u (p:Pt),EuclideanSpace.single 0 1⟫ ∧
      capSectorSpatialArg (latitudeFrame south u (p:Pt)) ∈ E)
  simp only [EuclideanSpace.inner_single_right,one_mul,mul_one,latitudeFrame_height south u _ hu,
    latitudeFrame_longitude,Set.mem_Ico]
  rw [← not_le]
  tauto

theorem signedLatitudeBand_measurable (south : Bool) (u : Pt) (hu : ‖u‖ = 1)
    (a b : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    MeasurableSet (signedLatitudeBand south u a b E) := by
  rw [signedLatitudeBand_eq_preimage south u hu]
  exact ((regionAzimuthUnit_measurable a E hE).diff (regionAzimuthUnit_measurable b E hE)).preimage
    (triangleSphereMap_continuous _).measurable

theorem signedLatitudeBand_real_area (south : Bool) (u : Pt) (hu : ‖u‖ = 1)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (E : Set ℝ) (hE : MeasurableSet E) (hsub : E ⊆ Ioo (-Real.pi) Real.pi) :
    solidAngle.real (signedLatitudeBand south u a b E) = (b-a)*volume.real E := by
  have hm := (regionAzimuthUnit_measurable a E hE).diff (regionAzimuthUnit_measurable b E hE)
  change (solidAngle (signedLatitudeBand south u a b E)).toReal = _
  rw [signedLatitudeBand_eq_preimage south u hu, solidAngle_isometry_preimage _ _ hm]
  have hba : regionAzimuthUnit b E ⊆ regionAzimuthUnit a E := by
    intro p hp
    exact ⟨hab.trans hp.1,hp.2⟩
  have H := measureReal_inter_add_sdiff (μ := solidAngle) (s := regionAzimuthUnit a E)
    (t := regionAzimuthUnit b E) (regionAzimuthUnit_measurable b E hE) (measure_ne_top _ _)
  rw [Set.inter_eq_right.mpr hba,regionAzimuthUnit_real_area b (ha.trans_le hab) hb E hE hsub,
    regionAzimuthUnit_real_area a ha (hab.trans hb) E hE hsub] at H
  change solidAngle.real (regionAzimuthUnit a E \ regionAzimuthUnit b E) = _
  linarith only [H]

#print axioms signedLatitudeBand_measurable
#print axioms signedLatitudeBand_real_area

end
end Erdos1084.PaperBUniform
