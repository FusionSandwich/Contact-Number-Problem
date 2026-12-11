import PaperBCompletion.SphericalTriangleMeasureLongDiagonal
import PaperBCompletion.SphericalTriangleMeasureRegistration

/-! The actual minor quadrilateral formed by the two opposite canonical
cones. Their intersection is contained in an actual null equator. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

noncomputable def canonicalNegativeSphericalTriangle (x y z : ℝ) : Set TriangleMeasureDirections :=
  sphericalMinorTriangle (quadCoord 1 0 0) (quadDiagonal z) (quadTip x y (-1) z)

noncomputable def canonicalMinorQuadrilateral (x y u v z : ℝ) : Set TriangleMeasureDirections :=
  canonicalSphericalTriangle x y z ∪ canonicalNegativeSphericalTriangle u v z

theorem canonicalSphericalTriangle_general_isClosed (x y z : ℝ)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    IsClosed (canonicalSphericalTriangle x y z) := by
  rw [canonicalSphericalTriangle_general_eq x y z hz0 hz1 hG]
  exact ((triangleHemisphere_isClosed _).inter (triangleHemisphere_isClosed _)).inter
    (triangleHemisphere_isClosed _)

theorem quadNormalReflection_base : quadNormalReflection (quadCoord 1 0 0) = quadCoord 1 0 0 := by
  rw [quadNormalReflection_coord]
  norm_num

theorem quadNormalReflection_diagonal (z : ℝ) :
    quadNormalReflection (quadDiagonal z) = quadDiagonal z := by
  unfold quadDiagonal
  rw [quadNormalReflection_coord]
  norm_num

theorem canonicalNegativeSphericalTriangle_reflection (x y z : ℝ) :
    canonicalNegativeSphericalTriangle x y z =
      triangleSphereMap quadNormalReflection ⁻¹' canonicalSphericalTriangle x y z := by
  have H := sphericalMinorTriangle_isometry_preimage quadNormalReflection
    (quadCoord 1 0 0) (quadDiagonal z) (quadTip x y (-1) z)
  rw [quadNormalReflection_base,quadNormalReflection_diagonal,quadNormalReflection_tip] at H
  simp only [neg_neg] at H
  exact H.symm

theorem canonicalNegativeSphericalTriangle_isClosed (x y z : ℝ)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    IsClosed (canonicalNegativeSphericalTriangle x y z) := by
  rw [canonicalNegativeSphericalTriangle_reflection]
  exact (canonicalSphericalTriangle_general_isClosed x y z hz0 hz1 hG).preimage
    (triangleSphereMap_continuous _)

theorem canonicalNegativeSphericalTriangle_measure (x y z : ℝ)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    solidAngle (canonicalNegativeSphericalTriangle x y z) =
      solidAngle (canonicalSphericalTriangle x y z) := by
  rw [canonicalNegativeSphericalTriangle_reflection]
  exact solidAngle_isometry_preimage _ _
    (canonicalSphericalTriangle_general_isClosed x y z hz0 hz1 hG).measurableSet

theorem canonicalMinorQuadrilateral_overlap_null (x y u v z : ℝ)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    solidAngle (canonicalSphericalTriangle x y z ∩ canonicalNegativeSphericalTriangle u v z) = 0 := by
  apply measure_mono_null (t := triangleEquator triangleConeNormal3)
  · intro p hp
    have hpA := hp.1
    rw [canonicalSphericalTriangle_general_eq x y z hz0 hz1 hG] at hpA
    have hpos : 0 ≤ ⟪(p : QuadPt),triangleConeNormal3⟫ := hpA.2
    rcases hp.2 with ⟨A,B,C,hA,hB,hC,he⟩
    have hneg : ⟪(p : QuadPt),triangleConeNormal3⟫ ≤ 0 := by
      rw [he,inner_add_left,inner_add_left,real_inner_smul_left,
        real_inner_smul_left,real_inner_smul_left]
      have h0 : ⟪quadCoord 1 0 0,triangleConeNormal3⟫ = 0 := by
        unfold triangleConeNormal3; rw [quadCoord_inner]; norm_num
      have h1 : ⟪quadDiagonal z,triangleConeNormal3⟫ = 0 := by
        unfold triangleConeNormal3 quadDiagonal; rw [quadCoord_inner]; ring
      have h2 : ⟪quadTip u v (-1) z,triangleConeNormal3⟫ =
          -Real.sqrt (quadGram u v z)/quadDen z := by
        unfold triangleConeNormal3 quadTip; rw [quadCoord_inner]; ring
      rw [h0,h1,h2]
      have hd := quadDen_pos z hz0 hz1
      have hh : -Real.sqrt (quadGram u v z)/quadDen z ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hd.le
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hC hh]
    exact le_antisymm hneg hpos
  · apply solidAngle_equator_zero
    intro H
    have hh := congrArg (fun n : QuadPt => ⟪n,quadCoord 0 0 1⟫) H
    simp only [triangleConeNormal3,quadCoord_inner,inner_zero_left] at hh
    norm_num at hh

theorem canonicalMinorQuadrilateral_real_area (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hu0 : (1/3 : ℝ) ≤ u) (hu1 : u ≤ 1/2)
    (hv0 : (1/3 : ℝ) ≤ v) (hv1 : v ≤ 1/2)
    (hz0 : -1 < z) (hz1 : z ≤ 1/3)
    (hG : 0 < quadGram x y z) (hH : 0 < quadGram u v z) :
    (solidAngle (canonicalMinorQuadrilateral x y u v z)).toReal = quadFamilyArea x y u v z := by
  have hzlt : z < 1 := by linarith only [hz1]
  have hsum := finite_measure_union_real solidAngle (canonicalSphericalTriangle x y z)
    (canonicalNegativeSphericalTriangle u v z)
    (canonicalNegativeSphericalTriangle_isClosed u v z hz0 hzlt hH).measurableSet
  rw [canonicalMinorQuadrilateral_overlap_null x y u v z hz0 hzlt hG,
    ENNReal.toReal_zero,add_zero,canonicalNegativeSphericalTriangle_measure u v z hz0 hzlt hH,
    canonicalSphericalTriangle_long_real_area x y z hx0 hx1 hy0 hy1 hz0 hz1 hG,
    canonicalSphericalTriangle_long_real_area u v z hu0 hu1 hv0 hv1 hz0 hz1 hH] at hsum
  exact hsum

#print axioms canonicalMinorQuadrilateral_overlap_null
#print axioms canonicalMinorQuadrilateral_real_area
end Erdos1084.PaperBCompletion
