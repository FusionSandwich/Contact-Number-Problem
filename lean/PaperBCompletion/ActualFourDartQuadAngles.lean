import PaperBCompletion.ActualFourDartPlanarAngles
import PaperBCompletion.SphericalQuadrilateralMeasureActual
import Mathlib.Tactic.FinCases

/-! Actual shared-diagonal corner addition. Opposite tips are DERIVED from
both original long-diagonal bounds. Canonical tangent positivity derives
convex shorter-angle addition; negative diagonal products remain allowed. -/
namespace Erdos1084.PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem fourDart_actual_angle_isometry (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) (a b c : QuadPt) :
    actualTriangleAngle (e a) (e b) (e c)=actualTriangleAngle a b c := by
  have hb : shortTangent (e a) (e b)=e (shortTangent a b) := by
    unfold shortTangent
    rw [map_sub,map_smul,LinearIsometryEquiv.inner_map_map]
  have hc : shortTangent (e a) (e c)=e (shortTangent a c) := by
    unfold shortTangent
    rw [map_sub,map_smul,LinearIsometryEquiv.inner_map_map]
  unfold actualTriangleAngle
  rw [hb,hc]
  exact e.toLinearIsometry.angle_map _ _

theorem fourDart_base_tangent_coord (x y z : ℝ) :
    shortTangent (quadCoord 1 0 0) (quadCoord x y z)=quadCoord 0 y z := by
  unfold shortTangent
  rw [quadCoord_inner]
  ext i
  fin_cases i <;> simp [quadCoord,PiLp.single_apply]

theorem fourDart_axis_smul (w : ℝ) : quadCoord 0 w 0=w • quadCoord 0 1 0 := by
  ext i
  fin_cases i <;> simp [quadCoord,PiLp.single_apply]

theorem fourDart_canonical_shared_angle_add (x y u v z : ℝ)
    (hx0 : (1/3:ℝ)≤x) (hx1 : x≤1/2) (hy0 : (1/3:ℝ)≤y)
    (hu0 : (1/3:ℝ)≤u) (hu1 : u≤1/2) (hv0 : (1/3:ℝ)≤v)
    (hz0 : -1<z) (hz1 : z≤1/3) :
    actualTriangleAngle (quadCoord 1 0 0) (quadDiagonal z) (quadTip x y 1 z)+
      actualTriangleAngle (quadCoord 1 0 0) (quadDiagonal z) (quadTip u v (-1) z)=
        actualTriangleAngle (quadCoord 1 0 0) (quadTip x y 1 z) (quadTip u v (-1) z) := by
  let w := quadDen z
  let C := (y-x*z)/w
  let D := (v-u*z)/w
  let S := Real.sqrt (quadGram x y z)/w
  let T := Real.sqrt (quadGram u v z)/w
  have hw : 0<w := quadDen_pos z hz0 (by linarith only [hz1])
  have hC : 0<C := div_pos (quad_edge_numerator_pos x y z hx0 hx1 hy0 hz1) hw
  have hD : 0<D := div_pos (quad_edge_numerator_pos u v z hu0 hu1 hv0 hz1) hw
  have hS : 0≤S := div_nonneg (Real.sqrt_nonneg _) hw.le
  have hT : 0≤T := div_nonneg (Real.sqrt_nonneg _) hw.le
  have H := fourDart_opposite_tangent_angle_add C S D T hC hD hS hT
  have hdiag : shortTangent (quadCoord 1 0 0) (quadDiagonal z)=w • quadCoord 0 1 0 := by
    unfold quadDiagonal
    rw [fourDart_base_tangent_coord,fourDart_axis_smul]
  have htip : shortTangent (quadCoord 1 0 0) (quadTip x y 1 z)=quadCoord 0 C S := by
    unfold quadTip
    rw [fourDart_base_tangent_coord]
    simp only [one_mul]
    rfl
  have hneg : shortTangent (quadCoord 1 0 0) (quadTip u v (-1) z)=quadCoord 0 D (-T) := by
    unfold quadTip
    rw [fourDart_base_tangent_coord]
    simp only [neg_one_mul,neg_div]
    rfl
  unfold actualTriangleAngle
  rw [hdiag,htip,hneg,InnerProductGeometry.angle_smul_left_of_pos _ _ hw,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hw]
  exact H

theorem actual_quad_shared_corner_angle_add (a b c d : QuadPt)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (x y u v z : ℝ)
    (hx0 : (1/3:ℝ)≤x) (hx1 : x≤1/2) (hy0 : (1/3:ℝ)≤y) (hy1 : y≤1/2)
    (hu0 : (1/3:ℝ)≤u) (hu1 : u≤1/2) (hv0 : (1/3:ℝ)≤v) (hv1 : v≤1/2)
    (hz : z≤1/3) (hab : ⟪a,b⟫=z) (hac : ⟪a,c⟫=x) (hbc : ⟪b,c⟫=y)
    (had : ⟪a,d⟫=u) (hbd : ⟪b,d⟫=v) (hcd : ⟪c,d⟫≤(1/3:ℝ)) :
    actualTriangleAngle a b c+actualTriangleAngle a b d=actualTriangleAngle a c d := by
  obtain ⟨e,he0,he1,_,_,hC,hD⟩ := exists_actual_ordered_quad_registration a b c d
    ha hb hc hd x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd
  have hz0 : -1<z := by
    rw [←hab]
    apply actual_shared_cap_nonantipodal c a b ha hb
    rw [real_inner_comm a c,hac,real_inner_comm b c,hbc]
    linarith only [hx0,hy0]
  have H := fourDart_canonical_shared_angle_add x y u v z hx0 hx1 hy0 hu0 hu1 hv0 hz0 hz
  have H0 := fourDart_actual_angle_isometry e (quadCoord 1 0 0) (quadDiagonal z) (quadTip x y 1 z)
  have H1 := fourDart_actual_angle_isometry e (quadCoord 1 0 0) (quadDiagonal z) (quadTip u v (-1) z)
  have H2 := fourDart_actual_angle_isometry e (quadCoord 1 0 0) (quadTip x y 1 z) (quadTip u v (-1) z)
  rw [he0,he1,hC] at H0
  rw [he0,he1,hD] at H1
  rw [he0,hC,hD] at H2
  rw [H0,H1,H2]
  exact H

#print axioms fourDart_actual_angle_isometry
#print axioms fourDart_canonical_shared_angle_add
#print axioms actual_quad_shared_corner_angle_add
end
end Erdos1084.PaperBCompletion
