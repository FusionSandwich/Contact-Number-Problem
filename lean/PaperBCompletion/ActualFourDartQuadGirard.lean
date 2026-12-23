import PaperBCompletion.ActualFourDartQuadAngles
import PaperBCompletion.ActualProperTriangleMeasureAngles

/-! Actual measured minor-quad Girard in FOUR intrinsic rim corners.
Long diagonal products may be negative. All canonical registration,
strict Grams, branch choices and shared-corner sums are derived. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem fourDart_unit_triangle_corner_sum (a b c : QuadPt)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (x y z : ℝ)
    (hab : ⟪a,b⟫=z) (hac : ⟪a,c⟫=x) (hbc : ⟪b,c⟫=y) :
    actualTriangleAngle a b c+actualTriangleAngle b a c+actualTriangleAngle c a b=
      triangleCornerAngle x y z+triangleCornerAngle y x z+triangleCornerAngle z x y := by
  have HA := actual_unit_triangle_angle_eq_corner a b c ha hb hc
  have HB := actual_unit_triangle_angle_eq_corner b a c hb ha hc
  have HC := actual_unit_triangle_angle_eq_corner c a b hc ha hb
  rw [hbc,hab,hac,triangleCornerAngle_swap_spokes y z x] at HA
  rw [real_inner_comm a b,hab,hac,hbc,triangleCornerAngle_swap_spokes x z y] at HB
  rw [real_inner_comm a c,real_inner_comm b c,hab,hac,hbc] at HC
  linarith only [HA,HB,HC]

theorem actual_quad_intrinsic_girard (a b c d : QuadPt)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (x y u v z : ℝ)
    (hx0 : (1/3:ℝ)≤x) (hx1 : x≤1/2) (hy0 : (1/3:ℝ)≤y) (hy1 : y≤1/2)
    (hu0 : (1/3:ℝ)≤u) (hu1 : u≤1/2) (hv0 : (1/3:ℝ)≤v) (hv1 : v≤1/2)
    (hz : z≤1/3) (hab : ⟪a,b⟫=z) (hac : ⟪a,c⟫=x) (hbc : ⟪b,c⟫=y)
    (had : ⟪a,d⟫=u) (hbd : ⟪b,d⟫=v) (hcd : ⟪c,d⟫≤(1/3:ℝ)) :
    solidAngle.real (sphericalMinorQuadrilateral a b c d)=
      actualTriangleAngle a c d+actualTriangleAngle b c d+
      actualTriangleAngle c a b+actualTriangleAngle d a b-2*Real.pi := by
  obtain ⟨e,he0,he1,hG,hH,hC,hD⟩ := exists_actual_ordered_quad_registration a b c d
    ha hb hc hd x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd
  have hz0 : -1<z := by
    rw [←hab]
    apply actual_shared_cap_nonantipodal c a b ha hb
    rw [real_inner_comm a c,hac,real_inner_comm b c,hbc]
    linarith only [hx0,hy0]
  have hzlt : z<1 := by linarith only [hz]
  have hop : ⟪quadTip x y 1 z,quadTip u v (-1) z⟫≤(1/3:ℝ) := by
    have H := e.inner_map_map (quadTip x y 1 z) (quadTip u v (-1) z)
    rw [hC,hD] at H
    rw [←H]
    exact hcd
  have Hpos := feasible_quad_grams_pos x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    hz0 hz hG hH hop
  have Hsum0 := fourDart_unit_triangle_corner_sum a b c ha hb hc x y z hab hac hbc
  have Hsum1 := fourDart_unit_triangle_corner_sum a b d ha hb hd u v z hab had hbd
  have Harea0 : quadTriangleArea x y z=
      actualTriangleAngle a b c+actualTriangleAngle b a c+actualTriangleAngle c a b-Real.pi := by
    have H := (canonicalSphericalTriangle_long_real_area x y z hx0 hx1 hy0 hy1 hz0 hz Hpos.1).symm.trans
      (canonicalSphericalTriangle_general_girard x y z
        (triangle_cube_complement_pos x hx0 hx1) (triangle_cube_complement_pos y hy0 hy1) hz0 hzlt Hpos.1)
    rw [←Hsum0] at H
    exact H
  have Harea1 : quadTriangleArea u v z=
      actualTriangleAngle a b d+actualTriangleAngle b a d+actualTriangleAngle d a b-Real.pi := by
    have H := (canonicalSphericalTriangle_long_real_area u v z hu0 hu1 hv0 hv1 hz0 hz Hpos.2).symm.trans
      (canonicalSphericalTriangle_general_girard u v z
        (triangle_cube_complement_pos u hu0 hu1) (triangle_cube_complement_pos v hv0 hv1) hz0 hzlt Hpos.2)
    rw [←Hsum1] at H
    exact H
  have HA : solidAngle.real (sphericalMinorQuadrilateral a b c d)=quadFamilyArea x y u v z :=
    (actual_four_ray_quad_measured_area a b c d ha hb hc hd x y u v z
      hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd).1
  rw [quadFamilyArea,Harea0,Harea1] at HA
  have HC0 := actual_quad_shared_corner_angle_add a b c d ha hb hc hd x y u v z
    hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd
  have hba : ⟪b,a⟫=z := (real_inner_comm a b).trans hab
  have HC1 := actual_quad_shared_corner_angle_add b a c d hb ha hc hd y x v u z
    hy0 hy1 hx0 hx1 hv0 hv1 hu0 hu1 hz hba hbc hac hbd had hcd
  linarith only [HA,HC0,HC1]

#print axioms fourDart_unit_triangle_corner_sum
#print axioms actual_quad_intrinsic_girard
end
end Erdos1084.PaperBCompletion
