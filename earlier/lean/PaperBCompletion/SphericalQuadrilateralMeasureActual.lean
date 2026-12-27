import PaperBCompletion.SphericalQuadrilateralMeasureCanonical

/-! Actual four-ray minor quadrilateral area, with both diagonal exclusions.
The opposite-side registration and strict Gram positivity are derived from
original unit-vector data. No supplied convex separator or area premise. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

def sphericalMinorQuadrilateral (a b c d : QuadPt) : Set TriangleMeasureDirections :=
  sphericalMinorTriangle a b c ∪ sphericalMinorTriangle a b d

theorem sphericalMinorTriangle_map_eq_preimage (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) (a b c : QuadPt) :
    sphericalMinorTriangle (e a) (e b) (e c) =
      triangleSphereMap e.symm ⁻¹' sphericalMinorTriangle a b c := by
  have hh := sphericalMinorTriangle_isometry_preimage e.symm (e a) (e b) (e c)
  simpa only [e.symm_apply_apply] using hh.symm

theorem actual_four_ray_quad_measured_area (a b c d : QuadPt)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ)≤x) (hx1 : x≤1/2)
    (hy0 : (1/3 : ℝ)≤y) (hy1 : y≤1/2)
    (hu0 : (1/3 : ℝ)≤u) (hu1 : u≤1/2)
    (hv0 : (1/3 : ℝ)≤v) (hv1 : v≤1/2)
    (hz : z≤1/3) (hab : ⟪a,b⟫=z)
    (hac : ⟪a,c⟫=x) (hbc : ⟪b,c⟫=y)
    (had : ⟪a,d⟫=u) (hbd : ⟪b,d⟫=v) (hcd : ⟪c,d⟫≤(1/3 : ℝ)) :
    (solidAngle (sphericalMinorQuadrilateral a b c d)).toReal = quadFamilyArea x y u v z ∧
      solidAngle (sphericalMinorTriangle a b c ∩ sphericalMinorTriangle a b d) = 0 := by
  obtain ⟨e,he0,he1,hG,hH,hC,hD⟩ := exists_actual_ordered_quad_registration a b c d
    ha hb hc hd x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd
  have hz0 : -1<z := by
    rw [← hab]
    apply actual_shared_cap_nonantipodal c a b ha hb
    rw [real_inner_comm a c,hac,real_inner_comm b c,hbc]
    linarith only [hx0,hy0]
  have hzlt : z < 1 := by linarith only [hz]
  have hop : ⟪quadTip x y 1 z,quadTip u v (-1) z⟫≤(1/3 : ℝ) := by
    have hm := e.inner_map_map (quadTip x y 1 z) (quadTip u v (-1) z)
    rw [hC,hD] at hm
    rw [← hm]
    exact hcd
  have hpos := feasible_quad_grams_pos x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    hz0 hz hG hH hop
  have hA := (canonicalSphericalTriangle_general_isClosed x y z hz0 hzlt hpos.1).measurableSet
  have hB := (canonicalNegativeSphericalTriangle_isClosed u v z hz0 hzlt hpos.2).measurableSet
  have hmapA := sphericalMinorTriangle_map_eq_preimage e (quadCoord 1 0 0)
    (quadDiagonal z) (quadTip x y 1 z)
  have hmapB := sphericalMinorTriangle_map_eq_preimage e (quadCoord 1 0 0)
    (quadDiagonal z) (quadTip u v (-1) z)
  rw [he0,he1,hC] at hmapA
  rw [he0,he1,hD] at hmapB
  constructor
  · have hm := solidAngle_isometry_preimage e.symm (canonicalMinorQuadrilateral x y u v z)
      (hA.union hB)
    have heq : sphericalMinorQuadrilateral a b c d =
        triangleSphereMap e.symm ⁻¹' canonicalMinorQuadrilateral x y u v z := by
      rw [sphericalMinorQuadrilateral,hmapA,hmapB]
      rfl
    rw [heq,hm]
    exact canonicalMinorQuadrilateral_real_area x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
      hz0 hz hpos.1 hpos.2
  · have hm := solidAngle_isometry_preimage e.symm
      (canonicalSphericalTriangle x y z ∩ canonicalNegativeSphericalTriangle u v z) (hA.inter hB)
    rw [hmapA,hmapB,← Set.preimage_inter]
    change solidAngle (triangleSphereMap e.symm ⁻¹'
      (canonicalSphericalTriangle x y z ∩ canonicalNegativeSphericalTriangle u v z)) = 0
    rw [hm]
    exact canonicalMinorQuadrilateral_overlap_null x y u v z hz0 hzlt hpos.1

/-- The actual measured minor-quadrilateral floor at the manuscript constant.
This is not yet identification with a complementary graph face. -/
theorem actual_four_ray_quad_measured_floor (a b c d : QuadPt)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ)≤x) (hx1 : x≤1/2)
    (hy0 : (1/3 : ℝ)≤y) (hy1 : y≤1/2)
    (hu0 : (1/3 : ℝ)≤u) (hu1 : u≤1/2)
    (hv0 : (1/3 : ℝ)≤v) (hv1 : v≤1/2)
    (hz : z≤1/3) (hab : ⟪a,b⟫=z)
    (hac : ⟪a,c⟫=x) (hbc : ⟪b,c⟫=y)
    (had : ⟪a,d⟫=u) (hbd : ⟪b,d⟫=v) (hcd : ⟪c,d⟫≤(1/3 : ℝ)) :
    2*(Real.arccos (1/9)+2*Real.arccos (1/Real.sqrt 6)-Real.pi) ≤
      (solidAngle (sphericalMinorQuadrilateral a b c d)).toReal := by
  rw [(actual_four_ray_quad_measured_area a b c d ha hb hc hd x y u v z
    hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd).1]
  exact actual_four_ray_quad_formula_floor a b c d ha hb hc hd x y u v z
    hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd

#print axioms actual_four_ray_quad_measured_area
#print axioms actual_four_ray_quad_measured_floor
end Erdos1084.PaperBCompletion
