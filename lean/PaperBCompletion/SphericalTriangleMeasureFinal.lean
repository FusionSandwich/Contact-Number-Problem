import PaperBCompletion.SphericalTriangleMeasureNormals
import PaperBCompletion.SphericalTriangleMeasureJoint
import PaperBCompletion.HemisphereLensEvaluation

/-!
# Actual solid-angle triangle area and simultaneous corner payment

The canonical atan expression is identified with the original Lebesgue-
derived solidAngle by actual hemispheres, equator nullity, antipodal
invariance, finite accounting and evaluated actual lunes. Arbitrary unit
triples are transported by constructed actual orthogonal maps. No area,
Girard, joint-payment, face-topology or admission premise is supplied.
-/

namespace Erdos1084.PaperBCompletion

open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

theorem canonicalSphericalTriangle_real_area (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    (solidAngle (canonicalSphericalTriangle x y z)).toReal = quadTriangleArea x y z := by
  let u := rayPoint (triangleConeNormal1 x y z)
  let v := rayPoint (triangleConeNormal2 x y z)
  let w := rayPoint triangleConeNormal3
  have hn := triangle_support_nonzero x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hu : ‖u‖ = 1 := triangle_unit_normal_norm _ hn.1
  have hv : ‖v‖ = 1 := triangle_unit_normal_norm _ hn.2.1
  have hw : ‖w‖ = 1 := triangle_unit_normal_norm _ hn.2.2
  have hi := triangle_unit_support_inner x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hA := triangleCornerAngle_bounds x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hB := triangleCornerAngle_bounds y x z hy0 hy1 hx0 hx1 hz0 hz1
  have hC := triangleCornerAngle_bounds z x y hz0 hz1 hx0 hx1 hy0 hy1
  have hi12 : ⟪u,v⟫ = Real.cos (Real.pi-triangleCornerAngle z x y) := by
    rw [Real.cos_pi_sub,triangleCornerAngle_cos z x y hz0 hz1 hx0 hx1 hy0 hy1]
    exact hi.1
  have hi13 : ⟪u,w⟫ = Real.cos (Real.pi-triangleCornerAngle x y z) := by
    rw [Real.cos_pi_sub,triangleCornerAngle_cos x y z hx0 hx1 hy0 hy1 hz0 hz1]
    exact hi.2.1
  have hi23 : ⟪v,w⟫ = Real.cos (Real.pi-triangleCornerAngle y x z) := by
    rw [Real.cos_pi_sub,triangleCornerAngle_cos y x z hy0 hy1 hx0 hx1 hz0 hz1]
    exact hi.2.2
  have hl12 : (solidAngle (unitLens u v 0)).toReal = 2*triangleCornerAngle z x y := by
    have hh := actual_hemisphere_lens_real_area u v hu hv (Real.pi-triangleCornerAngle z x y)
      (by linarith only [hC.2]) (by linarith only [hC.1,Real.pi_pos]) hi12
    change (solidAngle (unitLens u v 0)).toReal =
      2*(Real.pi-(Real.pi-triangleCornerAngle z x y)) at hh
    linarith only [hh]
  have hl13 : (solidAngle (unitLens u w 0)).toReal = 2*triangleCornerAngle x y z := by
    have hh := actual_hemisphere_lens_real_area u w hu hw (Real.pi-triangleCornerAngle x y z)
      (by linarith only [hA.2]) (by linarith only [hA.1,Real.pi_pos]) hi13
    change (solidAngle (unitLens u w 0)).toReal =
      2*(Real.pi-(Real.pi-triangleCornerAngle x y z)) at hh
    linarith only [hh]
  have hl23 : (solidAngle (unitLens v w 0)).toReal = 2*triangleCornerAngle y x z := by
    have hh := actual_hemisphere_lens_real_area v w hv hw (Real.pi-triangleCornerAngle y x z)
      (by linarith only [hB.2]) (by linarith only [hB.1,Real.pi_pos]) hi23
    change (solidAngle (unitLens v w 0)).toReal =
      2*(Real.pi-(Real.pi-triangleCornerAngle y x z)) at hh
    linarith only [hh]
  have hl := canonicalSphericalTriangle_lune_account x y z hx0 hx1 hy0 hy1 hz0 hz1
  change (solidAngle (unitLens u v 0)).toReal+(solidAngle (unitLens u w 0)).toReal+
    (solidAngle (unitLens v w 0)).toReal =
      2*Real.pi+2*(solidAngle (canonicalSphericalTriangle x y z)).toReal at hl
  rw [hl12,hl13,hl23] at hl
  have he := triangleArea_excess x y z hx0 hx1 hy0 hy1 hz0 hz1
  linarith only [hl,he]

/-- Actual arbitrary unit-ray triangle area, with no supplied registration
or area formula; every hypothesis is an original norm/cosine bound. -/
theorem actualSphericalTriangle_real_area (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab0 : (1/3 : ℝ) ≤ ⟪a,b⟫) (hab1 : ⟪a,b⟫ ≤ 1/2)
    (hac0 : (1/3 : ℝ) ≤ ⟪a,c⟫) (hac1 : ⟪a,c⟫ ≤ 1/2)
    (hbc0 : (1/3 : ℝ) ≤ ⟪b,c⟫) (hbc1 : ⟪b,c⟫ ≤ 1/2) :
    (solidAngle (sphericalMinorTriangle a b c)).toReal =
      quadTriangleArea ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ := by
  rw [actualSphericalTriangle_measure_transport a b c ha hb hc hab0 hab1 hac0 hac1 hbc0 hbc1]
  exact canonicalSphericalTriangle_real_area _ _ _ hac0 hac1 hbc0 hbc1 hab0 hab1

/-- Actual Girard identity in the original angular measure for every actual
unit-ray short triangle, derived rather than postulated. -/
theorem actualSphericalTriangle_girard (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab0 : (1/3 : ℝ) ≤ ⟪a,b⟫) (hab1 : ⟪a,b⟫ ≤ 1/2)
    (hac0 : (1/3 : ℝ) ≤ ⟪a,c⟫) (hac1 : ⟪a,c⟫ ≤ 1/2)
    (hbc0 : (1/3 : ℝ) ≤ ⟪b,c⟫) (hbc1 : ⟪b,c⟫ ≤ 1/2) :
    (solidAngle (sphericalMinorTriangle a b c)).toReal =
      actualTriangleAngle a b c+actualTriangleAngle b a c+actualTriangleAngle c a b-Real.pi := by
  rw [actualSphericalTriangle_real_area a b c ha hb hc hab0 hab1 hac0 hac1 hbc0 hbc1,
    triangleArea_excess _ _ _ hac0 hac1 hbc0 hbc1 hab0 hab1]
  have ht := actualTriangleAngle_corner_tuple a b c ha hb hc
  rw [ht.1,ht.2.1,ht.2.2]
  ring

/-- The full three-corner payment now bounds the ACTUAL measured minor
triangle, not merely a supplied/canonical scalar certificate. -/
theorem actualSphericalTriangle_joint_corner (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab0 : (1/3 : ℝ) ≤ ⟪a,b⟫) (hab1 : ⟪a,b⟫ ≤ 1/2)
    (hac0 : (1/3 : ℝ) ≤ ⟪a,c⟫) (hac1 : ⟪a,c⟫ ≤ 1/2)
    (hbc0 : (1/3 : ℝ) ≤ ⟪b,c⟫) (hbc1 : ⟪b,c⟫ ≤ 1/2) :
    triangleBaseArea+
      cornerPayment (max (actualTriangleAngle a b c-triangleThreshold) 0)+
      cornerPayment (max (actualTriangleAngle b a c-triangleThreshold) 0)+
      cornerPayment (max (actualTriangleAngle c a b-triangleThreshold) 0) ≤
      (solidAngle (sphericalMinorTriangle a b c)).toReal := by
  rw [actualSphericalTriangle_real_area a b c ha hb hc hab0 hab1 hac0 hac1 hbc0 hbc1]
  exact actual_triangle_formula_joint a b c ha hb hc hab0 hab1 hac0 hac1 hbc0 hbc1

#print axioms canonicalSphericalTriangle_real_area
#print axioms actualSphericalTriangle_real_area
#print axioms actualSphericalTriangle_girard
#print axioms actualSphericalTriangle_joint_corner

end Erdos1084.PaperBCompletion
