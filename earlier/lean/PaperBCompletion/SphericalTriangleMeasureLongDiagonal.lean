import PaperBCompletion.SphericalTriangleMeasureGeneralNormals
import PaperBCompletion.HemisphereLensGeneralEvaluation

/-! Actual measured canonical triangles along a possibly long diagonal.
The atan branch is derived using actual measure nonnegativity and the two
acute short-spoke corners. No supplied Girard, excess sign or area premise. -/
namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

theorem canonicalSphericalTriangle_general_girard (x y z : ℝ)
    (hx : 0 < 1-x^2) (hy : 0 < 1-y^2)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    (solidAngle (canonicalSphericalTriangle x y z)).toReal =
      triangleCornerAngle x y z+triangleCornerAngle y x z+triangleCornerAngle z x y-Real.pi := by
  have hz : 0 < 1-z^2 := by nlinarith only [hz0,hz1]
  let u := rayPoint (triangleConeNormal1 x y z)
  let v := rayPoint (triangleConeNormal2 x y z)
  let w := rayPoint triangleConeNormal3
  have hn := triangle_general_support_nonzero x y z hx hy hz0 hz1 hG
  have hu : ‖u‖ = 1 := triangle_unit_normal_norm _ hn.1
  have hv : ‖v‖ = 1 := triangle_unit_normal_norm _ hn.2.1
  have hw : ‖w‖ = 1 := triangle_unit_normal_norm _ hn.2.2
  have hi := triangle_general_unit_support_inner x y z hx hy hz0 hz1 hG
  have hGB : 0 < quadGram y x z := by rw [triangle_gram_swap_first]; exact hG
  have hGC : 0 < quadGram z x y := by convert hG using 1 <;> unfold quadGram <;> ring
  have hA := triangle_general_angle_bounds x y z hy hz hG
  have hB := triangle_general_angle_bounds y x z hx hz hGB
  have hC := triangle_general_angle_bounds z x y hx hy hGC
  have hi12 : ⟪u,v⟫ = Real.cos (Real.pi-triangleCornerAngle z x y) := by
    rw [Real.cos_pi_sub,triangle_general_angle_cos z x y hx hy hGC]
    exact hi.1
  have hi13 : ⟪u,w⟫ = Real.cos (Real.pi-triangleCornerAngle x y z) := by
    rw [Real.cos_pi_sub,triangle_general_angle_cos x y z hy hz hG]
    exact hi.2.1
  have hi23 : ⟪v,w⟫ = Real.cos (Real.pi-triangleCornerAngle y x z) := by
    rw [Real.cos_pi_sub,triangle_general_angle_cos y x z hx hz hGB]
    exact hi.2.2
  have hl12 : (solidAngle (unitLens u v 0)).toReal = 2*triangleCornerAngle z x y := by
    have hh := actual_hemisphere_lens_general_real_area u v hu hv
      (Real.pi-triangleCornerAngle z x y) (by linarith only [hC.2])
      (by linarith only [hC.1]) hi12
    change (solidAngle (unitLens u v 0)).toReal =
      2*(Real.pi-(Real.pi-triangleCornerAngle z x y)) at hh
    linarith only [hh]
  have hl13 : (solidAngle (unitLens u w 0)).toReal = 2*triangleCornerAngle x y z := by
    have hh := actual_hemisphere_lens_general_real_area u w hu hw
      (Real.pi-triangleCornerAngle x y z) (by linarith only [hA.2])
      (by linarith only [hA.1]) hi13
    change (solidAngle (unitLens u w 0)).toReal =
      2*(Real.pi-(Real.pi-triangleCornerAngle x y z)) at hh
    linarith only [hh]
  have hl23 : (solidAngle (unitLens v w 0)).toReal = 2*triangleCornerAngle y x z := by
    have hh := actual_hemisphere_lens_general_real_area v w hv hw
      (Real.pi-triangleCornerAngle y x z) (by linarith only [hB.2])
      (by linarith only [hB.1]) hi23
    change (solidAngle (unitLens v w 0)).toReal =
      2*(Real.pi-(Real.pi-triangleCornerAngle y x z)) at hh
    linarith only [hh]
  have hl := canonicalSphericalTriangle_general_lune_account x y z hx hy hz0 hz1 hG
  change (solidAngle (unitLens u v 0)).toReal+(solidAngle (unitLens u w 0)).toReal+
    (solidAngle (unitLens v w 0)).toReal =
      2*Real.pi+2*(solidAngle (canonicalSphericalTriangle x y z)).toReal at hl
  rw [hl12,hl13,hl23] at hl
  linarith only [hl]

theorem canonicalSphericalTriangle_long_real_area (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : -1 < z) (hz1 : z ≤ 1/3) (hG : 0 < quadGram x y z) :
    (solidAngle (canonicalSphericalTriangle x y z)).toReal = quadTriangleArea x y z := by
  have hx := triangle_cube_complement_pos x hx0 hx1
  have hy := triangle_cube_complement_pos y hy0 hy1
  have hzlt : z < 1 := by linarith only [hz1]
  have hz : 0 < 1-z^2 := by nlinarith only [hz0,hzlt]
  have hGB : 0 < quadGram y x z := by rw [triangle_gram_swap_first]; exact hG
  have hGC : 0 < quadGram z x y := by convert hG using 1 <;> unfold quadGram <;> ring
  have hA : triangleCornerAngle x y z < Real.pi/2 := by
    apply Real.arccos_lt_pi_div_two.mpr
    apply div_pos _ (triangle_general_den_pos y z hy hz)
    have H := mul_nonneg (show 0 ≤ y by linarith only [hy0]) (sub_nonneg.mpr hz1)
    nlinarith only [H,hx0,hy1]
  have hB : triangleCornerAngle y x z < Real.pi/2 := by
    apply Real.arccos_lt_pi_div_two.mpr
    apply div_pos _ (triangle_general_den_pos x z hx hz)
    have H := mul_nonneg (show 0 ≤ x by linarith only [hx0]) (sub_nonneg.mpr hz1)
    nlinarith only [H,hy0,hx1]
  have hC := triangle_general_angle_bounds z x y hx hy hGC
  have hg := canonicalSphericalTriangle_general_girard x y z hx hy hz0 hzlt hG
  have hE : triangleCornerAngle x y z+triangleCornerAngle y x z+
      triangleCornerAngle z x y-Real.pi ∈ Icc 0 Real.pi := by
    constructor
    · rw [← hg]
      exact ENNReal.toReal_nonneg
    · linarith only [hA,hB,hC.2]
  have hQ : 0 < 1+x+y+z := by linarith only [hx0,hy0,hz0]
  have hr : 0 ≤ Real.sqrt (quadGram x y z)/(1+x+y+z) :=
    div_nonneg (Real.sqrt_nonneg _) hQ.le
  have hat : 0 ≤ Real.arctan (Real.sqrt (quadGram x y z)/(1+x+y+z)) := by
    have H := Real.arctan_strictMono.monotone hr
    simpa using H
  have hat1 := Real.arctan_lt_pi_div_two (Real.sqrt (quadGram x y z)/(1+x+y+z))
  have he : quadTriangleArea x y z = triangleCornerAngle x y z+
      triangleCornerAngle y x z+triangleCornerAngle z x y-Real.pi := by
    apply Real.injOn_cos
      (show quadTriangleArea x y z ∈ Icc 0 Real.pi from
        ⟨by unfold quadTriangleArea; linarith only [hat],
         by unfold quadTriangleArea; linarith only [hat1]⟩) hE
    exact (triangle_general_area_cos x y z hG hQ).trans
      (triangle_general_excess_cos x y z hx hy hz hG).symm
  exact hg.trans he.symm

#print axioms canonicalSphericalTriangle_general_girard
#print axioms canonicalSphericalTriangle_long_real_area
end Erdos1084.PaperBCompletion
