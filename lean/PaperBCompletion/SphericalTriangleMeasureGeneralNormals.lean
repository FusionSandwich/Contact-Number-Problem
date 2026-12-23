import PaperBCompletion.SphericalTriangleMeasureNormals
import PaperBCompletion.TriangleGeneralAngles

namespace Erdos1084.PaperBCompletion
open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
theorem triangle_general_support_norms (x y z : ℝ)
    (hx : 0 < 1-x^2) (hy : 0 < 1-y^2)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    ‖triangleConeNormal1 x y z‖ = quadDen z*Real.sqrt (1-y^2) ∧
    ‖triangleConeNormal2 x y z‖ = quadDen z*Real.sqrt (1-x^2) ∧
    ‖triangleConeNormal3‖ = 1 := by
  have hd := quadDen_sq z (by linarith only [hz0]) (by linarith only [hz1])
  have hdp := quadDen_pos z (by linarith only [hz0]) (by linarith only [hz1])
  have hr := Real.sq_sqrt hG.le
  have hd1 : (quadDen z)^2+z^2 = 1 := by linarith only [hd]
  have hs1 : ‖triangleConeNormal1 x y z‖^2 = (quadDen z*Real.sqrt (1-y^2))^2 := by
    rw [mul_pow,Real.sq_sqrt hy.le,hd,← real_inner_self_eq_norm_sq]
    unfold triangleConeNormal1
    rw [quadCoord_inner]
    calc
      _ = ((quadDen z)^2+z^2)*(Real.sqrt (quadGram x y z))^2+(z*y-x)^2 := by ring
      _ = _ := by rw [hd1,one_mul,hr]; unfold quadGram; ring
  have hs2 : ‖triangleConeNormal2 x y z‖^2 = (quadDen z*Real.sqrt (1-x^2))^2 := by
    rw [mul_pow,Real.sq_sqrt hx.le,hd,← real_inner_self_eq_norm_sq]
    unfold triangleConeNormal2
    rw [quadCoord_inner]
    calc
      _ = (Real.sqrt (quadGram x y z))^2+(x*z-y)^2 := by ring
      _ = _ := by rw [hr]; unfold quadGram; ring
  have h1pos : 0 ≤ quadDen z*Real.sqrt (1-y^2) := mul_nonneg hdp.le (Real.sqrt_nonneg _)
  have h2pos : 0 ≤ quadDen z*Real.sqrt (1-x^2) := mul_nonneg hdp.le (Real.sqrt_nonneg _)
  have h1 : ‖triangleConeNormal1 x y z‖ = quadDen z*Real.sqrt (1-y^2) :=
    le_antisymm (triangle_nonneg_le_of_sq_le (norm_nonneg _) h1pos hs1.le)
      (triangle_nonneg_le_of_sq_le h1pos (norm_nonneg _) hs1.ge)
  have h2 : ‖triangleConeNormal2 x y z‖ = quadDen z*Real.sqrt (1-x^2) :=
    le_antisymm (triangle_nonneg_le_of_sq_le (norm_nonneg _) h2pos hs2.le)
      (triangle_nonneg_le_of_sq_le h2pos (norm_nonneg _) hs2.ge)
  have hs3 : ‖triangleConeNormal3‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold triangleConeNormal3
    rw [quadCoord_inner]
    norm_num
  exact ⟨h1,h2,by nlinarith only [hs3,norm_nonneg triangleConeNormal3]⟩

theorem triangle_general_support_nonzero (x y z : ℝ)
    (hx : 0 < 1-x^2) (hy : 0 < 1-y^2)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    triangleConeNormal1 x y z ≠ 0 ∧ triangleConeNormal2 x y z ≠ 0 ∧ triangleConeNormal3 ≠ 0 := by
  have hn := triangle_general_support_norms x y z hx hy hz0 hz1 hG
  have hd := quadDen_pos z (by linarith only [hz0]) (by linarith only [hz1])
  constructor
  · apply norm_pos_iff.mp
    rw [hn.1]
    exact mul_pos hd (Real.sqrt_pos.2 (hy))
  constructor
  · apply norm_pos_iff.mp
    rw [hn.2.1]
    exact mul_pos hd (Real.sqrt_pos.2 (hx))
  · apply norm_pos_iff.mp
    rw [hn.2.2]
    norm_num

theorem triangle_general_unit_support_inner (x y z : ℝ)
    (hx : 0 < 1-x^2) (hy : 0 < 1-y^2)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    ⟪rayPoint (triangleConeNormal1 x y z),rayPoint (triangleConeNormal2 x y z)⟫ =
      -triangleAngleCos z x y ∧
    ⟪rayPoint (triangleConeNormal1 x y z),rayPoint triangleConeNormal3⟫ =
      -triangleAngleCos x y z ∧
    ⟪rayPoint (triangleConeNormal2 x y z),rayPoint triangleConeNormal3⟫ =
      -triangleAngleCos y x z := by
  have hn := triangle_general_support_norms x y z hx hy hz0 hz1 hG
  have hd := quadDen_sq z (by linarith only [hz0]) (by linarith only [hz1])
  have hdne := (quadDen_pos z (by linarith only [hz0]) (by linarith only [hz1])).ne'
  have hxne := (Real.sqrt_pos.2 (hx)).ne'
  have hyne := (Real.sqrt_pos.2 (hy)).ne'
  have h12 : ⟪triangleConeNormal1 x y z,triangleConeNormal2 x y z⟫ =
      -(z-x*y)*(quadDen z)^2 := by
    unfold triangleConeNormal1 triangleConeNormal2
    rw [quadCoord_inner]
    calc
      _ = -z*(Real.sqrt (quadGram x y z))^2+(z*y-x)*(x*z-y) := by ring
      _ = _ := by rw [Real.sq_sqrt hG.le,hd]; unfold quadGram; ring
  have h13 : ⟪triangleConeNormal1 x y z,triangleConeNormal3⟫ = z*y-x := by
    unfold triangleConeNormal1 triangleConeNormal3
    rw [quadCoord_inner]
    ring
  have h23 : ⟪triangleConeNormal2 x y z,triangleConeNormal3⟫ = x*z-y := by
    unfold triangleConeNormal2 triangleConeNormal3
    rw [quadCoord_inner]
    ring
  constructor
  · rw [triangle_rayPoint_inner,hn.1,hn.2.1,h12]
    unfold triangleAngleCos triangleAngleDen
    field_simp [hdne,hxne,hyne]
  constructor
  · rw [triangle_rayPoint_inner,hn.1,hn.2.2,h13]
    unfold triangleAngleCos triangleAngleDen quadDen
    field_simp [hxne,hyne,hdne]
    ring
  · rw [triangle_rayPoint_inner,hn.2.1,hn.2.2,h23]
    unfold triangleAngleCos triangleAngleDen quadDen
    field_simp [hxne,hyne,hdne]
    ring

theorem canonicalSphericalTriangle_general_eq (x y z : ℝ)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    canonicalSphericalTriangle x y z = hemisphereTriple
      (triangleHemisphere (triangleConeNormal1 x y z))
      (triangleHemisphere (triangleConeNormal2 x y z)) (triangleHemisphere triangleConeNormal3) := by
  have hcone := triangleRayCone_eq_halfspaces x y z hz0 hz1 hG
  ext p
  simp only [canonicalSphericalTriangle,hcone,hemisphereTriple,triangleHemisphere,
    mem_setOf_eq,mem_inter_iff]
  tauto

theorem canonicalSphericalTriangle_general_lune_account (x y z : ℝ)
    (hx : 0 < 1-x^2) (hy : 0 < 1-y^2)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    (solidAngle (unitLens (rayPoint (triangleConeNormal1 x y z))
      (rayPoint (triangleConeNormal2 x y z)) 0)).toReal+
    (solidAngle (unitLens (rayPoint (triangleConeNormal1 x y z))
      (rayPoint triangleConeNormal3) 0)).toReal+
    (solidAngle (unitLens (rayPoint (triangleConeNormal2 x y z))
      (rayPoint triangleConeNormal3) 0)).toReal =
      2*Real.pi+2*(solidAngle (canonicalSphericalTriangle x y z)).toReal := by
  have hn := triangle_general_support_nonzero x y z hx hy hz0 hz1 hG
  have hh := solidAngle_three_lune_account (triangleConeNormal1 x y z)
    (triangleConeNormal2 x y z) triangleConeNormal3 hn.1 hn.2.1 hn.2.2
  rw [← canonicalSphericalTriangle_general_eq x y z hz0 hz1 hG] at hh
  rw [triangleHemisphere_eq_unitCap _ hn.1,triangleHemisphere_eq_unitCap _ hn.2.1,
    triangleHemisphere_eq_unitCap _ hn.2.2] at hh
  exact hh

#print axioms triangle_general_support_norms
#print axioms triangle_general_unit_support_inner
#print axioms canonicalSphericalTriangle_general_lune_account
end Erdos1084.PaperBCompletion

