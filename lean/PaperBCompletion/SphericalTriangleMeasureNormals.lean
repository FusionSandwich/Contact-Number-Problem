import PaperBCompletion.SphericalTriangleMeasureBasic
import PaperBCompletion.TriangleExcess

/-! Exact supporting-normal registration for the actual canonical cone.
No lune area, triangle area, or favourable geometric admission is assumed. -/

namespace Erdos1084.PaperBCompletion

open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

theorem triangle_support_norms (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    ‖triangleConeNormal1 x y z‖ = quadDen z*Real.sqrt (1-y^2) ∧
    ‖triangleConeNormal2 x y z‖ = quadDen z*Real.sqrt (1-x^2) ∧
    ‖triangleConeNormal3‖ = 1 := by
  have hd := quadDen_sq z (by linarith only [hz0]) (by linarith only [hz1])
  have hdp := quadDen_pos z (by linarith only [hz0]) (by linarith only [hz1])
  have hG : 0 ≤ quadGram x y z :=
    (by norm_num : (0 : ℝ) ≤ 1/2).trans (triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz0 hz1)
  have hr := Real.sq_sqrt hG
  have hx := triangle_cube_complement_pos x hx0 hx1
  have hy := triangle_cube_complement_pos y hy0 hy1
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

theorem triangle_support_nonzero (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    triangleConeNormal1 x y z ≠ 0 ∧ triangleConeNormal2 x y z ≠ 0 ∧ triangleConeNormal3 ≠ 0 := by
  have hn := triangle_support_norms x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hd := quadDen_pos z (by linarith only [hz0]) (by linarith only [hz1])
  constructor
  · apply norm_pos_iff.mp
    rw [hn.1]
    exact mul_pos hd (Real.sqrt_pos.2 (triangle_cube_complement_pos y hy0 hy1))
  constructor
  · apply norm_pos_iff.mp
    rw [hn.2.1]
    exact mul_pos hd (Real.sqrt_pos.2 (triangle_cube_complement_pos x hx0 hx1))
  · apply norm_pos_iff.mp
    rw [hn.2.2]
    norm_num

theorem triangle_unit_normal_norm (n : QuadPt) (hn : n ≠ 0) : ‖rayPoint n‖ = 1 := by
  have hp := norm_pos_iff.mpr hn
  unfold rayPoint
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

theorem triangle_rayPoint_inner (n m : QuadPt) :
    ⟪rayPoint n,rayPoint m⟫ = ⟪n,m⟫/(‖n‖*‖m‖) := by
  simp only [rayPoint,real_inner_smul_left,real_inner_smul_right,div_eq_mul_inv,mul_inv_rev]
  ring

theorem triangleHemisphere_eq_unitCap (n : QuadPt) (hn : n ≠ 0) :
    triangleHemisphere n = unitCap (rayPoint n) 0 := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr hn)
  ext p
  change 0 ≤ ⟪(p : QuadPt),n⟫ ↔ 0 ≤ ⟪(p : QuadPt),‖n‖⁻¹ • n⟫
  rw [real_inner_smul_right]
  constructor
  · exact mul_nonneg hp.le
  · intro hh
    apply (mul_le_mul_iff_of_pos_left hp).mp
    simpa only [mul_zero] using hh

/-- Each true unit supporting-normal dot product is the negative cosine of
the corresponding actual canonical corner. -/
theorem triangle_unit_support_inner (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    ⟪rayPoint (triangleConeNormal1 x y z),rayPoint (triangleConeNormal2 x y z)⟫ =
      -triangleAngleCos z x y ∧
    ⟪rayPoint (triangleConeNormal1 x y z),rayPoint triangleConeNormal3⟫ =
      -triangleAngleCos x y z ∧
    ⟪rayPoint (triangleConeNormal2 x y z),rayPoint triangleConeNormal3⟫ =
      -triangleAngleCos y x z := by
  have hn := triangle_support_norms x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hd := quadDen_sq z (by linarith only [hz0]) (by linarith only [hz1])
  have hdne := (quadDen_pos z (by linarith only [hz0]) (by linarith only [hz1])).ne'
  have hxne := (Real.sqrt_pos.2 (triangle_cube_complement_pos x hx0 hx1)).ne'
  have hyne := (Real.sqrt_pos.2 (triangle_cube_complement_pos y hy0 hy1)).ne'
  have hG : 0 ≤ quadGram x y z :=
    (by norm_num : (0 : ℝ) ≤ 1/2).trans (triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz0 hz1)
  have h12 : ⟪triangleConeNormal1 x y z,triangleConeNormal2 x y z⟫ =
      -(z-x*y)*(quadDen z)^2 := by
    unfold triangleConeNormal1 triangleConeNormal2
    rw [quadCoord_inner]
    calc
      _ = -z*(Real.sqrt (quadGram x y z))^2+(z*y-x)*(x*z-y) := by ring
      _ = _ := by rw [Real.sq_sqrt hG,hd]; unfold quadGram; ring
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

theorem triangle_unit_support_arccos (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    Real.arccos ⟪rayPoint (triangleConeNormal1 x y z),rayPoint (triangleConeNormal2 x y z)⟫ =
      Real.pi-triangleCornerAngle z x y ∧
    Real.arccos ⟪rayPoint (triangleConeNormal1 x y z),rayPoint triangleConeNormal3⟫ =
      Real.pi-triangleCornerAngle x y z ∧
    Real.arccos ⟪rayPoint (triangleConeNormal2 x y z),rayPoint triangleConeNormal3⟫ =
      Real.pi-triangleCornerAngle y x z := by
  have hh := triangle_unit_support_inner x y z hx0 hx1 hy0 hy1 hz0 hz1
  rw [hh.1,hh.2.1,hh.2.2,Real.arccos_neg,Real.arccos_neg,Real.arccos_neg]
  exact ⟨rfl,rfl,rfl⟩

/-- The actual canonical spherical triangle has the actual three-lune
account, now registered to unit normals usable by generic lune evaluation. -/
theorem canonicalSphericalTriangle_lune_account (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    (solidAngle (unitLens (rayPoint (triangleConeNormal1 x y z))
      (rayPoint (triangleConeNormal2 x y z)) 0)).toReal+
    (solidAngle (unitLens (rayPoint (triangleConeNormal1 x y z))
      (rayPoint triangleConeNormal3) 0)).toReal+
    (solidAngle (unitLens (rayPoint (triangleConeNormal2 x y z))
      (rayPoint triangleConeNormal3) 0)).toReal =
      2*Real.pi+2*(solidAngle (canonicalSphericalTriangle x y z)).toReal := by
  have hn := triangle_support_nonzero x y z hx0 hx1 hy0 hy1 hz0 hz1
  have hh := solidAngle_three_lune_account (triangleConeNormal1 x y z)
    (triangleConeNormal2 x y z) triangleConeNormal3 hn.1 hn.2.1 hn.2.2
  rw [← canonicalSphericalTriangle_eq x y z hx0 hx1 hy0 hy1 hz0 hz1] at hh
  rw [triangleHemisphere_eq_unitCap _ hn.1,triangleHemisphere_eq_unitCap _ hn.2.1,
    triangleHemisphere_eq_unitCap _ hn.2.2] at hh
  exact hh

#print axioms triangle_support_norms
#print axioms triangle_unit_support_inner
#print axioms triangle_unit_support_arccos
#print axioms canonicalSphericalTriangle_lune_account

end Erdos1084.PaperBCompletion
