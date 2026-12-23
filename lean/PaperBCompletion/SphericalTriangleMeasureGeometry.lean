import PaperBCompletion.TriangleArea
import PaperBCompletion.QuadrilateralRegistration
import PaperBCompletion.SphericalTriangleMeasureAccounting

/-! Actual canonical minor cones and their three supporting hemispheres.
No spherical area or Girard conclusion is assumed. -/

namespace Erdos1084.PaperBCompletion

open Set
open scoped RealInnerProductSpace

noncomputable abbrev TriangleMeasureDirections := Metric.sphere (0 : QuadPt) 1

def triangleRayCone (a b c : QuadPt) : Set QuadPt :=
  {p | ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ p = A • a+B • b+C • c}

noncomputable def triangleConeNormal1 (x y z : ℝ) : QuadPt :=
  quadCoord (quadDen z*Real.sqrt (quadGram x y z))
    (-z*Real.sqrt (quadGram x y z)) (z*y-x)
noncomputable def triangleConeNormal2 (x y z : ℝ) : QuadPt :=
  quadCoord 0 (Real.sqrt (quadGram x y z)) (x*z-y)
noncomputable def triangleConeNormal3 : QuadPt := quadCoord 0 0 1

def triangleHemisphere (n : QuadPt) : Set TriangleMeasureDirections :=
  {p | 0 ≤ ⟪(p : QuadPt),n⟫}
def triangleEquator (n : QuadPt) : Set TriangleMeasureDirections :=
  {p | ⟪(p : QuadPt),n⟫ = 0}

theorem triangleHemisphere_isClosed (n : QuadPt) : IsClosed (triangleHemisphere n) :=
  isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
theorem triangleEquator_isClosed (n : QuadPt) : IsClosed (triangleEquator n) :=
  isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const

noncomputable def triangleConeCoeffA (x y z : ℝ) (p : QuadPt) : ℝ :=
  ⟪triangleConeNormal1 x y z,p⟫/(quadDen z*Real.sqrt (quadGram x y z))
noncomputable def triangleConeCoeffB (x y z : ℝ) (p : QuadPt) : ℝ :=
  ⟪triangleConeNormal2 x y z,p⟫/(quadDen z*Real.sqrt (quadGram x y z))
noncomputable def triangleConeCoeffC (x y z : ℝ) (p : QuadPt) : ℝ :=
  (quadDen z/Real.sqrt (quadGram x y z))*p 2

theorem triangleCone_reconstruct (x y z : ℝ) (p : QuadPt)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    p = triangleConeCoeffA x y z p • quadCoord 1 0 0+
      triangleConeCoeffB x y z p • quadDiagonal z+
      triangleConeCoeffC x y z p • quadTip x y 1 z := by
  have hd := quadDen_sq z hz0 hz1
  have hdne := (quadDen_pos z hz0 hz1).ne'
  have hrne := (Real.sqrt_pos.2 hG).ne'
  unfold triangleConeCoeffA triangleConeCoeffB triangleConeCoeffC triangleConeNormal1 triangleConeNormal2
  rw [quadCoord_inner_point,quadCoord_inner_point]
  ext i
  fin_cases i <;>
    simp [quadDiagonal,quadTip,quadCoord,PiLp.single_apply] <;>
    field_simp [hdne,hrne] <;> ring_nf <;> simp only [hd] <;> ring

theorem triangleConeNormal1_basis (x y z : ℝ) (hz0 : -1 < z) (hz1 : z < 1) :
    ⟪triangleConeNormal1 x y z,quadCoord 1 0 0⟫ = quadDen z*Real.sqrt (quadGram x y z) ∧
    ⟪triangleConeNormal1 x y z,quadDiagonal z⟫ = 0 ∧
    ⟪triangleConeNormal1 x y z,quadTip x y 1 z⟫ = 0 := by
  have hd := quadDen_sq z hz0 hz1
  have hdne := (quadDen_pos z hz0 hz1).ne'
  unfold triangleConeNormal1 quadDiagonal quadTip
  simp only [quadCoord_inner,mul_one,mul_zero,add_zero,one_mul]
  constructor
  · trivial
  constructor
  · ring
  · field_simp [hdne]
    ring_nf
    simp only [hd]
    ring

theorem triangleConeNormal2_basis (x y z : ℝ) (hz0 : -1 < z) (hz1 : z < 1) :
    ⟪triangleConeNormal2 x y z,quadCoord 1 0 0⟫ = 0 ∧
    ⟪triangleConeNormal2 x y z,quadDiagonal z⟫ = quadDen z*Real.sqrt (quadGram x y z) ∧
    ⟪triangleConeNormal2 x y z,quadTip x y 1 z⟫ = 0 := by
  have hdne := (quadDen_pos z hz0 hz1).ne'
  unfold triangleConeNormal2 quadDiagonal quadTip
  simp only [quadCoord_inner,mul_one,mul_zero,add_zero,zero_add,one_mul,zero_mul]
  constructor
  · trivial
  constructor
  · ring
  · field_simp [hdne]
    ring

theorem triangleConeNormal3_basis (x y z : ℝ) :
    ⟪triangleConeNormal3,quadCoord 1 0 0⟫ = 0 ∧
    ⟪triangleConeNormal3,quadDiagonal z⟫ = 0 ∧
    ⟪triangleConeNormal3,quadTip x y 1 z⟫ = Real.sqrt (quadGram x y z)/quadDen z := by
  unfold triangleConeNormal3 quadDiagonal quadTip
  simp only [quadCoord_inner]
  constructor
  · ring
  constructor
  · ring
  · ring

/-- The actual positive cone is exactly the intersection of three supporting
halfspaces. Coefficients and all nonzero/sign conditions are constructed. -/
theorem triangleRayCone_eq_halfspaces (x y z : ℝ)
    (hz0 : -1 < z) (hz1 : z < 1) (hG : 0 < quadGram x y z) :
    triangleRayCone (quadCoord 1 0 0) (quadDiagonal z) (quadTip x y 1 z) =
      {p | 0 ≤ ⟪p,triangleConeNormal1 x y z⟫ ∧
        0 ≤ ⟪p,triangleConeNormal2 x y z⟫ ∧ 0 ≤ ⟪p,triangleConeNormal3⟫} := by
  have hd := quadDen_pos z hz0 hz1
  have hr := Real.sqrt_pos.2 hG
  have h1 := triangleConeNormal1_basis x y z hz0 hz1
  have h2 := triangleConeNormal2_basis x y z hz0 hz1
  have h3 := triangleConeNormal3_basis x y z
  ext p
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,rfl⟩
    simp only [mem_setOf_eq]
    rw [real_inner_comm (triangleConeNormal1 x y z) _,
      real_inner_comm (triangleConeNormal2 x y z) _,real_inner_comm triangleConeNormal3 _]
    simp only [inner_add_right,real_inner_smul_right,h1.1,h1.2.1,h1.2.2,
      h2.1,h2.2.1,h2.2.2,h3.1,h3.2.1,h3.2.2,mul_zero,add_zero,zero_add]
    exact ⟨mul_nonneg hA (mul_nonneg hd.le hr.le),
      mul_nonneg hB (mul_nonneg hd.le hr.le),mul_nonneg hC (div_nonneg hr.le hd.le)⟩
  · intro hp
    have hA : 0 ≤ triangleConeCoeffA x y z p := by
      unfold triangleConeCoeffA
      rw [real_inner_comm]
      exact div_nonneg hp.1 (mul_nonneg hd.le hr.le)
    have hB : 0 ≤ triangleConeCoeffB x y z p := by
      unfold triangleConeCoeffB
      rw [real_inner_comm]
      exact div_nonneg hp.2.1 (mul_nonneg hd.le hr.le)
    have hp2 : 0 ≤ p 2 := by
      have hh := hp.2.2
      rw [real_inner_comm,triangleConeNormal3,quadCoord_inner_point] at hh
      simpa using hh
    exact ⟨triangleConeCoeffA x y z p,triangleConeCoeffB x y z p,triangleConeCoeffC x y z p,
      hA,hB,mul_nonneg (div_nonneg hd.le hr.le) hp2,triangleCone_reconstruct x y z p hz0 hz1 hG⟩

def canonicalSphericalTriangle (x y z : ℝ) : Set TriangleMeasureDirections :=
  {p | (p : QuadPt) ∈ triangleRayCone (quadCoord 1 0 0) (quadDiagonal z) (quadTip x y 1 z)}

theorem canonicalSphericalTriangle_eq (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    canonicalSphericalTriangle x y z = hemisphereTriple
      (triangleHemisphere (triangleConeNormal1 x y z))
      (triangleHemisphere (triangleConeNormal2 x y z)) (triangleHemisphere triangleConeNormal3) := by
  have hG : 0 < quadGram x y z := by
    have hh := triangle_cube_gram_lower x y z hx0 hx1 hy0 hy1 hz0 hz1
    linarith only [hh]
  have hcone := triangleRayCone_eq_halfspaces x y z (by linarith only [hz0])
    (by linarith only [hz1]) hG
  ext p
  simp only [canonicalSphericalTriangle,hcone,hemisphereTriple,triangleHemisphere,
    mem_setOf_eq,mem_inter_iff]
  tauto

theorem canonicalSphericalTriangle_isClosed (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    IsClosed (canonicalSphericalTriangle x y z) := by
  rw [canonicalSphericalTriangle_eq x y z hx0 hx1 hy0 hy1 hz0 hz1]
  exact ((triangleHemisphere_isClosed _).inter (triangleHemisphere_isClosed _)).inter
    (triangleHemisphere_isClosed _)

def triangleSphereNeg (p : TriangleMeasureDirections) : TriangleMeasureDirections :=
  ⟨-(p : QuadPt),by simpa only [Metric.mem_sphere,dist_zero_right,norm_neg] using p.property⟩

theorem triangleSphereNeg_involutive : Function.Involutive triangleSphereNeg := by
  intro p
  apply Subtype.ext
  exact neg_neg _

theorem triangleHemisphere_neg_flip (n : QuadPt) (p : TriangleMeasureDirections)
    (hp : ⟪(p : QuadPt),n⟫ ≠ 0) :
    triangleSphereNeg p ∈ triangleHemisphere n ↔ p ∉ triangleHemisphere n := by
  change 0 ≤ ⟪-(p : QuadPt),n⟫ ↔ ¬0 ≤ ⟪(p : QuadPt),n⟫
  rw [inner_neg_left]
  constructor
  · intro hh hpos
    apply hp
    linarith only [hh,hpos]
  · intro hh
    have hlt := lt_of_not_ge hh
    linarith only [hlt]

#print axioms triangleCone_reconstruct
#print axioms triangleRayCone_eq_halfspaces
#print axioms canonicalSphericalTriangle_eq
#print axioms canonicalSphericalTriangle_isClosed
#print axioms triangleHemisphere_neg_flip

end Erdos1084.PaperBCompletion
