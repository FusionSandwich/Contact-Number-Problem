import PaperBCompletion.QuadrilateralSameSign
import PaperBCompletion.QuadrilateralCanonicalFloor
import PaperBCompletion.TriangleIsosceles

/-!
# Actual four-ray registration without a supplied convex separator

Both long diagonal conditions exclude equal tip signs by the derived
4/9 gap. A genuine Householder reflection fixes the common diagonal and
reverses the normal coordinate when needed. The resulting actual-point
area-formula floor has no registration, endpoint or floor premise.
-/

namespace Erdos1084.PaperBCompletion

open scoped RealInnerProductSpace

theorem exists_actual_opposite_registration (a b c d : QuadPt)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ)≤x) (hx1 : x≤1/2)
    (hy0 : (1/3 : ℝ)≤y) (hy1 : y≤1/2)
    (hu0 : (1/3 : ℝ)≤u) (hu1 : u≤1/2)
    (hv0 : (1/3 : ℝ)≤v) (hv1 : v≤1/2)
    (hz : z≤1/3) (hab : ⟪a,b⟫=z)
    (hac : ⟪a,c⟫=x) (hbc : ⟪b,c⟫=y)
    (had : ⟪a,d⟫=u) (hbd : ⟪b,d⟫=v) (hcd : ⟪c,d⟫≤(1/3 : ℝ)) :
    ∃ e : QuadPt ≃ₗᵢ[ℝ] QuadPt,
      e (quadCoord 1 0 0)=a ∧ e (quadDiagonal z)=b ∧
      0≤quadGram x y z ∧ 0≤quadGram u v z ∧
      ((e (quadTip x y 1 z)=c ∧ e (quadTip u v (-1) z)=d) ∨
       (e (quadTip x y (-1) z)=c ∧ e (quadTip u v 1 z)=d)) := by
  have hz0 : -1<z := by
    rw [← hab]
    apply actual_shared_cap_nonantipodal c a b ha hb
    rw [real_inner_comm a c,hac,real_inner_comm b c,hbc]
    linarith only [hx0,hy0]
  obtain ⟨e,he0,he1,hG,hH,hC,hD⟩ := exists_actual_quad_registration a b c d
    ha hb hc hd x y u v z hz0 (by linarith only [hz]) hab hac hbc had hbd
  have hgap := canonical_same_sign_inner_ge x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz0 hz
  refine ⟨e,he0,he1,hG,hH,?_⟩
  rcases hC with hC | hC <;> rcases hD with hD | hD
  · have hm := e.inner_map_map (quadTip x y 1 z) (quadTip u v 1 z)
    rw [hC,hD] at hm
    rw [← hm] at hgap
    linarith only [hgap,hcd]
  · exact Or.inl ⟨hC,hD⟩
  · exact Or.inr ⟨hC,hD⟩
  · have hm := e.inner_map_map (quadTip x y (-1) z) (quadTip u v (-1) z)
    rw [hC,hD] at hm
    rw [← canonical_negative_sign_inner_eq x y u v z,← hm] at hgap
    linarith only [hgap,hcd]

noncomputable def quadNormalReflection : QuadPt ≃ₗᵢ[ℝ] QuadPt :=
  Submodule.reflection (ℝ ∙ (EuclideanSpace.single 2 1 : QuadPt))ᗮ

theorem quadNormalReflection_e0 :
    quadNormalReflection (EuclideanSpace.single 0 1)=EuclideanSpace.single 0 1 := by
  unfold quadNormalReflection
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [EuclideanSpace.inner_single_left,PiLp.single_apply]

theorem quadNormalReflection_e1 :
    quadNormalReflection (EuclideanSpace.single 1 1)=EuclideanSpace.single 1 1 := by
  unfold quadNormalReflection
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [EuclideanSpace.inner_single_left,PiLp.single_apply]

theorem quadNormalReflection_e2 :
    quadNormalReflection (EuclideanSpace.single 2 1)=-(EuclideanSpace.single 2 1) :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg _

theorem quadNormalReflection_coord (x y z : ℝ) :
    quadNormalReflection (quadCoord x y z)=quadCoord x y (-z) := by
  simp only [quadCoord,map_add,map_smul,quadNormalReflection_e0,quadNormalReflection_e1,
    quadNormalReflection_e2,smul_neg,neg_smul]

theorem quadNormalReflection_tip (x y ε z : ℝ) :
    quadNormalReflection (quadTip x y ε z)=quadTip x y (-ε) z := by
  have hn : -(ε*Real.sqrt (quadGram x y z)/quadDen z)=
      (-ε)*Real.sqrt (quadGram x y z)/quadDen z := by ring
  unfold quadTip
  rw [quadNormalReflection_coord,hn]

theorem exists_actual_ordered_quad_registration (a b c d : QuadPt)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hd : ‖d‖=1)
    (x y u v z : ℝ)
    (hx0 : (1/3 : ℝ)≤x) (hx1 : x≤1/2)
    (hy0 : (1/3 : ℝ)≤y) (hy1 : y≤1/2)
    (hu0 : (1/3 : ℝ)≤u) (hu1 : u≤1/2)
    (hv0 : (1/3 : ℝ)≤v) (hv1 : v≤1/2)
    (hz : z≤1/3) (hab : ⟪a,b⟫=z)
    (hac : ⟪a,c⟫=x) (hbc : ⟪b,c⟫=y)
    (had : ⟪a,d⟫=u) (hbd : ⟪b,d⟫=v) (hcd : ⟪c,d⟫≤(1/3 : ℝ)) :
    ∃ e : QuadPt ≃ₗᵢ[ℝ] QuadPt,
      e (quadCoord 1 0 0)=a ∧ e (quadDiagonal z)=b ∧
      0≤quadGram x y z ∧ 0≤quadGram u v z ∧
      e (quadTip x y 1 z)=c ∧ e (quadTip u v (-1) z)=d := by
  obtain ⟨e,he0,he1,hG,hH,hcases⟩ := exists_actual_opposite_registration a b c d
    ha hb hc hd x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd
  rcases hcases with ⟨hC,hD⟩ | ⟨hC,hD⟩
  · exact ⟨e,he0,he1,hG,hH,hC,hD⟩
  · refine ⟨quadNormalReflection.trans e,?_,?_,hG,hH,?_,?_⟩
    · change e (quadNormalReflection (quadCoord 1 0 0))=a
      rw [quadNormalReflection_coord]
      simpa using he0
    · change e (quadNormalReflection (quadDiagonal z))=b
      unfold quadDiagonal
      rw [quadNormalReflection_coord]
      unfold quadDiagonal at he1
      simpa using he1
    · change e (quadNormalReflection (quadTip x y 1 z))=c
      rw [quadNormalReflection_tip]
      exact hC
    · change e (quadNormalReflection (quadTip u v (-1) z))=d
      rw [quadNormalReflection_tip]
      simpa using hD

/-- Actual four-unit-vector area-formula floor at the manuscript constant.
The coordinate registration and all analytical/floor steps are derived. -/
theorem actual_four_ray_quad_formula_floor (a b c d : QuadPt)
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
      quadTriangleArea x y z+quadTriangleArea u v z := by
  obtain ⟨e,he0,he1,hG,hH,hC,hD⟩ := exists_actual_ordered_quad_registration a b c d
    ha hb hc hd x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1 hz hab hac hbc had hbd hcd
  have hop : ⟪quadTip x y 1 z,quadTip u v (-1) z⟫≤(1/3 : ℝ) := by
    have hm := e.inner_map_map (quadTip x y 1 z) (quadTip u v (-1) z)
    rw [hC,hD] at hm
    rw [← hm]
    exact hcd
  have hf := canonical_quadrilateral_area_floor x y u v z hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
    hz hG hH hop
  change 2*quadTriangleArea (1/2) (1/2) (1/3)≤
    quadTriangleArea x y z+quadTriangleArea u v z at hf
  rw [triangleArea_isosceles_exact] at hf
  exact hf

#print axioms exists_actual_ordered_quad_registration
#print axioms actual_four_ray_quad_formula_floor

end Erdos1084.PaperBCompletion
