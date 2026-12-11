import PaperBCompletion.SphericalTriangleMeasureIsometry
import PaperBCompletion.QuadrilateralActualRegistration

/-! Arbitrary genuine unit-ray triangles are registered to the canonical
positive tip by an actual orthogonal map, without a supplied registration. -/

namespace Erdos1084.PaperBCompletion

open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace

theorem exists_actual_triangle_registration (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (x y z : ℝ) (hz0 : -1 < z) (hz1 : z < 1)
    (hab : ⟪a,b⟫ = z) (hac : ⟪a,c⟫ = x) (hbc : ⟪b,c⟫ = y) :
    ∃ e : QuadPt ≃ₗᵢ[ℝ] QuadPt,
      e (quadCoord 1 0 0) = a ∧ e (quadDiagonal z) = b ∧ e (quadTip x y 1 z) = c := by
  obtain ⟨e,he0,he1,hG,hH,hC,hD⟩ := exists_actual_quad_registration a b c c
    ha hb hc hc x y x y z hz0 hz1 hab hac hbc hac hbc
  rcases hC with hC | hC
  · exact ⟨e,he0,he1,hC⟩
  · refine ⟨quadNormalReflection.trans e,?_,?_,?_⟩
    · change e (quadNormalReflection (quadCoord 1 0 0)) = a
      rw [quadNormalReflection_coord]
      simpa using he0
    · change e (quadNormalReflection (quadDiagonal z)) = b
      unfold quadDiagonal
      rw [quadNormalReflection_coord]
      unfold quadDiagonal at he1
      simpa using he1
    · change e (quadNormalReflection (quadTip x y 1 z)) = c
      rw [quadNormalReflection_tip]
      exact hC

/-- Exact measure transport for ANY actual legal short triangle, not only
the canonical coordinate fixture. All registration is constructed. -/
theorem actualSphericalTriangle_measure_transport (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab0 : (1/3 : ℝ) ≤ ⟪a,b⟫) (hab1 : ⟪a,b⟫ ≤ 1/2)
    (hac0 : (1/3 : ℝ) ≤ ⟪a,c⟫) (hac1 : ⟪a,c⟫ ≤ 1/2)
    (hbc0 : (1/3 : ℝ) ≤ ⟪b,c⟫) (hbc1 : ⟪b,c⟫ ≤ 1/2) :
    solidAngle (sphericalMinorTriangle a b c) =
      solidAngle (canonicalSphericalTriangle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫) := by
  obtain ⟨e,he0,he1,he2⟩ := exists_actual_triangle_registration a b c ha hb hc
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ (by linarith only [hab0]) (by linarith only [hab1]) rfl rfl rfl
  have hh := solidAngle_canonicalTriangle_map e ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫
    hac0 hac1 hbc0 hbc1 hab0 hab1
  rw [he0,he1,he2] at hh
  exact hh

theorem actualSphericalTriangle_isClosed (a b c : QuadPt)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab0 : (1/3 : ℝ) ≤ ⟪a,b⟫) (hab1 : ⟪a,b⟫ ≤ 1/2)
    (hac0 : (1/3 : ℝ) ≤ ⟪a,c⟫) (hac1 : ⟪a,c⟫ ≤ 1/2)
    (hbc0 : (1/3 : ℝ) ≤ ⟪b,c⟫) (hbc1 : ⟪b,c⟫ ≤ 1/2) :
    IsClosed (sphericalMinorTriangle a b c) := by
  obtain ⟨e,he0,he1,he2⟩ := exists_actual_triangle_registration a b c ha hb hc
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ (by linarith only [hab0]) (by linarith only [hab1]) rfl rfl rfl
  have ha' : e.symm a = quadCoord 1 0 0 := by
    have hh := congrArg (fun p : QuadPt => e.symm p) he0
    simpa only [e.symm_apply_apply] using hh.symm
  have hb' : e.symm b = quadDiagonal ⟪a,b⟫ := by
    have hh := congrArg (fun p : QuadPt => e.symm p) he1
    simpa only [e.symm_apply_apply] using hh.symm
  have hc' : e.symm c = quadTip ⟪a,c⟫ ⟪b,c⟫ 1 ⟪a,b⟫ := by
    have hh := congrArg (fun p : QuadPt => e.symm p) he2
    simpa only [e.symm_apply_apply] using hh.symm
  have hh := sphericalMinorTriangle_isometry_preimage e.symm a b c
  rw [ha',hb',hc'] at hh
  rw [← hh]
  exact (canonicalSphericalTriangle_isClosed ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫
    hac0 hac1 hbc0 hbc1 hab0 hab1).preimage (triangleSphereMap_continuous e.symm)

#print axioms exists_actual_triangle_registration
#print axioms actualSphericalTriangle_measure_transport
#print axioms actualSphericalTriangle_isClosed

end Erdos1084.PaperBCompletion
