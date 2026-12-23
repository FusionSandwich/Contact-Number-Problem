import PaperBCompletion.SphericalTriangleMeasureBasic

/-! Actual angular measure and actual positive cones under arbitrary orthogonal
maps. This is genuine transport, with no triangle-area admission premise. -/

namespace Erdos1084.PaperBCompletion

open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped Pointwise RealInnerProductSpace

noncomputable def triangleSphereMap (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) (p : TriangleMeasureDirections) :
    TriangleMeasureDirections :=
  ⟨e (p : QuadPt),by
    rw [Metric.mem_sphere,dist_zero_right,e.norm_map]
    simpa only [Metric.mem_sphere,dist_zero_right] using p.property⟩

theorem triangleSphereMap_continuous (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) : Continuous (triangleSphereMap e) := by
  unfold triangleSphereMap
  exact (e.continuous.comp continuous_subtype_val).subtype_mk _

theorem triangleSphereMap_apply_symm (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) (p : TriangleMeasureDirections) :
    triangleSphereMap e (triangleSphereMap e.symm p) = p := by
  apply Subtype.ext
  exact e.apply_symm_apply _

theorem triangle_radial_cone_isometry (e : QuadPt ≃ₗᵢ[ℝ] QuadPt)
    (D : Set TriangleMeasureDirections) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (triangleSphereMap e ⁻¹' D)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' D)) := by
  ext p
  constructor
  · rintro ⟨r,hr,v,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨r,hr,e (u : QuadPt),⟨triangleSphereMap e u,hu,rfl⟩,?_⟩
    exact (e.map_smul r (u : QuadPt)).symm
  · rintro ⟨r,hr,v,⟨u,hu,rfl⟩,he⟩
    have hm : triangleSphereMap e.symm u ∈ triangleSphereMap e ⁻¹' D := by
      change triangleSphereMap e (triangleSphereMap e.symm u) ∈ D
      rw [triangleSphereMap_apply_symm]
      exact hu
    refine ⟨r,hr,e.symm (u : QuadPt),⟨triangleSphereMap e.symm u,hm,rfl⟩,?_⟩
    have hh := congrArg (fun w : QuadPt => e.symm w) he
    simpa only [e.symm.map_smul,e.symm_apply_apply] using hh

theorem solidAngle_isometry_preimage (e : QuadPt ≃ₗᵢ[ℝ] QuadPt)
    (D : Set TriangleMeasureDirections) (hD : MeasurableSet D) :
    solidAngle (triangleSphereMap e ⁻¹' D) = solidAngle D := by
  have hpre := hD.preimage (triangleSphereMap_continuous e).measurable
  rw [solidAngle,(volume : Measure QuadPt).toSphere_apply' hpre,
    (volume : Measure QuadPt).toSphere_apply' hD,triangle_radial_cone_isometry]
  congr 1
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

def sphericalMinorTriangle (a b c : QuadPt) : Set TriangleMeasureDirections :=
  {p | (p : QuadPt) ∈ triangleRayCone a b c}

theorem triangleRayCone_isometry_preimage (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) (a b c : QuadPt) :
    e ⁻¹' triangleRayCone (e a) (e b) (e c) = triangleRayCone a b c := by
  ext p
  change (∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
    e p = A • e a+B • e b+C • e c) ↔
    (∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ p = A • a+B • b+C • c)
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,he⟩
    refine ⟨A,B,C,hA,hB,hC,?_⟩
    have hh := congrArg (fun w : QuadPt => e.symm w) he
    simpa only [e.symm.map_add,e.symm.map_smul,e.symm_apply_apply] using hh
  · rintro ⟨A,B,C,hA,hB,hC,he⟩
    refine ⟨A,B,C,hA,hB,hC,?_⟩
    have hh := congrArg (fun w : QuadPt => e w) he
    simpa only [e.map_add,e.map_smul] using hh

theorem sphericalMinorTriangle_isometry_preimage (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) (a b c : QuadPt) :
    triangleSphereMap e ⁻¹' sphericalMinorTriangle (e a) (e b) (e c) = sphericalMinorTriangle a b c := by
  ext p
  have hh := Set.ext_iff.mp (triangleRayCone_isometry_preimage e a b c) (p : QuadPt)
  exact hh

theorem solidAngle_sphericalMinorTriangle_map (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) (a b c : QuadPt)
    (hM : MeasurableSet (sphericalMinorTriangle a b c)) :
    solidAngle (sphericalMinorTriangle (e a) (e b) (e c)) = solidAngle (sphericalMinorTriangle a b c) := by
  have he : sphericalMinorTriangle (e a) (e b) (e c) =
      triangleSphereMap e.symm ⁻¹' sphericalMinorTriangle a b c := by
    have hh := sphericalMinorTriangle_isometry_preimage e.symm (e a) (e b) (e c)
    simpa only [e.symm_apply_apply] using hh.symm
  have ht : MeasurableSet (sphericalMinorTriangle (e a) (e b) (e c)) := by
    rw [he]
    exact hM.preimage (triangleSphereMap_continuous e.symm).measurable
  have hh := solidAngle_isometry_preimage e (sphericalMinorTriangle (e a) (e b) (e c)) ht
  rw [sphericalMinorTriangle_isometry_preimage] at hh
  exact hh.symm

theorem solidAngle_canonicalTriangle_map (e : QuadPt ≃ₗᵢ[ℝ] QuadPt) (x y z : ℝ)
    (hx0 : (1/3 : ℝ) ≤ x) (hx1 : x ≤ 1/2)
    (hy0 : (1/3 : ℝ) ≤ y) (hy1 : y ≤ 1/2)
    (hz0 : (1/3 : ℝ) ≤ z) (hz1 : z ≤ 1/2) :
    solidAngle (sphericalMinorTriangle (e (quadCoord 1 0 0)) (e (quadDiagonal z)) (e (quadTip x y 1 z))) =
      solidAngle (canonicalSphericalTriangle x y z) := by
  exact solidAngle_sphericalMinorTriangle_map e _ _ _
    (canonicalSphericalTriangle_isClosed x y z hx0 hx1 hy0 hy1 hz0 hz1).measurableSet

#print axioms solidAngle_isometry_preimage
#print axioms triangleRayCone_isometry_preimage
#print axioms solidAngle_canonicalTriangle_map

end Erdos1084.PaperBCompletion
