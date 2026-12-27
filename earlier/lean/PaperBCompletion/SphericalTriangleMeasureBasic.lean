import PaperBCompletion.SphericalTriangleMeasureGeometry
import Chain3D.PaperBSolidAngle
import Chain3D.PaperBCapConeCore
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Actual equator nullity, antipodal invariance, and the three-lune measure
account for the original Lebesgue-derived solidAngle. No lune area or
triangle/Girard area identity is a premise. -/

namespace Erdos1084.PaperBCompletion

open Set MeasureTheory Erdos1084.Chain3D.PaperB
open scoped Pointwise RealInnerProductSpace

theorem solidAngle_equator_zero (n : QuadPt) (hn : n ≠ 0) :
    solidAngle (triangleEquator n) = 0 := by
  let H : Submodule ℝ QuadPt := (ℝ ∙ n)ᗮ
  have hproper : H ≠ ⊤ := by
    intro hh
    have hm : n ∈ H := by rw [hh]; trivial
    have hi := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hm
    rw [real_inner_self_eq_norm_sq] at hi
    apply hn
    apply norm_eq_zero.mp
    nlinarith only [hi,norm_nonneg n]
  have hnull : volume (H : Set QuadPt) = 0 := Measure.addHaar_submodule volume H hproper
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' triangleEquator n) ⊆ (H : Set QuadPt) := by
    rintro p ⟨r,hr,v,⟨u,hu,rfl⟩,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    change ⟪r • (u : QuadPt),n⟫ = 0
    rw [real_inner_smul_left]
    change ⟪(u : QuadPt),n⟫ = 0 at hu
    rw [hu,mul_zero]
  have hc := measure_mono_null hsub hnull
  rw [solidAngle,(volume : Measure QuadPt).toSphere_apply' (triangleEquator_isClosed n).measurableSet,hc,mul_zero]

theorem triangleSphereNeg_continuous : Continuous triangleSphereNeg := by
  unfold triangleSphereNeg
  exact (continuous_subtype_val.neg).subtype_mk _

theorem triangle_radial_cone_neg (D : Set TriangleMeasureDirections) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (triangleSphereNeg ⁻¹' D)) =
      (fun p : QuadPt => -p) ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' D)) := by
  ext p
  constructor
  · rintro ⟨r,hr,v,⟨u,hu,rfl⟩,rfl⟩
    refine ⟨r,hr,-(u : QuadPt),⟨triangleSphereNeg u,hu,rfl⟩,?_⟩
    simp only [smul_neg]
  · rintro ⟨r,hr,v,⟨u,hu,rfl⟩,he⟩
    have hm : triangleSphereNeg u ∈ triangleSphereNeg ⁻¹' D := by
      change triangleSphereNeg (triangleSphereNeg u) ∈ D
      rw [triangleSphereNeg_involutive u]
      exact hu
    refine ⟨r,hr,-(u : QuadPt),⟨triangleSphereNeg u,hm,rfl⟩,?_⟩
    have hh := congrArg (fun w : QuadPt => -w) he
    simpa only [neg_neg,smul_neg] using hh

/-- Invariance is proved on the actual radial cones using Euclidean volume. -/
theorem solidAngle_neg_preimage (D : Set TriangleMeasureDirections) (hD : MeasurableSet D) :
    solidAngle (triangleSphereNeg ⁻¹' D) = solidAngle D := by
  have hpre := hD.preimage triangleSphereNeg_continuous.measurable
  rw [solidAngle,(volume : Measure QuadPt).toSphere_apply' hpre,
    (volume : Measure QuadPt).toSphere_apply' hD,triangle_radial_cone_neg]
  congr 1
  let e : QuadPt ≃ₗᵢ[ℝ] QuadPt := LinearIsometryEquiv.neg ℝ
  exact e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _

/-- Majority of any three genuine hemispheres has actual solid angle 2pi.
The equator exceptions are proved null, rather than discarded as empty. -/
theorem solidAngle_majority_real (a b c : QuadPt) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (solidAngle (hemisphereMajority (triangleHemisphere a) (triangleHemisphere b)
      (triangleHemisphere c))).toReal = 2*Real.pi := by
  let R := hemisphereMajority (triangleHemisphere a) (triangleHemisphere b) (triangleHemisphere c)
  have hA := (triangleHemisphere_isClosed a).measurableSet
  have hB := (triangleHemisphere_isClosed b).measurableSet
  have hC := (triangleHemisphere_isClosed c).measurableSet
  have hR : MeasurableSet R := ((hA.inter hB).union (hA.inter hC)).union (hB.inter hC)
  have hna : ∀ᵐ (p : TriangleMeasureDirections) ∂solidAngle, ⟪(p : QuadPt),a⟫ ≠ 0 := by
    apply ae_iff.mpr
    simpa only [triangleEquator,not_ne_iff] using solidAngle_equator_zero a ha
  have hnb : ∀ᵐ (p : TriangleMeasureDirections) ∂solidAngle, ⟪(p : QuadPt),b⟫ ≠ 0 := by
    apply ae_iff.mpr
    simpa only [triangleEquator,not_ne_iff] using solidAngle_equator_zero b hb
  have hnc : ∀ᵐ (p : TriangleMeasureDirections) ∂solidAngle, ⟪(p : QuadPt),c⟫ ≠ 0 := by
    apply ae_iff.mpr
    simpa only [triangleEquator,not_ne_iff] using solidAngle_equator_zero c hc
  have he : triangleSphereNeg ⁻¹' R =ᵐ[solidAngle] Rᶜ := by
    filter_upwards [hna,hnb,hnc] with p hpa hpb hpc
    exact (hemisphere_majority_complement _ _ _ triangleSphereNeg p
      (triangleHemisphere_neg_flip a p hpa) (triangleHemisphere_neg_flip b p hpb)
      (triangleHemisphere_neg_flip c p hpc))
  have hs : solidAngle R = solidAngle Rᶜ :=
    (solidAngle_neg_preimage R hR).symm.trans (measure_congr he)
  have hu := finite_measure_union_real solidAngle R Rᶜ hR.compl
  rw [union_compl_self,inter_compl_self,measure_empty,ENNReal.toReal_zero,← hs] at hu
  have ht : (solidAngle univ).toReal = 4*Real.pi := solidAngle_real_univ
  change (solidAngle R).toReal = 2*Real.pi
  linarith only [hu,ht]

/-- An actual finite solid-angle account: the only missing Girard input is
evaluation of the three actual hemisphere intersections as lunes. -/
theorem solidAngle_three_lune_account (a b c : QuadPt) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (solidAngle (triangleHemisphere a ∩ triangleHemisphere b)).toReal+
      (solidAngle (triangleHemisphere a ∩ triangleHemisphere c)).toReal+
      (solidAngle (triangleHemisphere b ∩ triangleHemisphere c)).toReal =
      2*Real.pi+2*(solidAngle (hemisphereTriple (triangleHemisphere a)
        (triangleHemisphere b) (triangleHemisphere c))).toReal := by
  have hh := hemisphere_pair_measure_real solidAngle (triangleHemisphere a)
    (triangleHemisphere b) (triangleHemisphere c)
    (triangleHemisphere_isClosed a).measurableSet (triangleHemisphere_isClosed b).measurableSet
    (triangleHemisphere_isClosed c).measurableSet
  rw [solidAngle_majority_real a b c ha hb hc] at hh
  exact hh

#print axioms solidAngle_equator_zero
#print axioms solidAngle_neg_preimage
#print axioms solidAngle_majority_real
#print axioms solidAngle_three_lune_account

end Erdos1084.PaperBCompletion
