import PaperBCompletion.ActualProperConeSplitSignedVertices

/-! A cut vertex on an exposed old face comes from an edge of that face.
The strict crossing witnesses, positive actual normalization, and endpoint
membership are derived explicitly; arbitrary convenient new vertices are not
admitted. This is the cross-parent boundary-localization step. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem boundaryCut_norm_pos (L : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : 0≤⟪u,v⟫) (hop : L u*L v<0) :
    0<‖planeEdgeCutVector L u v‖ := by
  have hne : L u≠0 ∧ L v≠0 := mul_ne_zero_iff.mp hop.ne
  apply plane_two_nonnegative_norm_pos u v hu hv huv _ _ (abs_nonneg _) (abs_nonneg _)
  exact add_pos (abs_pos.mpr hne.2) (abs_pos.mpr hne.1)

theorem boundaryCut_support_nonneg (L M : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hMu : 0≤M u) (hMv : 0≤M v) : 0≤M (planeEdgeCutPoint L u v) := by
  change 0≤M (‖planeEdgeCutVector L u v‖⁻¹ • planeEdgeCutVector L u v)
  simp only [planeEdgeCutVector,map_smul,map_add,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (add_nonneg (mul_nonneg (abs_nonneg _) hMu) (mul_nonneg (abs_nonneg _) hMv))

theorem boundaryCut_support_zero (L M : Pt →ₗ[ℝ] ℝ) (u v : Pt)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : 0≤⟪u,v⟫) (hop : L u*L v<0)
    (hMu : 0≤M u) (hMv : 0≤M v) (hz : M (planeEdgeCutPoint L u v)=0) :
    M u=0 ∧ M v=0 := by
  have hn := boundaryCut_norm_pos L u v hu hv huv hop
  have hne : L u≠0 ∧ L v≠0 := mul_ne_zero_iff.mp hop.ne
  change M (‖planeEdgeCutVector L u v‖⁻¹ • planeEdgeCutVector L u v)=0 at hz
  rw [map_smul,smul_eq_mul] at hz
  have hraw : M (planeEdgeCutVector L u v)=0 :=
    (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hn.ne')
  simp only [planeEdgeCutVector,map_add,map_smul,smul_eq_mul] at hraw
  have h1 := mul_nonneg (abs_nonneg (L v)) hMu
  have h2 := mul_nonneg (abs_nonneg (L u)) hMv
  have hu0 : |L v| * M u=0 := by linarith
  have hv0 : |L u| * M v=0 := by linarith
  exact ⟨(mul_eq_zero.mp hu0).resolve_left (abs_pos.mpr hne.2).ne',
    (mul_eq_zero.mp hv0).resolve_left (abs_pos.mpr hne.1).ne'⟩

theorem boundaryCut_allowed_support_nonneg (L M : Pt →ₗ[ℝ] ℝ) (S : Set Pt)
    (hM : ∀u∈S,0≤M u) (p : Pt) (hp : p∈properConeAllowedSignedVertices L S) :
    0≤M p := by
  rcases hp with hp | ⟨u,hu,v,hv,hop,rfl⟩
  · exact hM p hp
  · exact boundaryCut_support_nonneg L M u v (hM u hu) (hM v hv)

theorem boundaryCut_allowed_localizes (L M : Pt →ₗ[ℝ] ℝ) (S : Set Pt)
    (hunit : ∀u∈S,‖u‖=1) (hinner : ∀u∈S,∀v∈S,0≤⟪u,v⟫)
    (hM : ∀u∈S,0≤M u) (p : Pt) (hp : p∈properConeAllowedSignedVertices L S)
    (hz : M p=0) :
    p∈properConeAllowedSignedVertices L (S∩{q | M q=0}) := by
  rcases hp with hp | ⟨u,hu,v,hv,hop,rfl⟩
  · exact Or.inl ⟨hp,hz⟩
  · obtain ⟨huz,hvz⟩ := boundaryCut_support_zero L M u v (hunit u hu) (hunit v hv)
      (hinner u hu v hv) hop (hM u hu) (hM v hv) hz
    exact Or.inr ⟨u,⟨hu,huz⟩,v,⟨hv,hvz⟩,hop,rfl⟩

#print axioms boundaryCut_support_zero
#print axioms boundaryCut_allowed_localizes
end
end Erdos1084.PaperBCompletion
