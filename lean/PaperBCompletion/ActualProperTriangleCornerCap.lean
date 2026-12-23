import PaperBCompletion.ActualProperTriangleCornerCapCanonical

/-! True measured local corner caps of ANY actual proper refinement
triangle. Every threshold, registration, angular branch and area is derived. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D Erdos1084.Chain3D.PaperB Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 400000

theorem actual_proper_triangle_corner_cap_area {a b c : Pt} (h : ActualProperConeTriangle a b c) :
    ∃c0 : ℝ,0<c0 ∧ c0<1 ∧ ∀d : ℝ,c0≤d → d≤1 →
      solidAngle.real (unitCap a d ∩ sphericalMinorTriangle a b c)=
        (1-d)*actualTriangleAngle a b c := by
  obtain ⟨hab,hac,hbc⟩ := actual_proper_triangle_cosine_bounds h
  have hx : 0<1-⟪a,c⟫^2 := by nlinarith only [hac.1,hac.2]
  have hz0 : (-1:ℝ)<⟪a,b⟫ := by linarith only [hab.1]
  have hG := actual_proper_triangle_gram_pos h
  obtain ⟨e,he0,he1,he2⟩ := exists_actual_triangle_registration a b c h.norm_a h.norm_b h.norm_c
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ hz0 hab.2 rfl rfl rfl
  have ha0 : e.symm a=quadCoord 1 0 0 := by
    have K := congrArg (fun p : Pt=>e.symm p) he0
    simpa only [e.symm_apply_apply] using K.symm
  have hb0 : e.symm b=quadDiagonal ⟪a,b⟫ := by
    have K := congrArg (fun p : Pt=>e.symm p) he1
    simpa only [e.symm_apply_apply] using K.symm
  have hc0 : e.symm c=quadTip ⟪a,c⟫ ⟪b,c⟫ 1 ⟪a,b⟫ := by
    have K := congrArg (fun p : Pt=>e.symm p) he2
    simpa only [e.symm_apply_apply] using K.symm
  have hcone : triangleSphereMap e.symm ⁻¹' canonicalSphericalTriangle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫=
      sphericalMinorTriangle a b c := by
    have H := sphericalMinorTriangle_isometry_preimage e.symm a b c
    rwa [ha0,hb0,hc0] at H
  have hclosed : IsClosed (canonicalSphericalTriangle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫) := by
    rw [canonicalSphericalTriangle_general_eq _ _ _ hz0 hab.2 hG]
    exact ((triangleHemisphere_isClosed _).inter (triangleHemisphere_isClosed _)).inter
      (triangleHemisphere_isClosed _)
  have hangle : actualTriangleAngle a b c=triangleCornerAngle ⟪b,c⟫ ⟪a,c⟫ ⟪a,b⟫ := by
    rw [actual_unit_triangle_angle_eq_corner a b c h.norm_a h.norm_b h.norm_c,
      triangleCornerAngle_swap_spokes]
  obtain ⟨c0,hc0pos,hc0one,Harea⟩ := exists_canonical_triangle_corner_cap_area
    ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫ hx hz0 hab.2 hG
  refine ⟨c0,hc0pos,hc0one,?_⟩
  intro d hd hd1
  let K : Set UnitDirections := {p:UnitDirections|d≤(p:Pt) 0} ∩
    canonicalSphericalTriangle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫
  have hM : MeasurableSet K := by
    have hcap : ({p:UnitDirections|d≤(p:Pt) 0})=
        unitCap (EuclideanSpace.single 0 1) d := by
      ext p
      simp [unitCap,EuclideanSpace.inner_single_right]
    change MeasurableSet ({p:UnitDirections|d≤(p:Pt) 0} ∩
      canonicalSphericalTriangle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫)
    rw [hcap]
    exact (unitCap_isClosed _ _).measurableSet.inter hclosed.measurableSet
  have hset : unitCap a d ∩ sphericalMinorTriangle a b c=triangleSphereMap e.symm ⁻¹' K := by
    ext p
    have hv : (e.symm (p:Pt)) 0=⟪(p:Pt),a⟫ := by
      have J := e.inner_map_map (quadCoord 1 0 0) (e.symm (p:Pt))
      rw [he0,e.apply_symm_apply,quadCoord_inner_point] at J
      have J' : ⟪a,(p:Pt)⟫=(e.symm (p:Pt)) 0 := by simpa only [one_mul,zero_mul,add_zero] using J
      exact J'.symm.trans (real_inner_comm (p:Pt) a)
    have H := Set.ext_iff.mp hcone p
    change (d≤⟪(p:Pt),a⟫ ∧ p∈sphericalMinorTriangle a b c) ↔
      (d≤(e.symm (p:Pt)) 0 ∧ triangleSphereMap e.symm p∈canonicalSphericalTriangle ⟪a,c⟫ ⟪b,c⟫ ⟪a,b⟫)
    rw [hv]
    exact and_congr Iff.rfl H.symm
  calc
    solidAngle.real (unitCap a d ∩ sphericalMinorTriangle a b c)=solidAngle.real K := by
      rw [hset]
      exact congrArg ENNReal.toReal (solidAngle_isometry_preimage e.symm K hM)
    _=(1-d)*triangleCornerAngle ⟪b,c⟫ ⟪a,c⟫ ⟪a,b⟫ := Harea d hd hd1
    _=(1-d)*actualTriangleAngle a b c := by rw [hangle]

#print axioms actual_proper_triangle_corner_cap_area
end
end Erdos1084.PaperBCompletion
