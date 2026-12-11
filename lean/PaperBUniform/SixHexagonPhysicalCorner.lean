import PaperBUniform.PhysicalHalfLens
import PaperBUniform.SixHexagonPhysicalBearing
import PaperBCompletion.ActualProperTriangleCornerCapCanonical

/-! Physical cap measure in a short triangle. Transport to the existing
canonical cap wedge gives an upper bound on the one-cap term. The
base-plane reflection and the bearing comparison put half the
two-cap lens inside the same triangle. -/
namespace Erdos1084.PaperBUniform

open Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace

noncomputable section

theorem short_triangle_physical_corner_and_side {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (t : ActualShortTriangle X o) :
    let a := contactStarRay t.a
    let b := contactStarRay t.b
    let c := contactStarRay t.c
    let d : ℝ := 100000/158731
    let D := actualShortTriangleClosed hX t
    solidAngle.real (D ∩ unitCap a d) ≤ (1-d)*actualTriangleAngle a b c ∧
      solidAngle.real (unitLens a b d)/2 ≤ solidAngle.real (D ∩ unitLens a b d) := by
  dsimp only
  let a := contactStarRay t.a
  let b := contactStarRay t.b
  let c := contactStarRay t.c
  let d : ℝ := 100000/158731
  let x := ⟪a,c⟫
  let y := ⟪b,c⟫
  let z := ⟪a,b⟫
  let D := actualShortTriangleClosed hX t
  have ha : ‖a‖ = 1 := contactStarRay_norm _
  have hb : ‖b‖ = 1 := contactStarRay_norm _
  have hc : ‖c‖ = 1 := contactStarRay_norm _
  have hx₀ : (1/3:ℝ) ≤ x := t.ac.2.le
  have hy₀ : (1/3:ℝ) ≤ y := t.bc.2.le
  have hz₀ : (1/3:ℝ) ≤ z := t.ab.2.le
  have hx₁ : x ≤ 1/2 := contactStarRay_inner_le_half hX _ _ t.ac.1
  have hy₁ : y ≤ 1/2 := contactStarRay_inner_le_half hX _ _ t.bc.1
  have hz₁ : z ≤ 1/2 := contactStarRay_inner_le_half hX _ _ t.ab.1
  have hzL : -1 < z := by linarith only [hz₀]
  have hzU : z < 1 := by linarith only [hz₁]
  have hxP : 0 < 1-x^2 := by
    nlinarith only [hx₀,hx₁,mul_pos
      (show 0 < 1-x by linarith only [hx₁]) (show 0 < 1+x by linarith only [hx₀])]
  have hG : 0 < quadGram x y z :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (triangle_cube_gram_lower x y z hx₀ hx₁ hy₀ hy₁ hz₀ hz₁)
  have hd₀ : 0 < d := by norm_num [d]
  have hd₁ : d ≤ 1 := by norm_num [d]
  let C := (y-x*z)/quadDen z
  let S := Real.sqrt (quadGram x y z)/quadDen z
  have hDen := quadDen_pos z hzL hzU
  have hS : 0 < S := div_pos (Real.sqrt_pos.mpr hG) hDen
  obtain ⟨e,he₀,he₁,he₂⟩ :=
    exists_actual_triangle_registration a b c ha hb hc x y z hzL hzU rfl rfl rfl
  have ha₀ : e.symm a = quadCoord 1 0 0 := by
    rw [←he₀,e.symm_apply_apply]
  have hb₀ : e.symm b = quadDiagonal z := by
    rw [←he₁,e.symm_apply_apply]
  have hc₀ : e.symm c = quadTip x y 1 z := by
    rw [←he₂,e.symm_apply_apply]
  have hCanon : triangleSphereMap e.symm ⁻¹' canonicalSphericalTriangle x y z = D := by
    have H := sphericalMinorTriangle_isometry_preimage e.symm a b c
    rw [ha₀,hb₀,hc₀,←actualShortTriangleClosed_eq hX t] at H
    exact H
  have hAxis (q : Pt) : (e.symm q) 0 = ⟪q,a⟫ := by
    have H := e.inner_map_map (quadCoord 1 0 0) (e.symm q)
    rw [he₀,e.apply_symm_apply,quadCoord_inner_point] at H
    have H' : ⟪a,q⟫ = (e.symm q) 0 := by simpa only [one_mul,zero_mul,add_zero] using H
    exact H'.symm.trans (real_inner_comm q a)
  change solidAngle.real (D ∩ unitCap a d) ≤ (1-d)*actualTriangleAngle a b c ∧
    solidAngle.real (unitLens a b d)/2 ≤ solidAngle.real (D ∩ unitLens a b d)
  constructor
  · let W := properTangentAzimuthReferenceWedge d C S
    have hW := properTangentAzimuth_reference_measurable d C S hS
    have hSub : D ∩ unitCap a d ⊆ triangleSphereMap e.symm ⁻¹' W := by
      intro q hq
      let p := triangleSphereMap e.symm q
      have hp : p ∈ canonicalSphericalTriangle x y z := by
        have H := hq.1
        rwa [←hCanon] at H
      rw [canonicalSphericalTriangle_general_eq x y z hzL hzU hG] at hp
      change d ≤ (p:Pt) 0 ∧ 0 ≤ (p:Pt) 2 ∧ 0 ≤ S*(p:Pt) 1-C*(p:Pt) 2
      refine ⟨?_,?_,?_⟩
      · change d ≤ (e.symm (q:Pt)) 0
        rw [hAxis]
        exact hq.2
      · have H := hp.2
        change 0 ≤ ⟪(p:Pt),triangleConeNormal3⟫ at H
        simpa [triangleConeNormal3,quadCoord,EuclideanSpace.inner_single_right] using H
      · have H := hp.1.2
        change 0 ≤ ⟪(p:Pt),triangleConeNormal2 x y z⟫ at H
        rw [real_inner_comm,canonical_triangle_second_normal_wedge x y z hzL hzU] at H
        exact (mul_nonneg_iff_of_pos_left hDen).mp H
    have hAngle : properTangentAzimuthAngle C S = actualTriangleAngle a b c := by
      have H := proper_canonical_transverse_argument x y z hxP hzL hzU hG
      change properTangentAzimuthAngle C S = triangleCornerAngle y x z at H
      rw [actual_unit_triangle_angle_eq_corner a b c ha hb hc,triangleCornerAngle_swap_spokes]
      exact H
    calc
      _ ≤ solidAngle.real (triangleSphereMap e.symm ⁻¹' W) := measureReal_mono hSub
      _ = solidAngle.real W := congrArg ENNReal.toReal (solidAngle_isometry_preimage e.symm W hW)
      _ = _ := by
        unfold W
        rw [properTangentAzimuth_reference_real_area d C S hd₀ hd₁ hS,hAngle]
  · let n := e (EuclideanSpace.single 2 (1:ℝ))
    have hNorm (q : Pt) : ⟪q,n⟫ = (e.symm q) 2 := by
      have H := e.inner_map_map (e.symm q) (EuclideanSpace.single 2 (1:ℝ))
      rw [e.apply_symm_apply] at H
      simpa [n,EuclideanSpace.inner_single_right] using H
    have hn : n ≠ 0 := by
      have H : ‖n‖ = 1 := by
        change ‖e (EuclideanSpace.single 2 (1:ℝ))‖ = 1
        rw [e.norm_map]
        simp
      intro Hn
      rw [Hn,norm_zero] at H
      norm_num at H
    have hna : ⟪n,a⟫ = 0 := by
      rw [real_inner_comm a n,hNorm,ha₀]
      simp [quadCoord,PiLp.single_apply]
    have hnb : ⟪n,b⟫ = 0 := by
      rw [real_inner_comm b n,hNorm,hb₀]
      simp [quadCoord,quadDiagonal,PiLp.single_apply]
    have hnc : ⟪c,n⟫ = S := by
      rw [hNorm,hc₀]
      simp [quadCoord,quadTip,PiLp.single_apply,S]
    let P := unitLens a b d ∩ {p : UnitDirections | 0 ≤ ⟪(p:Pt),n⟫}
    have hSub : P ⊆ D ∩ unitLens a b d := by
      intro p hp
      have hThird : 0 ≤ shortTriangleCoord hX t (p:Pt) 2 := by
        have H := congrArg (fun q : Pt => ⟪q,n⟫) (shortTriangleCoord_reconstruct_three hX t (p:Pt))
        change ⟪(p:Pt),n⟫ = ⟪shortTriangleCoord hX t (p:Pt) 0 • a+
          shortTriangleCoord hX t (p:Pt) 1 • b+shortTriangleCoord hX t (p:Pt) 2 • c,n⟫ at H
        have haN : ⟪a,n⟫ = 0 := by rw [real_inner_comm, hna]
        have hbN : ⟪b,n⟫ = 0 := by rw [real_inner_comm, hnb]
        simp only [inner_add_left,real_inner_smul_left,haN,hbN,hnc,mul_zero,zero_add] at H
        have h : 0 ≤ ⟪(p:Pt),n⟫ := hp.2
        rw [H] at h
        exact (mul_nonneg_iff_of_pos_right hS).mp h
      refine ⟨physical_half_lens_subset_short_triangle_closed hX t p ?_ ?_ hThird,hp.1⟩
      · rw [real_inner_comm]
        exact hp.1.1
      · rw [real_inner_comm]
        exact hp.1.2
    rw [←unit_lens_positive_half_real_area a b n d hn hna hnb]
    exact measureReal_mono hSub

#print axioms short_triangle_physical_corner_and_side

end
end Erdos1084.PaperBUniform
