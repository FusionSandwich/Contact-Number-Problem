import PaperBCompletion.ActualDartRegionInjectiveOctantInvariants

/-! Two constructed transverse original-vertex planes meet the sphere only
at that vertex and its antipode. This derives a true refinement vertex. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem injective_two_plane_span (u n x : Pt) (hu : ‖u‖=1) (hn : n≠0)
    (hun : ⟪u,n⟫=0) (hnx : ⟪n,x⟫=0) (hmx : ⟪rightTransportCross u n,x⟫=0) :
    x=⟪u,x⟫ • u := by
  let e := orientedTangentFrame u
  let a := e.symm n
  let b := e.symm x
  have ha0 : a 0=0 := orientedFrame_first_coordinate u n hu hun
  have H1 : a 1*b 1+a 2*b 2=0 := by
    have H := e.symm.inner_map_map n x
    rw [hnx,rightTransport_inner_coords] at H
    change a 0*b 0+a 1*b 1+a 2*b 2=0 at H
    rw [ha0,zero_mul,zero_add] at H
    exact H
  have H2 : -(a 2)*b 1+a 1*b 2=0 := by
    have H := e.symm.inner_map_map (rightTransportCross u n) x
    rw [hmx,rightCross_oriented_frame_inverse u n hu,rightTransport_inner_coords] at H
    simpa [rightTransportCross,quadCoord,PiLp.single_apply,a,b,e] using H
  have ha : 0<a 1^2+a 2^2 := by
    have hp : 0<‖a‖ := by change 0<‖e.symm n‖;rw [LinearIsometryEquiv.norm_map];exact norm_pos_iff.mpr hn
    have H : ‖a‖^2=a 0^2+a 1^2+a 2^2 := by
      rw [←real_inner_self_eq_norm_sq,rightTransport_inner_coords];ring
    rw [ha0,zero_pow (by norm_num : (2:ℕ)≠0),zero_add] at H
    nlinarith
  have hb1 : b 1=0 := by
    have A := congrArg (fun z:ℝ=>a 1*z) H1
    have B := congrArg (fun z:ℝ=>a 2*z) H2
    dsimp only at A B
    have H : (a 1^2+a 2^2)*b 1=0 := by nlinarith [A,B]
    exact (mul_eq_zero.mp H).resolve_left ha.ne'
  have hb2 : b 2=0 := by
    have A := congrArg (fun z:ℝ=>a 2*z) H1
    have B := congrArg (fun z:ℝ=>a 1*z) H2
    dsimp only at A B
    have H : (a 1^2+a 2^2)*b 2=0 := by nlinarith [A,B]
    exact (mul_eq_zero.mp H).resolve_left ha.ne'
  have hb0 : b 0=⟪u,x⟫ := by
    have H := e.inner_map_map (EuclideanSpace.single 0 1) (e.symm x)
    rw [orientedTangentFrame_axis u hu,LinearIsometryEquiv.apply_symm_apply] at H
    simpa [EuclideanSpace.inner_single_left,b,e] using H.symm
  have heq : b=(b 0) • (EuclideanSpace.single 0 1:Pt) := by
    ext i
    fin_cases i <;> simp [PiLp.single_apply,hb1,hb2]
  have H := congrArg (fun q:Pt=>e q) heq
  change e (e.symm x)=e ((b 0) • (EuclideanSpace.single 0 1:Pt)) at H
  rw [LinearIsometryEquiv.apply_symm_apply] at H
  rw [map_smul,orientedTangentFrame_axis u hu,hb0] at H
  exact H

theorem injective_original_vertex_plane_intersection {X : Finset Pt} {o : Pt}
    (u : ContactStarVertex X o) (p : UnitDirections)
    (h1 : ⟪complementaryVertexNormal (contactStarRay u),(p:Pt)⟫=0)
    (h2 : ⟪injectiveSecondVertexNormal u,(p:Pt)⟫=0) :
    (p:Pt)=contactStarRay u ∨ (p:Pt)=-(contactStarRay u) := by
  have hn := complementaryVertexNormal_spec (contactStarRay u)
  have ho : ⟪contactStarRay u,complementaryVertexNormal (contactStarRay u)⟫=0 := by rw [real_inner_comm];exact hn.2
  have H := injective_two_plane_span (contactStarRay u) (complementaryVertexNormal (contactStarRay u))
    (p:Pt) (contactStarRay_norm u) hn.1 ho h1 h2
  have hp : ‖(p:Pt)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  have ha := congrArg norm H
  rw [hp,norm_smul,Real.norm_eq_abs,contactStarRay_norm,mul_one] at ha
  have hs : ⟪contactStarRay u,(p:Pt)⟫=1 ∨ ⟪contactStarRay u,(p:Pt)⟫=-1 := by
    rcases le_total 0 ⟪contactStarRay u,(p:Pt)⟫ with h|h
    · rw [abs_of_nonneg h] at ha
      exact Or.inl ha.symm
    · rw [abs_of_nonpos h] at ha
      exact Or.inr (by linarith)
  rcases hs with hs|hs
  · left;simpa only [hs,one_smul] using H
  · right;simpa only [hs,neg_one_smul] using H

#print axioms injective_two_plane_span
#print axioms injective_original_vertex_plane_intersection
end
end Erdos1084.PaperBCompletion
