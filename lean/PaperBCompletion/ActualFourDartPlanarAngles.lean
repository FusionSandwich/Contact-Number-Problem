import PaperBCompletion.TriangleArea

/-! Exact minor-angle addition for opposite canonical tangent coordinates.
Positive axial coordinates derive both split angles <pi/2, so their sum
is the intrinsic shorter angle. No convex-angle addition premise. -/
namespace Erdos1084.PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 600000

theorem fourDart_planar_axis_norm : ‖quadCoord 0 1 0‖=1 := by
  have H : ‖quadCoord 0 1 0‖^2=1 := by
    rw [←real_inner_self_eq_norm_sq,quadCoord_inner]
    norm_num
  nlinarith only [H,norm_nonneg (quadCoord 0 1 0)]

theorem fourDart_planar_angle_components (C S : ℝ) :
    Real.cos (InnerProductGeometry.angle (quadCoord 0 1 0) (quadCoord 0 C S))*‖quadCoord 0 C S‖=C ∧
    Real.sin (InnerProductGeometry.angle (quadCoord 0 1 0) (quadCoord 0 C S))*‖quadCoord 0 C S‖=|S| := by
  constructor
  · have H := InnerProductGeometry.cos_angle_mul_norm_mul_norm (quadCoord 0 1 0) (quadCoord 0 C S)
    simpa only [fourDart_planar_axis_norm,one_mul,quadCoord_inner,zero_mul,one_mul,zero_add,add_zero] using H
  · have H := InnerProductGeometry.sin_angle_mul_norm_mul_norm (quadCoord 0 1 0) (quadCoord 0 C S)
    rw [fourDart_planar_axis_norm,one_mul] at H
    have hid : ⟪quadCoord 0 1 0,quadCoord 0 1 0⟫*⟪quadCoord 0 C S,quadCoord 0 C S⟫-
        ⟪quadCoord 0 1 0,quadCoord 0 C S⟫*⟪quadCoord 0 1 0,quadCoord 0 C S⟫=S^2 := by
      simp only [quadCoord_inner]
      ring
    rw [hid,Real.sqrt_sq_eq_abs] at H
    exact H

theorem fourDart_planar_angle_acute (C S : ℝ) (hC : 0<C) :
    InnerProductGeometry.angle (quadCoord 0 1 0) (quadCoord 0 C S)<Real.pi/2 := by
  have hn : 0<‖quadCoord 0 C S‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have H := congrArg (fun q : QuadPt=>⟪quadCoord 0 1 0,q⟫) hz
    simp only [quadCoord_inner,inner_zero_right,zero_mul,one_mul,zero_add,add_zero] at H
    exact hC.ne' H
  unfold InnerProductGeometry.angle
  apply Real.arccos_lt_pi_div_two.mpr
  rw [fourDart_planar_axis_norm,one_mul,quadCoord_inner]
  simpa only [zero_mul,one_mul,zero_add,add_zero] using div_pos hC hn

theorem fourDart_opposite_tangent_angle_add (C S D T : ℝ)
    (hC : 0<C) (hD : 0<D) (hS : 0≤S) (hT : 0≤T) :
    InnerProductGeometry.angle (quadCoord 0 1 0) (quadCoord 0 C S)+
      InnerProductGeometry.angle (quadCoord 0 1 0) (quadCoord 0 D (-T))=
        InnerProductGeometry.angle (quadCoord 0 C S) (quadCoord 0 D (-T)) := by
  let P := quadCoord 0 C S
  let Q := quadCoord 0 D (-T)
  let α := InnerProductGeometry.angle (quadCoord 0 1 0) P
  let β := InnerProductGeometry.angle (quadCoord 0 1 0) Q
  have HC := fourDart_planar_angle_components C S
  have HD := fourDart_planar_angle_components D (-T)
  have HcosP : Real.cos α*‖P‖=C := HC.1
  have HcosQ : Real.cos β*‖Q‖=D := HD.1
  have HsinP : Real.sin α*‖P‖=S := by simpa only [abs_of_nonneg hS] using HC.2
  have HsinQ : Real.sin β*‖Q‖=T := by simpa only [abs_neg,abs_of_nonneg hT] using HD.2
  have hnP : ‖P‖≠0 := by
    intro hz
    rw [hz,mul_zero] at HcosP
    exact hC.ne' HcosP.symm
  have hnQ : ‖Q‖≠0 := by
    intro hz
    rw [hz,mul_zero] at HcosQ
    exact hD.ne' HcosQ.symm
  have Hsum : Real.cos (α+β)*(‖P‖*‖Q‖)=
      (Real.cos α*‖P‖)*(Real.cos β*‖Q‖)-(Real.sin α*‖P‖)*(Real.sin β*‖Q‖) := by
    rw [Real.cos_add]
    ring
  rw [HcosP,HcosQ,HsinP,HsinQ] at Hsum
  have Hangle : Real.cos (InnerProductGeometry.angle P Q)*(‖P‖*‖Q‖)=C*D-S*T := by
    have H := InnerProductGeometry.cos_angle_mul_norm_mul_norm P Q
    have hi : ⟪P,Q⟫=C*D-S*T := by dsimp only [P,Q];rw [quadCoord_inner];ring
    rw [hi] at H
    exact H
  have Hcos : Real.cos (α+β)=Real.cos (InnerProductGeometry.angle P Q) :=
    mul_right_cancel₀ (mul_ne_zero hnP hnQ) (Hsum.trans Hangle.symm)
  have hα : α<Real.pi/2 := fourDart_planar_angle_acute C S hC
  have hβ : β<Real.pi/2 := fourDart_planar_angle_acute D (-T) hD
  apply Real.injOn_cos
    ⟨add_nonneg (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_nonneg _ _),
      by change α+β≤Real.pi;linarith only [hα,hβ]⟩
    ⟨InnerProductGeometry.angle_nonneg _ _,InnerProductGeometry.angle_le_pi _ _⟩
  exact Hcos

#print axioms fourDart_planar_angle_components
#print axioms fourDart_opposite_tangent_angle_add
end
end Erdos1084.PaperBCompletion
