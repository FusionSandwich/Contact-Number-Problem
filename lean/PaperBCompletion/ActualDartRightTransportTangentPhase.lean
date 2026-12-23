import PaperBCompletion.ActualDartRightTransportPhaseScalar
import PaperBCompletion.ActualDartRightTransportWideSectors

/-! Exact polar reconstruction of an ORIGINAL nonzero short tangent in the
corrected determinant+1 frame. No favorable angular placement is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem rightTransportTangentComplex_add (u q r : Pt) :
    orientedTangentComplex u (q+r)=orientedTangentComplex u q+orientedTangentComplex u r := by
  apply Complex.ext <;> simp [orientedTangentComplex,map_add]

theorem rightTransportTangentComplex_smul (u q : Pt) (a : ℝ) :
    orientedTangentComplex u (a • q)=(a:ℂ)*orientedTangentComplex u q := by
  apply Complex.ext <;> simp [orientedTangentComplex,map_smul]

theorem rightTransportTangentComplex_sub (u q r : Pt) :
    orientedTangentComplex u (q-r)=orientedTangentComplex u q-orientedTangentComplex u r := by
  apply Complex.ext <;> simp [orientedTangentComplex,map_sub]

theorem rightTransportTangentComplex_axis (u : Pt) (hu : ‖u‖=1) :
    orientedTangentComplex u u=0 := by
  have he : (orientedTangentFrame u).symm u=EuclideanSpace.single 0 1 := by
    apply (orientedTangentFrame u).injective
    rw [LinearIsometryEquiv.apply_symm_apply,orientedTangentFrame_axis u hu]
  apply Complex.ext <;> simp [orientedTangentComplex,he,PiLp.single_apply]

theorem rightTransportTangent_polar (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ)) :
    shortTangent u v=‖shortTangent u v‖ • dartAngularTangent u (actualOrientedTangentAngle u v) := by
  have hn : 0<‖shortTangent u v‖ := by
    have H := shortTangent_norm_lower u v hu hv hc0 hc1
    linarith
  let q : Pt := rayPoint (shortTangent u v)
  have hq : ⟪u,q⟫=0 := shortTangent_ray_orthogonal u v hu
  have hqn : ‖q‖=1 := Erdos1084.PaperBCompletion.rayPoint_norm_one _ hn
  have habs := orientedTangentComplex_abs_one u q hu hq hqn
  have H := Complex.norm_mul_cos_add_sin_mul_I (orientedTangentComplex u q)
  rw [habs] at H
  simp only [Complex.ofReal_one,one_mul,←Complex.ofReal_cos,←Complex.ofReal_sin] at H
  have he : q=dartAngularTangent u (actualOrientedTangentAngle u v) := by
    apply orientedTangentComplex_injective_on_plane u _ _ hu hq
      (dartAngularTangent_orthogonal u hu _)
    rw [dartAngularTangent_complex]
    exact H.symm
  rw [←he]
  exact (Erdos1084.Chain3D.PaperB.rayPoint_reconstruct _ hn).symm

theorem rightTransport_original_complex_polar (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ)) :
    orientedTangentComplex u v=(‖shortTangent u v‖:ℂ)*
      ((Real.cos (actualOrientedTangentAngle u v):ℂ)+
        (Real.sin (actualOrientedTangentAngle u v):ℂ)*Complex.I) := by
  have H := congrArg (orientedTangentComplex u) (rightTransportTangent_polar u v hu hv hc0 hc1)
  rw [shortTangent,rightTransportTangentComplex_sub,rightTransportTangentComplex_smul,
    rightTransportTangentComplex_axis u hu,mul_zero,sub_zero,
    rightTransportTangentComplex_smul,dartAngularTangent_complex] at H
  exact H

theorem rightPhase_complex_minus (θ ε : ℝ) :
    (Real.sqrt (1+ε^2):ℂ)*((Real.cos (θ-Real.arctan ε):ℂ)+
      (Real.sin (θ-Real.arctan ε):ℂ)*Complex.I)=
    (1-(ε:ℂ)*Complex.I)*((Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I) := by
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,one_mul,
      sub_zero,add_zero,zero_add,zero_sub]
    nlinarith [rightPhase_cos_sub θ ε]
  · simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,one_mul,
      sub_zero,add_zero,zero_add,zero_sub]
    nlinarith [rightPhase_sin_sub θ ε]

theorem rightTransportAngular_add_two_pi (u : Pt) (θ : ℝ) :
    dartAngularTangent u (θ+2*Real.pi)=dartAngularTangent u θ := by
  simp only [dartAngularTangent,Real.cos_add_two_pi,Real.sin_add_two_pi]

#print axioms rightTransportTangent_polar
end
end Erdos1084.PaperBCompletion
