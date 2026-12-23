import PaperBCompletion.ActualDartSidesRadial

/-! Exact angle registration in the corrected determinant +1 tangent frame. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

def dartAngularTangent (u : Pt) (θ : ℝ) : Pt :=
  orientedTangentFrame u (quadCoord 0 (Real.cos θ) (Real.sin θ))

theorem dartAngularTangent_norm (u : Pt) (θ : ℝ) : ‖dartAngularTangent u θ‖=1 := by
  rw [dartAngularTangent,LinearIsometryEquiv.norm_map]
  have H := quadCoord_inner 0 (Real.cos θ) (Real.sin θ) 0 (Real.cos θ) (Real.sin θ)
  rw [real_inner_self_eq_norm_sq] at H
  nlinarith [Real.sin_sq_add_cos_sq θ,norm_nonneg (quadCoord 0 (Real.cos θ) (Real.sin θ))]

theorem dartAngularTangent_orthogonal (u : Pt) (hu : ‖u‖=1) (θ : ℝ) :
    ⟪u,dartAngularTangent u θ⟫=0 := by
  have he : (EuclideanSpace.single 0 (1:ℝ):Pt)=quadCoord 1 0 0 := by simp [quadCoord]
  have H := (orientedTangentFrame u).inner_map_map (EuclideanSpace.single 0 1)
    (quadCoord 0 (Real.cos θ) (Real.sin θ))
  rw [orientedTangentFrame_axis u hu,he,quadCoord_inner] at H
  change ⟪u,orientedTangentFrame u (quadCoord 0 (Real.cos θ) (Real.sin θ))⟫=0
  simpa only [mul_zero,zero_mul,zero_add] using H

theorem dartAngularTangent_continuous (u : Pt) : Continuous (dartAngularTangent u) := by
  apply (orientedTangentFrame u).continuous.comp
  unfold quadCoord
  fun_prop

theorem dartAngularTangent_complex (u : Pt) (θ : ℝ) :
    orientedTangentComplex u (dartAngularTangent u θ)=
      (Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I := by
  change Complex.mk ((orientedTangentFrame u).symm
      (orientedTangentFrame u (quadCoord 0 (Real.cos θ) (Real.sin θ))) 1)
    ((orientedTangentFrame u).symm
      (orientedTangentFrame u (quadCoord 0 (Real.cos θ) (Real.sin θ))) 2)=_
  rw [LinearIsometryEquiv.symm_apply_apply]
  have hc : quadCoord 0 (Real.cos θ) (Real.sin θ) 1=Real.cos θ := by simp [quadCoord,PiLp.single_apply]
  have hs : quadCoord 0 (Real.cos θ) (Real.sin θ) 2=Real.sin θ := by simp [quadCoord,PiLp.single_apply]
  apply Complex.ext
  · simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] using hc
  · simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_mul,zero_add,add_zero] using hs

theorem dartAngularTangent_arg (u : Pt) (θ : ℝ) (hθ : θ∈Ioc (-Real.pi) Real.pi) :
    Complex.arg (orientedTangentComplex u (dartAngularTangent u θ))=θ := by
  rw [dartAngularTangent_complex]
  simpa only [←Complex.ofReal_cos,←Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hθ

/-- A positive tangent ray has its exact original incident argument. -/
theorem dartAngularTangent_ray_angle (u v : Pt) (θ r k : ℝ)
    (hθ : θ∈Ioc (-Real.pi) Real.pi) (hr : 0<r) (hk : 0≤k)
    (he : r • dartAngularTangent u θ=k • shortTangent u v) :
    θ=actualOrientedTangentAngle u v := by
  have hkpos : 0<k := by
    by_contra h
    have hk0 : k=0 := le_antisymm (le_of_not_gt h) hk
    have H := congrArg norm he
    rw [hk0,zero_smul,norm_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hr,dartAngularTangent_norm,mul_one] at H
    linarith
  have H := congrArg rayPoint he
  rw [rayPoint_pos_smul r hr _,rayPoint_pos_smul k hkpos _] at H
  have hu : rayPoint (dartAngularTangent u θ)=dartAngularTangent u θ := by
    simp only [rayPoint,dartAngularTangent_norm,inv_one,one_smul]
  rw [hu] at H
  have Ha := congrArg (fun q:Pt=>Complex.arg (orientedTangentComplex u q)) H
  rw [dartAngularTangent_arg u θ hθ] at Ha
  exact Ha

#print axioms dartAngularTangent_norm
#print axioms dartAngularTangent_arg
#print axioms dartAngularTangent_ray_angle
end
end Erdos1084.PaperBCompletion
