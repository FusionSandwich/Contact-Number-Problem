import PaperBCompletion.ActualDartRegionSurjectiveFrontier

/-! Actual cap-to-wide-chart bounds and arbitrary nonzero tangent polar
reconstruction. No chart image or exhaustive gap premise is supplied. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

private theorem surjective_direction_norm (p : UnitDirections) : ‖(p:Pt)‖=1 := by
  simpa only [Metric.mem_sphere,dist_zero_right] using p.property

theorem rightSurjective_chart_bound (u : Pt) (hu : ‖u‖=1) (p : UnitDirections)
    (hp : (4/5:ℝ)<⟪u,(p:Pt)⟫) :
    ⟪u,dartGnomonic u (p:Pt)⟫=0 ∧ ‖dartGnomonic u (p:Pt)‖<(4/5:ℝ) := by
  have hd : 0<⟪u,(p:Pt)⟫ := by linarith
  refine ⟨rightTransportGnomonic_orthogonal _ _ hu hd,?_⟩
  have H := rightTransportGnomonic_norm_mul u (p:Pt) hu hd
  rw [surjective_direction_norm] at H
  have hD : (16/25:ℝ)<⟪u,(p:Pt)⟫^2 := by nlinarith
  have hq : ‖dartGnomonic u (p:Pt)‖^2<(9/16:ℝ) := by
    have hm : 0<(‖dartGnomonic u (p:Pt)‖^2+1)*(⟪u,(p:Pt)⟫^2-(16/25:ℝ)) :=
      mul_pos (by positivity) (sub_pos.mpr hD)
    nlinarith
  nlinarith [norm_nonneg (dartGnomonic u (p:Pt))]

/-- Exact closed Rcap square bound, stronger than a mere local-star cap test. -/
theorem rightSurjective_Rcap_chart_square (u : Pt) (hu : ‖u‖=1) (p : UnitDirections)
    (hp : Real.sqrt (2/3)≤⟪u,(p:Pt)⟫) : ‖dartGnomonic u (p:Pt)‖^2≤(1/2:ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)
  have hn := Real.sqrt_nonneg (2/3:ℝ)
  have hd : 0<⟪u,(p:Pt)⟫ := by nlinarith
  have hD : (2/3:ℝ)≤⟪u,(p:Pt)⟫^2 := by nlinarith
  have H := rightTransportGnomonic_norm_mul u (p:Pt) hu hd
  rw [surjective_direction_norm] at H
  have hm : 0≤(‖dartGnomonic u (p:Pt)‖^2+1)*(⟪u,(p:Pt)⟫^2-(2/3:ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hD)
  nlinarith

theorem rightSurjective_chart_inverse_point (u : Pt) (hu : ‖u‖=1) (p : UnitDirections)
    (hp : (4/5:ℝ)<⟪u,(p:Pt)⟫) :
    rightWideGnomonicInverse u hu ⟨dartGnomonic u (p:Pt),rightSurjective_chart_bound u hu p hp⟩=p := by
  apply Subtype.ext
  have H := rightTransport_inverse_at_gnomonic u (p:Pt) hu (by linarith)
    (rightSurjective_chart_bound u hu p hp)
  simpa only [rayPoint,surjective_direction_norm,inv_one,one_smul] using H

theorem rightSurjective_tangent_polar (u q : Pt) (hu : ‖u‖=1) (hq : ⟪u,q⟫=0) (hn : 0<‖q‖) :
    q=‖q‖ • dartAngularTangent u (Complex.arg (orientedTangentComplex u (rayPoint q))) := by
  have hqr : ⟪u,rayPoint q⟫=0 := by rw [rayPoint_inner,hq,zero_div]
  have hqn : ‖rayPoint q‖=1 := Erdos1084.PaperBCompletion.rayPoint_norm_one _ hn
  have habs := orientedTangentComplex_abs_one u (rayPoint q) hu hqr hqn
  have H := Complex.norm_mul_cos_add_sin_mul_I (orientedTangentComplex u (rayPoint q))
  rw [habs] at H
  simp only [Complex.ofReal_one,one_mul,←Complex.ofReal_cos,←Complex.ofReal_sin] at H
  have he : rayPoint q=dartAngularTangent u (Complex.arg (orientedTangentComplex u (rayPoint q))) := by
    apply orientedTangentComplex_injective_on_plane u _ _ hu hqr (dartAngularTangent_orthogonal u hu _)
    rw [dartAngularTangent_complex]
    exact H.symm
  rw [←he]
  exact (Erdos1084.Chain3D.PaperB.rayPoint_reconstruct _ hn).symm

#print axioms rightSurjective_Rcap_chart_square
#print axioms rightSurjective_chart_inverse_point
#print axioms rightSurjective_tangent_polar
end
end Erdos1084.PaperBCompletion
