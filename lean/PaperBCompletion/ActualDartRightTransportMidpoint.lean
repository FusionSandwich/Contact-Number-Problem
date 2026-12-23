import PaperBCompletion.ActualDartRightTransportCross

/-! The SAME literal signed midpoint perturbation lies in BOTH actual wide
endpoint charts, uniformly for |epsilon|<=1/4. No sector-placement premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem rightTransportGnomonic_orthogonal (u w : Pt) (hu : ‖u‖=1) (hd : 0<⟪u,w⟫) :
    ⟪u,dartGnomonic u w⟫=0 := by
  rw [dartGnomonic,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  rw [inv_mul_cancel₀ hd.ne']
  norm_num

theorem rightTransportGnomonic_norm_mul (u w : Pt) (hu : ‖u‖=1) (hd : 0<⟪u,w⟫) :
    ‖dartGnomonic u w‖^2*⟪u,w⟫^2=‖w‖^2-⟪u,w⟫^2 := by
  rw [dartGnomonic,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_left,
    real_inner_comm u w,hu]
  generalize ⟪u,w⟫=d at hd ⊢
  rw [abs_inv,abs_of_pos hd]
  field_simp [hd.ne'] <;> ring

private theorem rightTransport_bound_algebra (u w : Pt) (hu : ‖u‖=1) (c ε : ℝ)
    (hc0 : (1/3:ℝ)≤c) (hc1 : c≤(1/2:ℝ)) (hε : ε^2≤(1/16:ℝ))
    (hd : ⟪u,w⟫=1+c) (hw : ‖w‖^2=2+2*c+ε^2*(1-c^2)) :
    ‖dartGnomonic u w‖<(4/5:ℝ) := by
  have hdpos : 0<⟪u,w⟫ := by rw [hd];linarith
  have H := rightTransportGnomonic_norm_mul u w hu hdpos
  rw [hd,hw] at H
  have H' : ‖dartGnomonic u w‖^2*(1+c)^2=(1-c^2)*(1+ε^2) := by nlinarith [H]
  have ha : 0≤1-c^2 := by nlinarith
  have hb : 1-c^2≤(1/2:ℝ)*(1+c)^2 := by
    have hp : 0≤(3*c-1)*(c+1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have he : (1-c^2)*(1+ε^2)≤(17/16:ℝ)*(1-c^2) := by
    have hp : 0≤(1-c^2)*((1/16:ℝ)-ε^2) := mul_nonneg ha (sub_nonneg.mpr hε)
    nlinarith
  have hd2 : 0<(1+c)^2 := pow_pos (by linarith) _
  have hr : (1-c^2)*(1+ε^2)≤(17/32:ℝ)*(1+c)^2 := by nlinarith
  have hq : ‖dartGnomonic u w‖^2≤(17/32:ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hd2).mp
    rw [H']
    exact hr
  nlinarith [norm_nonneg (dartGnomonic u w)]

theorem rightTransportMidpoint_wide_at_left (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ))
    (ε : ℝ) (hε : |ε|≤(1/4:ℝ)) :
    ⟪u,dartGnomonic u (rightTransportMidpointVector u v ε)⟫=0 ∧
      ‖dartGnomonic u (rightTransportMidpointVector u v ε)‖<(4/5:ℝ) := by
  have he : ε^2≤(1/16:ℝ) := by have H:=abs_le.mp hε;nlinarith [H.1,H.2]
  refine ⟨rightTransportGnomonic_orthogonal _ _ hu ?_,?_⟩
  · rw [rightTransportMidpoint_inner_left u v hu];linarith
  · exact rightTransport_bound_algebra _ _ hu ⟪u,v⟫ ε hc0 hc1 he
      (rightTransportMidpoint_inner_left u v hu ε) (rightTransportMidpoint_norm_sq u v hu hv ε)

theorem rightTransportMidpoint_wide_at_right (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ))
    (ε : ℝ) (hε : |ε|≤(1/4:ℝ)) :
    ⟪v,dartGnomonic v (rightTransportMidpointVector u v ε)⟫=0 ∧
      ‖dartGnomonic v (rightTransportMidpointVector u v ε)‖<(4/5:ℝ) := by
  have he : ε^2≤(1/16:ℝ) := by have H:=abs_le.mp hε;nlinarith [H.1,H.2]
  refine ⟨rightTransportGnomonic_orthogonal _ _ hv ?_,?_⟩
  · rw [rightTransportMidpoint_inner_right u v hv];linarith
  · exact rightTransport_bound_algebra _ _ hv ⟪u,v⟫ ε hc0 hc1 he
      (rightTransportMidpoint_inner_right u v hv ε) (rightTransportMidpoint_norm_sq u v hu hv ε)

theorem rightTransport_inverse_at_gnomonic (u w : Pt) (hu : ‖u‖=1)
    (hd : 0<⟪u,w⟫) (hq : ⟪u,dartGnomonic u w⟫=0 ∧ ‖dartGnomonic u w‖<(4/5:ℝ)) :
    (rightWideGnomonicInverse u hu ⟨dartGnomonic u w,hq⟩:Pt)=rayPoint w := by
  change rayPoint (u+dartGnomonic u w)=rayPoint w
  have he : u+dartGnomonic u w=⟪u,w⟫⁻¹ • w := by unfold dartGnomonic;abel
  rw [he]
  exact rayPoint_pos_smul _ (inv_pos.mpr hd) _

/-- Uniform actual two-endpoint chart overlap for the literal common point. -/
theorem rightTransportMidpoint_both_charts (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ))
    (ε : ℝ) (hε : |ε|≤(1/4:ℝ)) :
    ∃q : RightWideTangentDisk u,∃r : RightWideTangentDisk v,
      (rightWideGnomonicInverse u hu q:Pt)=rayPoint (rightTransportMidpointVector u v ε) ∧
      (rightWideGnomonicInverse v hv r:Pt)=rayPoint (rightTransportMidpointVector u v ε) := by
  refine ⟨⟨_,rightTransportMidpoint_wide_at_left u v hu hv hc0 hc1 ε hε⟩,
    ⟨_,rightTransportMidpoint_wide_at_right u v hu hv hc0 hc1 ε hε⟩,?_,?_⟩
  · apply rightTransport_inverse_at_gnomonic
    rw [rightTransportMidpoint_inner_left u v hu];linarith
  · apply rightTransport_inverse_at_gnomonic
    rw [rightTransportMidpoint_inner_right u v hv];linarith

#print axioms rightTransportMidpoint_wide_at_left
#print axioms rightTransportMidpoint_both_charts
end
end Erdos1084.PaperBCompletion
