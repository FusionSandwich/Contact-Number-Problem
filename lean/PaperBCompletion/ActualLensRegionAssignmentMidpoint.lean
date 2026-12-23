import PaperBCompletion.ActualLensRegionAssignmentTrace

/-! The SAME literal signed midpoint lies strictly inside both actual Rcaps
when the derived positive lens margin bounds epsilon. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

theorem assignment_midpoint_strict_caps (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)<⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ))
    (eps : ℝ) (he0 : 0<eps) (he4 : eps≤1/4) (hed : eps≤(3*⟪u,v⟫-1)/4) :
    0<‖rightTransportMidpointVector u v eps‖ ∧
      Real.sqrt (2/3)<⟪rayPoint (rightTransportMidpointVector u v eps),u⟫ ∧
      Real.sqrt (2/3)<⟪rayPoint (rightTransportMidpointVector u v eps),v⟫ ∧
      ⟪rayPoint (rightTransportMidpointVector u v eps),rightTransportCross u v⟫<0 := by
  let c := ⟪u,v⟫
  let W := rightTransportMidpointVector u v eps
  have huW : ⟪u,W⟫=1+c := rightTransportMidpoint_inner_left u v hu eps
  have hvW : ⟪v,W⟫=1+c := rightTransportMidpoint_inner_right u v hv eps
  have hW : ‖W‖^2=2+2*c+eps^2*(1-c^2) := rightTransportMidpoint_norm_sq u v hu hv eps
  have hN : 0<‖W‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rw [hz,inner_zero_right] at huW
    dsimp only [c] at huW
    linarith only [huW,hc0]
  have heSq1 : eps^2≤eps/4 := by nlinarith only [mul_nonneg he0.le (sub_nonneg.mpr he4)]
  have heSq : eps^2≤(3*c-1)/16 := by
    change eps≤(3*c-1)/4 at hed
    linarith only [heSq1,hed]
  have hm : eps^2*(1-c^2)≤eps^2 := by
    have H := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c] : 1-c^2≤1) (sq_nonneg eps)
    simpa only [mul_one] using H
  have hgap : 0<(3*c-1)*(8*c+7) := mul_pos (by change 0<3*⟪u,v⟫-1;linarith only [hc0])
    (by change 0<8*⟪u,v⟫+7;linarith only [hc0])
  have hstrict : (2/3:ℝ)*‖W‖^2<(1+c)^2 := by nlinarith only [hW,heSq,hm,hgap]
  have hsq : (Real.sqrt (2/3)*‖W‖)^2=(2/3:ℝ)*‖W‖^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2/3)]
  have hlt : Real.sqrt (2/3)*‖W‖<1+c :=
    lt_of_pow_lt_pow_left₀ 2 (by change 0≤1+⟪u,v⟫;linarith only [hc0]) (by rw [hsq];exact hstrict)
  have hcap : Real.sqrt (2/3)<(1+c)/‖W‖ := (lt_div_iff₀ hN).mpr hlt
  have hleft : ⟪rayPoint W,u⟫=(1+c)/‖W‖ := by
    rw [real_inner_comm,rayPoint_inner,huW]
  have hright : ⟪rayPoint W,v⟫=(1+c)/‖W‖ := by
    rw [real_inner_comm,rayPoint_inner,hvW]
  have hcross : ‖rightTransportCross u v‖^2=1-c^2 := by
    rw [rightTransportCross_norm_sq,hu,hv]
    ring
  have hcrosspos : 0<‖rightTransportCross u v‖^2 := by
    rw [hcross]
    change 0<1-⟪u,v⟫^2
    nlinarith only [hc0,hc1]
  have hnW : ⟪rightTransportCross u v,W⟫= -eps*‖rightTransportCross u v‖^2 := by
    change ⟪rightTransportCross u v,u+v-eps • rightTransportCross u v⟫=_
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_comm u (rightTransportCross u v),real_inner_comm v (rightTransportCross u v),
      rightTransportCross_orthogonal_left,rightTransportCross_orthogonal_right,
      real_inner_self_eq_norm_sq]
    ring
  have hnormal : ⟪rayPoint W,rightTransportCross u v⟫<0 := by
    rw [real_inner_comm,rayPoint_inner,hnW]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos he0) hcrosspos) hN
  exact ⟨hN,hleft.symm ▸ hcap,hright.symm ▸ hcap,hnormal⟩

#print axioms assignment_midpoint_strict_caps
end
end Erdos1084.PaperBCompletion
