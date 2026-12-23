import PaperBCompletion.ActualDartRightTransportTangentPhase
import PaperBCompletion.ActualRightCrossOrientation

/-! Actual signed cross perturbation has the exact atan phase in both
corrected determinant-one frames; no sector-placement premise. -/
namespace Erdos1084.PaperBCompletion
open Set Erdos1084.Chain3D Erdos1084.Chain3D.PaperB
open scoped RealInnerProductSpace
noncomputable section

def rightTransportPhaseRadius (u v : Pt) (ε : ℝ) : ℝ :=
  ‖shortTangent u v‖*Real.sqrt (1+ε^2)/(1+⟪u,v⟫)

theorem rightTransportPhaseRadius_pos (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ)) (ε : ℝ) :
    0<rightTransportPhaseRadius u v ε := by
  apply div_pos
  · apply mul_pos
    · have H := shortTangent_norm_lower u v hu hv hc0 hc1;linarith
    · exact Real.sqrt_pos.mpr (by positivity)
  · linarith

theorem rightTransport_midpoint_complex_left (u v : Pt) (hu : ‖u‖=1) (ε : ℝ) :
    orientedTangentComplex u (dartGnomonic u (rightTransportMidpointVector u v ε))=
      (((1+⟪u,v⟫)⁻¹:ℝ):ℂ)*(1-(ε:ℂ)*Complex.I)*orientedTangentComplex u v := by
  rw [dartGnomonic,rightTransportTangentComplex_sub,rightTransportTangentComplex_smul,
    rightTransportTangentComplex_axis u hu,sub_zero,rightTransportMidpoint_inner_left u v hu,
    rightTransportMidpointVector,rightTransportTangentComplex_sub,rightTransportTangentComplex_add,
    rightTransportTangentComplex_smul,rightTransportTangentComplex_axis u hu,zero_add,
    rightCross_orientedTangentComplex_left u v hu]
  ring

theorem rightTransport_midpoint_phase_left (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ)) (ε : ℝ) :
    dartGnomonic u (rightTransportMidpointVector u v ε)=
      rightTransportPhaseRadius u v ε • dartAngularTangent u
        (actualOrientedTangentAngle u v-Real.arctan ε) := by
  have hd : 0<⟪u,rightTransportMidpointVector u v ε⟫ := by
    rw [rightTransportMidpoint_inner_left u v hu];linarith
  apply orientedTangentComplex_injective_on_plane u _ _ hu
    (rightTransportGnomonic_orthogonal _ _ hu hd)
    (by rw [real_inner_smul_right,dartAngularTangent_orthogonal u hu,mul_zero])
  rw [rightTransport_midpoint_complex_left u v hu,rightTransportTangentComplex_smul,
    dartAngularTangent_complex,rightTransport_original_complex_polar u v hu hv hc0 hc1]
  let a := actualOrientedTangentAngle u v
  let L := ‖shortTangent u v‖
  let D := 1+⟪u,v⟫
  let S := Real.sqrt (1+ε^2)
  calc
    ((D⁻¹:ℝ):ℂ)*(1-(ε:ℂ)*Complex.I)*((L:ℂ)*((Real.cos a:ℂ)+(Real.sin a:ℂ)*Complex.I))=
      (((L/D:ℝ):ℂ))*((1-(ε:ℂ)*Complex.I)*((Real.cos a:ℂ)+(Real.sin a:ℂ)*Complex.I)) := by
        simp only [Complex.ofReal_div,Complex.ofReal_inv]
        ring
    _ = (((L/D:ℝ):ℂ))*((S:ℂ)*((Real.cos (a-Real.arctan ε):ℂ)+
        (Real.sin (a-Real.arctan ε):ℂ)*Complex.I)) := by rw [rightPhase_complex_minus]
    _ = (rightTransportPhaseRadius u v ε:ℂ)*((Real.cos (a-Real.arctan ε):ℂ)+
        (Real.sin (a-Real.arctan ε):ℂ)*Complex.I) := by
      dsimp only [rightTransportPhaseRadius,L,D,S]
      simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv]
      ring

theorem rightTransportMidpoint_swap (u v : Pt) (ε : ℝ) :
    rightTransportMidpointVector v u (-ε)=rightTransportMidpointVector u v ε := by
  rw [rightTransportMidpointVector,rightTransportMidpointVector,rightCross_antisymm v u,
    neg_smul,smul_neg,neg_neg]
  rw [add_comm u v]

theorem rightTransport_midpoint_phase_right (u v : Pt) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hc0 : (1/3:ℝ)≤⟪u,v⟫) (hc1 : ⟪u,v⟫≤(1/2:ℝ)) (ε : ℝ) :
    dartGnomonic v (rightTransportMidpointVector u v ε)=
      rightTransportPhaseRadius v u ε • dartAngularTangent v
        (actualOrientedTangentAngle v u+Real.arctan ε) := by
  have h0 : (1/3:ℝ)≤⟪v,u⟫ := by rw [real_inner_comm u v];exact hc0
  have h1 : ⟪v,u⟫≤(1/2:ℝ) := by rw [real_inner_comm u v];exact hc1
  have H := rightTransport_midpoint_phase_left v u hv hu h0 h1 (-ε)
  rw [rightTransportMidpoint_swap,Real.arctan_neg,sub_neg_eq_add] at H
  simpa only [rightTransportPhaseRadius,neg_sq] using H

#print axioms rightTransport_midpoint_phase_left
#print axioms rightTransport_midpoint_phase_right
end
end Erdos1084.PaperBCompletion
