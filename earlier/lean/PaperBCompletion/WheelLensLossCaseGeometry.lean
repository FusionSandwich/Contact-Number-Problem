import PaperBCompletion.WheelLensLossGeometry
import PaperBCompletion.WheelLensLossCases

namespace Erdos1084.PaperBCompletion
open Set
open scoped RealInnerProductSpace

theorem wheelTurnCos_rim_monotone (p r q Q : ℝ) (hq : q≤Q) :
    wheelTurnCos p r q≤wheelTurnCos p r Q := by
  dsimp [wheelTurnCos,triangleAngleCos,triangleAngleDen]
  exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem wheelTurnCos_ge_spoke_ceiling (p r q : ℝ)
    (hp0 : (1/3 : ℝ)≤p) (hp1 : p≤1/2)
    (hr0 : (1/3 : ℝ)≤r) (hr1 : r≤1/2)
    (hq0 : (1/3 : ℝ)≤q) (hq1 : q≤1/2) (hpweak : p≤3/8) :
    wheelTurnCos (3/8) (1/2) q≤wheelTurnCos p r q := by
  have h1 := wheelTurnCos_spoke_antitone p (3/8) r q hp0 hp1
    (by norm_num) (by norm_num) hr0 hr1 hq0 hq1 hpweak
  have h2 := wheelTurnCos_spoke_antitone r (1/2) (3/8) q hr0 hr1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq0 hq1 hr1
  rw [wheelTurnCos_spoke_swap r (3/8) q,wheelTurnCos_spoke_swap (1/2) (3/8) q] at h2
  exact h2.trans h1

theorem wheelTurnCos_contact_special :
    wheelTurnCos (3/8) (1/2) (1/2)=Real.sqrt (5/33 : ℝ) := by
  have hsq : wheelTurnCos (3/8) (1/2) (1/2)^2=(5/33 : ℝ) := by
    dsimp [wheelTurnCos,triangleAngleCos,triangleAngleDen]
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have hnn : 0≤wheelTurnCos (3/8) (1/2) (1/2) := by
    dsimp [wheelTurnCos,triangleAngleCos,triangleAngleDen]
    positivity
  have hs := Real.sq_sqrt (show (0 : ℝ)≤5/33 by norm_num)
  have hn := Real.sqrt_nonneg (5/33 : ℝ)
  nlinarith only [hsq,hnn,hs,hn]

theorem wheelTurnCos_incident_special :
    wheelTurnCos (3/8) (1/2) (1/3)=7/(3*Real.sqrt (165 : ℝ)) := by
  have hsq : wheelTurnCos (3/8) (1/2) (1/3)^2=(49/1485 : ℝ) := by
    dsimp [wheelTurnCos,triangleAngleCos,triangleAngleDen]
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have hnn : 0≤wheelTurnCos (3/8) (1/2) (1/3) := by
    dsimp [wheelTurnCos,triangleAngleCos,triangleAngleDen]
    positivity
  have hsq2 : (7/(3*Real.sqrt (165 : ℝ)))^2=(49/1485 : ℝ) := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : 0≤7/(3*Real.sqrt (165 : ℝ)) := by positivity
  nlinarith only [hsq,hnn,hsq2,hn]

/-- Actual angle upper bound from a cosine lower bound, with the arccos
branch justified by actual inner-product angle bounds. -/
theorem actual_wheel_angle_le_of_cos_ge (h a b : QuadPt) (c : ℝ)
    (hc0 : -1≤c) (hc1 : c≤1)
    (hcos : c≤Real.cos (actualTriangleAngle h a b)) :
    actualTriangleAngle h a b≤Real.arccos c := by
  have hh := Real.strictAntiOn_arccos.antitoneOn ⟨hc0,hc1⟩
    ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩ hcos
  have hph0 : 0≤actualTriangleAngle h a b := InnerProductGeometry.angle_nonneg _ _
  have hph1 : actualTriangleAngle h a b≤Real.pi := InnerProductGeometry.angle_le_pi _ _
  rwa [Real.arccos_cos hph0 hph1] at hh

theorem actual_wheel_low_product_spoke_contact_turn (h a b : QuadPt)
    (hh : ‖h‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hp0 : (1/3 : ℝ)≤⟪h,a⟫) (hp1 : ⟪h,a⟫≤1/2)
    (hr0 : (1/3 : ℝ)≤⟪h,b⟫) (hr1 : ⟪h,b⟫≤1/2)
    (hq : ⟪a,b⟫=1/2) (hpweak : ⟪h,a⟫≤3/8) :
    actualTriangleAngle h a b≤wheelSpokeAngle := by
  have hc := wheelTurnCos_ge_spoke_ceiling _ _ (1/2) hp0 hp1 hr0 hr1
    (by norm_num) (by norm_num) hpweak
  rw [wheelTurnCos_contact_special] at hc
  have hcos : Real.sqrt (5/33 : ℝ)≤Real.cos (actualTriangleAngle h a b) := by
    rw [actualTriangleAngle_cos h a b hh ha hb,hq]
    exact hc
  apply actual_wheel_angle_le_of_cos_ge h a b _ (by linarith [Real.sqrt_nonneg (5/33 : ℝ)]) ?_ hcos
  have hs := Real.sq_sqrt (show (0 : ℝ)≤5/33 by norm_num)
  have hn := Real.sqrt_nonneg (5/33 : ℝ)
  nlinarith only [hs,hn]

theorem actual_wheel_low_product_spoke_general_turn (h a b : QuadPt)
    (hh : ‖h‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hp0 : (1/3 : ℝ)≤⟪h,a⟫) (hp1 : ⟪h,a⟫≤1/2)
    (hr0 : (1/3 : ℝ)≤⟪h,b⟫) (hr1 : ⟪h,b⟫≤1/2)
    (hq0 : (1/3 : ℝ)≤⟪a,b⟫) (hq1 : ⟪a,b⟫≤1/2)
    (hpweak : ⟪h,a⟫≤3/8) :
    actualTriangleAngle h a b≤wheelIncidentAngle := by
  have hc := (wheelTurnCos_rim_monotone (3/8) (1/2) (1/3) ⟪a,b⟫ hq0).trans
    (wheelTurnCos_ge_spoke_ceiling _ _ _ hp0 hp1 hr0 hr1 hq0 hq1 hpweak)
  rw [wheelTurnCos_incident_special] at hc
  have hcos : 7/(3*Real.sqrt (165 : ℝ))≤Real.cos (actualTriangleAngle h a b) := by
    rw [actualTriangleAngle_cos h a b hh ha hb]
    exact hc
  have hnon : 0≤7/(3*Real.sqrt (165 : ℝ)) := by positivity
  have hsq : (7/(3*Real.sqrt (165 : ℝ)))^2=(49/1485 : ℝ) := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  exact actual_wheel_angle_le_of_cos_ge h a b _ (by linarith) (by nlinarith only [hsq,hnon]) hcos

theorem actual_wheel_angle_ge_of_cos_le (h a b : QuadPt) (c : ℝ)
    (hc0 : -1≤c) (hc1 : c≤1)
    (hcos : Real.cos (actualTriangleAngle h a b)≤c) :
    Real.arccos c≤actualTriangleAngle h a b := by
  have hh := Real.strictAntiOn_arccos.antitoneOn
    ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩ ⟨hc0,hc1⟩ hcos
  have hph0 : 0≤actualTriangleAngle h a b := InnerProductGeometry.angle_nonneg _ _
  have hph1 : actualTriangleAngle h a b≤Real.pi := InnerProductGeometry.angle_le_pi _ _
  rwa [Real.arccos_cos hph0 hph1] at hh

#print axioms actual_wheel_low_product_spoke_contact_turn
#print axioms actual_wheel_low_product_spoke_general_turn
end Erdos1084.PaperBCompletion
