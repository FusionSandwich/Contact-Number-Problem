import PaperBCompletion.WheelLensLossParameters
import Mathlib.Tactic.Positivity

/-! Exact analytic angle contradictions for two wheel distortions.
No decimal or Taylor certificate is supplied. -/
namespace Erdos1084.PaperBCompletion

noncomputable def wheelSpokeAngle : ℝ := Real.arccos (Real.sqrt (5/33 : ℝ))
noncomputable def wheelIncidentAngle : ℝ := Real.arccos (7/(3*Real.sqrt (165 : ℝ)))
noncomputable def wheelRimAngle : ℝ := Real.arccos (1/9 : ℝ)

theorem wheel_cos_three_threshold : Real.cos (3*triangleThreshold)=(-23/27 : ℝ) := by
  rw [Real.cos_three_mul,triangleThreshold_cos]
  norm_num

theorem wheel_cos_two_threshold : Real.cos (2*triangleThreshold)=(-7/9 : ℝ) := by
  rw [Real.cos_two_mul,triangleThreshold_cos]
  norm_num

theorem wheel_two_rims_angle_gt :
    2*Real.pi<3*triangleThreshold+2*Real.arccos (1/6 : ℝ) := by
  have ht := triangleThreshold_bounds
  have ha0 := Real.arccos_nonneg (1/6 : ℝ)
  have ha1 := Real.arccos_lt_pi_div_two.mpr (show (0 : ℝ)<1/6 by norm_num)
  have hca : Real.cos (2*Real.arccos (1/6 : ℝ))=(-17/18 : ℝ) := by
    rw [Real.cos_two_mul, Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  have hcr : Real.cos (2*Real.pi-3*triangleThreshold)=(-23/27 : ℝ) := by
    rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,wheel_cos_three_threshold]
    norm_num
  by_contra hn
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0≤2*Real.arccos (1/6 : ℝ) by linarith)
    (show 2*Real.pi-3*triangleThreshold≤Real.pi by linarith [ht.1])
    (show 2*Real.arccos (1/6 : ℝ)≤2*Real.pi-3*triangleThreshold by linarith)
  rw [hca,hcr] at hh
  norm_num at hh

theorem wheelSpokeAngle_data :
    0<wheelSpokeAngle ∧ wheelSpokeAngle<Real.pi/2 ∧
    Real.cos wheelSpokeAngle^2=(5/33 : ℝ) ∧ Real.pi/3<wheelSpokeAngle := by
  have hs0 := Real.sqrt_nonneg (5/33 : ℝ)
  have hs2 := Real.sq_sqrt (show (0 : ℝ)≤5/33 by norm_num)
  have hspos : 0<Real.sqrt (5/33 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : Real.sqrt (5/33 : ℝ)<1 := by nlinarith only [hs0,hs2]
  have hc : Real.cos wheelSpokeAngle=Real.sqrt (5/33 : ℝ) :=
    Real.cos_arccos (by linarith) hs1.le
  have ha0 : 0<wheelSpokeAngle := by
    exact Real.arccos_pos.mpr hs1
  have ha1 : wheelSpokeAngle<Real.pi/2 := Real.arccos_lt_pi_div_two.mpr hspos
  have ha3 : Real.pi/3<wheelSpokeAngle := by
    by_contra hn
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi ha0.le
      (show Real.pi/3≤Real.pi by linarith [Real.pi_pos]) (le_of_not_gt hn)
    rw [Real.cos_pi_div_three,hc] at hh
    nlinarith only [hh,hs2]
  exact ⟨ha0,ha1,by rw [hc]; exact hs2,ha3⟩

theorem wheelIncidentAngle_data :
    0<wheelIncidentAngle ∧ wheelIncidentAngle<Real.pi/2 ∧
    Real.cos wheelIncidentAngle^2=(49/1485 : ℝ) ∧
    Real.cos wheelSpokeAngle*Real.cos wheelIncidentAngle=(7/99 : ℝ) := by
  have hr := Real.sqrt_nonneg (165 : ℝ)
  have hr2 := Real.sq_sqrt (show (0 : ℝ)≤165 by norm_num)
  have hrpos : 0<Real.sqrt (165 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hq0 : 0<7/(3*Real.sqrt (165 : ℝ)) := by positivity
  have hq1 : 7/(3*Real.sqrt (165 : ℝ))<1 := by
    apply (div_lt_one (by positivity : 0<(3 : ℝ)*Real.sqrt 165)).2
    nlinarith only [hr,hr2]
  have hc : Real.cos wheelIncidentAngle=7/(3*Real.sqrt (165 : ℝ)) :=
    Real.cos_arccos (by linarith) hq1.le
  have hc2 : Real.cos wheelIncidentAngle^2=(49/1485 : ℝ) := by
    rw [hc,div_pow,mul_pow,hr2]
    norm_num
  have hprod0 : 0≤Real.cos wheelSpokeAngle*Real.cos wheelIncidentAngle := by
    rw [hc]
    have hcs : Real.cos wheelSpokeAngle=Real.sqrt (5/33 : ℝ) :=
      Real.cos_arccos (by linarith [Real.sqrt_nonneg (5/33 : ℝ)]) (by nlinarith [Real.sq_sqrt (show (0 : ℝ)≤5/33 by norm_num),Real.sqrt_nonneg (5/33 : ℝ)])
    rw [hcs]
    positivity
  have hprod2 : (Real.cos wheelSpokeAngle*Real.cos wheelIncidentAngle)^2=(7/99 : ℝ)^2 := by
    rw [mul_pow,wheelSpokeAngle_data.2.2.1,hc2]
    norm_num
  exact ⟨Real.arccos_pos.mpr hq1,Real.arccos_lt_pi_div_two.mpr hq0,hc2,by nlinarith only [hprod0,hprod2]⟩

theorem wheel_incident_angle_lt :
    3*triangleThreshold+wheelSpokeAngle+wheelIncidentAngle<2*Real.pi := by
  have ht := triangleThreshold_bounds
  have ha := wheelSpokeAngle_data
  have hb := wheelIncidentAngle_data
  have hsa : Real.sin wheelSpokeAngle^2=(28/33 : ℝ) := by
    nlinarith only [Real.sin_sq_add_cos_sq wheelSpokeAngle,ha.2.2.1]
  have hsb : Real.sin wheelIncidentAngle^2=(1436/1485 : ℝ) := by
    nlinarith only [Real.sin_sq_add_cos_sq wheelIncidentAngle,hb.2.2.1]
  have hss : (Real.sin wheelSpokeAngle*Real.sin wheelIncidentAngle)^2=(40208/49005 : ℝ) := by
    rw [mul_pow,hsa,hsb]
    norm_num
  have hsslt : Real.sin wheelSpokeAngle*Real.sin wheelIncidentAngle<(274/297 : ℝ) := by
    nlinarith only [hss]
  have hc : (-23/27 : ℝ)<Real.cos (wheelSpokeAngle+wheelIncidentAngle) := by
    rw [Real.cos_add,hb.2.2.2]
    linarith only [hsslt]
  have hcr : Real.cos (2*Real.pi-3*triangleThreshold)=(-23/27 : ℝ) := by
    rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,wheel_cos_three_threshold]
    norm_num
  by_contra hn
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0≤2*Real.pi-3*triangleThreshold by linarith [ht.2,Real.pi_pos])
    (show wheelSpokeAngle+wheelIncidentAngle≤Real.pi by linarith [ha.2.1,hb.2.1])
    (show 2*Real.pi-3*triangleThreshold≤wheelSpokeAngle+wheelIncidentAngle by linarith)
  rw [hcr] at hh
  linarith only [hh,hc]

theorem wheelRimAngle_data :
    0<wheelRimAngle ∧ wheelRimAngle<Real.pi/2 ∧
    Real.cos wheelRimAngle=(1/9 : ℝ) ∧ Real.pi/3<wheelRimAngle := by
  have ha0 : 0<wheelRimAngle := Real.arccos_pos.mpr (by norm_num)
  have ha1 : wheelRimAngle<Real.pi/2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hc : Real.cos wheelRimAngle=(1/9 : ℝ) := Real.cos_arccos (by norm_num) (by norm_num)
  have ha3 : Real.pi/3<wheelRimAngle := by
    by_contra hn
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi ha0.le
      (show Real.pi/3≤Real.pi by linarith [Real.pi_pos]) (le_of_not_gt hn)
    rw [Real.cos_pi_div_three,hc] at hh
    norm_num at hh
  exact ⟨ha0,ha1,hc,ha3⟩

theorem wheel_nonincident_angle_lt :
    2*triangleThreshold+2*wheelSpokeAngle+wheelRimAngle<2*Real.pi := by
  have ht := triangleThreshold_bounds
  have ha := wheelSpokeAngle_data
  have hc := wheelRimAngle_data
  have hca : Real.cos (2*wheelSpokeAngle)=(-23/33 : ℝ) := by
    rw [Real.cos_two_mul,ha.2.2.1]
    norm_num
  have hsa : Real.sin (2*wheelSpokeAngle)^2=(560/1089 : ℝ) := by
    nlinarith only [Real.sin_sq_add_cos_sq (2*wheelSpokeAngle),hca]
  have hsc : Real.sin wheelRimAngle^2=(80/81 : ℝ) := by
    nlinarith only [Real.sin_sq_add_cos_sq wheelRimAngle,hc.2.2.1]
  have hprod0 : 0≤Real.sin (2*wheelSpokeAngle)*Real.sin wheelRimAngle :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ha.1]) (by linarith [ha.2.1]))
      (Real.sin_nonneg_of_nonneg_of_le_pi hc.1.le (by linarith [hc.2.1,Real.pi_pos]))
  have hprod2 : (Real.sin (2*wheelSpokeAngle)*Real.sin wheelRimAngle)^2=(44800/88209 : ℝ) := by
    rw [mul_pow,hsa,hsc]
    norm_num
  have hprod : (208/297 : ℝ)<Real.sin (2*wheelSpokeAngle)*Real.sin wheelRimAngle := by
    nlinarith only [hprod0,hprod2]
  have hcos : Real.cos (2*wheelSpokeAngle+wheelRimAngle)<(-7/9 : ℝ) := by
    rw [Real.cos_add,hca,hc.2.2.1]
    linarith only [hprod]
  have hflip : Real.cos (2*Real.pi-(2*wheelSpokeAngle+wheelRimAngle))=
      Real.cos (2*wheelSpokeAngle+wheelRimAngle) := by
    rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
    ring
  by_contra hn
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0≤2*Real.pi-(2*wheelSpokeAngle+wheelRimAngle) by linarith [ha.2.1,hc.2.1,Real.pi_pos])
    (show 2*triangleThreshold≤Real.pi by linarith [ht.2])
    (show 2*Real.pi-(2*wheelSpokeAngle+wheelRimAngle)≤2*triangleThreshold by linarith)
  rw [hflip,wheel_cos_two_threshold] at hh
  linarith only [hh,hcos]

#print axioms wheel_two_rims_angle_gt
#print axioms wheel_incident_angle_lt
#print axioms wheel_nonincident_angle_lt
end Erdos1084.PaperBCompletion
