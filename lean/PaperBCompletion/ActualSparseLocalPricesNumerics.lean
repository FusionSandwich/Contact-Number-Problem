import PaperBCompletion.ActualSparseLocalPricesCosine
import Chain3D.PaperBLensEvaluation
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exact numerical bounds for the ACTUAL cap and contact lens. -/
namespace Erdos1084.PaperBCompletion
open Erdos1084.Chain3D.PaperB

 theorem sparse_gamma_bounds :
    (816496580927725/10^15 : ℝ)≤Real.sqrt (2/3) ∧
    Real.sqrt (2/3)≤(816496580927727/10^15 : ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2/3)
  have hn := Real.sqrt_nonneg (2/3 : ℝ)
  constructor <;> nlinarith

 theorem sparse_lensRadius_lower :
    (6154797086703/10^13 : ℝ)≤lensRadius := by
  have H := sparse_cos_lower_fourteen (6154797086703/10^13 : ℝ) (by norm_num)
  have hnum : (816496580927727/10^15 : ℝ)≤
      1-(6154797086703/10^13 : ℝ)^2/2+(6154797086703/10^13 : ℝ)^4/24-
      (6154797086703/10^13 : ℝ)^6/720+(6154797086703/10^13 : ℝ)^8/40320-
      (6154797086703/10^13 : ℝ)^10/3628800+(6154797086703/10^13 : ℝ)^12/479001600-
      (6154797086703/10^13 : ℝ)^14/87178291200 := by norm_num
  have hc := sparse_gamma_bounds.2.trans (hnum.trans H)
  have ha := Real.arccos_le_arccos hc
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d20])] at ha
  exact ha

 theorem sparse_contact_lens_formula :
    lensClosed (1/2)=2*Real.pi/3-4*Real.sqrt (2/3)*lensRadius := by
  have hh : Real.arccos (1/2 : ℝ)=Real.pi/3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hn : Real.arccos (- (1/2 : ℝ))=2*Real.pi/3 := by
    rw [Real.arccos_neg,hh]
    ring
  change 2*Real.pi-2*Real.arccos (3*(1/2 : ℝ)-2)-4*Real.sqrt (2/3)*
      Real.arccos (Real.sqrt (2*(1-(1/2 : ℝ))/(1+1/2))) = _
  rw [show 3*(1/2 : ℝ)-2= -(1/2 : ℝ) by norm_num,
    show 2*(1-(1/2 : ℝ))/(1+1/2)=2/3 by norm_num,hn]
  unfold lensRadius
  ring

 theorem sparse_contact_lens_upper : lensClosed (1/2)≤(84246791357/10^12 : ℝ) := by
  rw [sparse_contact_lens_formula]
  have hg := sparse_gamma_bounds.1
  have hr := sparse_lensRadius_lower
  have hprod := mul_le_mul hg hr (by norm_num : (0 : ℝ)≤6154797086703/10^13)
    (Real.sqrt_nonneg (2/3 : ℝ))
  have hp := Real.pi_lt_d20
  nlinarith only [hprod,hp]

 theorem sparse_R_cap_lower :
    (1152985986532/10^12 : ℝ)≤2*Real.pi*(1-Real.sqrt (2/3)) := by
  have hg := sparse_gamma_bounds.2
  have hprod := mul_le_mul (le_of_lt Real.pi_gt_d20)
    (show (1-816496580927727/10^15 : ℝ)≤1-Real.sqrt (2/3) by linarith)
    (by norm_num : (0 : ℝ)≤1-816496580927727/10^15) Real.pi_pos.le
  nlinarith only [hprod]

#print axioms sparse_gamma_bounds
#print axioms sparse_lensRadius_lower
#print axioms sparse_contact_lens_formula
#print axioms sparse_contact_lens_upper
#print axioms sparse_R_cap_lower
end Erdos1084.PaperBCompletion
