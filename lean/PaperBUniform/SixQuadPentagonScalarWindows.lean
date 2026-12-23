import PaperBUniform.SixQuadPentagonPentagonExposure
import PaperBCompletion.ActualSparseLocalPricesNumerics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Rational outward bounds for the original two-face exposure.
The increase in the perimeter contribution dominates the decrease in
the short-lens term, so the whole envelope is bounded at the right endpoint. -/
namespace Erdos1084.PaperBUniform

open Set Chain3D Chain3D.PaperB PaperBCompletion

noncomputable section

local notation "πl" => (3.14159265358979323846:ℝ)
local notation "πu" => (3.14159265358979323847:ℝ)
local notation "c₀" => (100000/158731:ℝ)

theorem pentagon_physical_free_base_upper : pentagonPhysicalFreeBase ≤ 4.536000 := by
  have hθCos : (1/3:ℝ) ≤ Real.cos 1.23095941 :=
    le_trans (by norm_num) (sparse_cos_lower_fourteen _ (by norm_num))
  have hHCos : (1/9:ℝ) ≤ Real.cos 1.45945531 :=
    le_trans (by norm_num) (sparse_cos_lower_fourteen _ (by norm_num))
  have hSqrt : (1:ℝ)/Real.sqrt 6 ≤ 0.4082482905 := by
    have h := Real.le_sqrt_of_sq_le (show (1/0.4082482905:ℝ)^2 ≤ 6 by norm_num)
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 6))).mpr
    have H := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 0.4082482905 by norm_num)
    linarith only [H]
  have hJCos : (1:ℝ)/Real.sqrt 6 ≤ Real.cos 1.15026199 :=
    hSqrt.trans (le_trans (by norm_num) (sparse_cos_lower_fourteen _ (by norm_num)))
  have hθ := Real.arccos_le_arccos hθCos
  have hH := Real.arccos_le_arccos hHCos
  have hJ := Real.arccos_le_arccos hJCos
  rw [Real.arccos_cos (by norm_num) (by linarith only [Real.pi_gt_three])] at hθ hH hJ
  unfold pentagonPhysicalFreeBase triangleBaseArea triangleThreshold
  linarith only [hθ,hH,hJ,Real.pi_lt_d20]

theorem quad_Rfree_monotone : MonotoneOn quadRFreeUpper (Icc (0:ℝ) (7/20)) := by
  intro x hx y hy hxy
  have hinArg {w : ℝ} (hw : w ∈ Icc (0:ℝ) (7/20)) :
      0 ≤ 1/2-w/4 ∧ 1/2-w/4 ≤ 1/2 := by
    exact ⟨by linarith only [hw.2], by linarith only [hw.1]⟩
  have hHalf : Real.arccos (1/2:ℝ) = Real.pi/3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity)
      (by linarith only [Real.pi_pos])]
  have hP {w : ℝ} (hw : w ∈ Icc (0:ℝ) (7/20)) :
      4*Real.pi/3 ≤ quadPerimeterBound w ∧ quadPerimeterBound w ≤ 2*Real.pi := by
    have hlo := Real.arccos_le_arccos (hinArg hw).2
    have hhi := Real.arccos_le_arccos (hinArg hw).1
    rw [hHalf] at hlo
    rw [Real.arccos_zero] at hhi
    unfold quadPerimeterBound
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  let P := quadPerimeterBound
  have hDiff : y-x ≤ P y-P x := by
    have hAngles := Real.arccos_le_arccos (show 1/2-y/4 ≤ 1/2-x/4 by
      linarith only [hxy])
    have hCos {w : ℝ} (hw : w ∈ Icc (0:ℝ) (7/20)) :
        Real.cos (Real.arccos (1/2-w/4)) = 1/2-w/4 :=
      Real.cos_arccos (by linarith only [(hinArg hw).1]) (by linarith only [(hinArg hw).2])
    have hLip := Real.abs_cos_sub_cos_le (Real.arccos (1/2-x/4)) (Real.arccos (1/2-y/4))
    rw [hCos hx, hCos hy,
      abs_of_nonneg (by linarith only [hxy]), abs_of_nonpos (sub_nonpos.mpr hAngles)] at hLip
    dsimp [P, quadPerimeterBound]
    linarith only [hLip]
  have hPx0 : 0 ≤ P x := by linarith only [(hP hx).1, Real.pi_pos]
  have hPy0 : 0 ≤ P y := by linarith only [(hP hy).1, Real.pi_pos]
  have hPx2 := pow_le_pow_left₀ hPx0 (hP hx).2 2
  have hPy2 := pow_le_pow_left₀ hPy0 (hP hy).2 2
  have hPxy : P x ≤ P y := by linarith only [hDiff, hxy]
  have hPxPy := pow_le_pow_left₀ hPx0 hPxy 2
  let A := Real.sqrt (4*Real.pi^2-(P x)^2)
  let B := Real.sqrt (4*Real.pi^2-(P y)^2)
  have hAB : B ≤ A := Real.sqrt_le_sqrt (by linarith only [hPxPy])
  have hA2 : A^2 = 4*Real.pi^2-(P x)^2 := Real.sq_sqrt (by linarith only [hPx2])
  have hB2 : B^2 = 4*Real.pi^2-(P y)^2 := Real.sq_sqrt (by linarith only [hPy2])
  have hA : A ≤ 2*Real.pi := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [sq_nonneg (P x)]⟩
  have hSqDiff : (4*Real.pi)*((2/3:ℝ)*(y-x)) ≤ (4*Real.pi)*(A-B) := calc
    _ = (8*Real.pi/3)*(y-x) := by ring
    _ ≤ (8*Real.pi/3)*(P y-P x) := mul_le_mul_of_nonneg_left hDiff (by positivity)
    _ ≤ (P y+P x)*(P y-P x) := mul_le_mul_of_nonneg_right
      (by linarith only [(hP hx).1, (hP hy).1]) (sub_nonneg.mpr hPxy)
    _ = (A+B)*(A-B) := by nlinarith only [hA2, hB2]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hA, hAB]) (sub_nonneg.mpr hAB)
  have hDecrease := (mul_le_mul_iff_of_pos_left (by positivity : 0 < 4*Real.pi)).mp hSqDiff
  have hRate : 3*lensClosed (1/2) ≤ Real.sqrt (2/3)*(2/3) := by
    linarith only [sparse_contact_lens_upper, sparse_gamma_bounds.1]
  have hGain := mul_le_mul_of_nonneg_left hDecrease (Real.sqrt_nonneg (2/3:ℝ))
  have hLoss := mul_le_mul_of_nonneg_right hRate (sub_nonneg.mpr hxy)
  change Real.sqrt (2/3)*(2*Real.pi-A)-2*Real.pi*(1-Real.sqrt (2/3))+
      (2-3*x)*lensClosed (1/2) ≤
    Real.sqrt (2/3)*(2*Real.pi-B)-2*Real.pi*(1-Real.sqrt (2/3))+
      (2-3*y)*lensClosed (1/2)
  linarith only [hGain,hLoss]

theorem quad_Rfree_upper_of_endpoint
    {w hi angle root upper : ℝ} (hw : w ∈ Icc (0:ℝ) hi) (hhi : hi ≤ 7/20)
    (ha : 0 ≤ angle) (hapi : angle ≤ Real.pi)
    (hCos : Real.cos angle ≤ 1/2-hi/4)
    (hRoot : root^2 ≤ 4*πl^2-(4*angle)^2)
    (hArea : 0 ≤ 2*πu-root)
    (hCoeff : (816496580927727/10^15:ℝ)*(2*πu-root)-1152985986532/10^12+
      (2-3*hi)*(84246791357/10^12) ≤ upper) :
    quadRFreeUpper w ≤ upper := by
  refine (quad_Rfree_monotone ⟨hw.1,hw.2.trans hhi⟩ ⟨hw.1.trans hw.2,hhi⟩ hw.2).trans ?_
  have hAng := Real.arccos_le_arccos hCos
  rw [Real.arccos_cos ha hapi] at hAng
  have hP : quadPerimeterBound hi ≤ 4*angle := by unfold quadPerimeterBound; linarith only [hAng]
  have hP0 : 0 ≤ quadPerimeterBound hi := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  have hRoot' : root^2 ≤ 4*Real.pi^2-(quadPerimeterBound hi)^2 := by
    have hP₂ := pow_le_pow_left₀ hP0 hP 2
    have hPi₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ πl) Real.pi_gt_d20.le 2
    linarith only [hRoot,hP₂,hPi₂]
  have hQ : smallSphericalAreaBound (quadPerimeterBound hi) ≤ 2*πu-root := by
    have H := Real.le_sqrt_of_sq_le hRoot'
    unfold smallSphericalAreaBound
    linarith only [H,Real.pi_lt_d20]
  have hGamma := sparse_gamma_bounds.2
  have hQscale := (mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hGamma hArea)
  have hCoeff0 : 0 ≤ 2-3*hi := by linarith only [hhi]
  have hLens := mul_le_mul_of_nonneg_left sparse_contact_lens_upper hCoeff0
  unfold quadRFreeUpper
  linarith only [hQscale,hLens,sparse_R_cap_lower,hCoeff]

theorem quad_physical_free_upper_of_Rfree_bound {w G root upper : ℝ}
    (hw : 0 ≤ quadRFreeUpper w) (hG : quadRFreeUpper w ≤ G) (hG12 : G ≤ 12)
    (hRoot : 0 ≤ root) (hUpper : 0 ≤ upper)
    (hSqrt : root^2 ≤ G*(4*πl-G))
    (hCert : 2*πu*(1-(96275909244/10^11 : ℝ))+
      G*(96275909245/10^11 : ℝ)-root*(27036074034/10^11 : ℝ) ≤ upper) :
    holePhi paperBFaceEpsilon (quadRFreeUpper w) ≤ upper := by
  have hE := paperBFaceEpsilon_bounds
  have hT : holeThreshold paperBFaceEpsilon ≤ 12 := by
    have hC := paperBFaceEpsilon_trig.1
    have hC1 := Real.cos_le_one paperBFaceEpsilon
    have H := mul_le_mul (show 2*Real.pi ≤ 2*πu by linarith only [Real.pi_lt_d20])
      (show 1-Real.cos paperBFaceEpsilon ≤ (1:ℝ)/10 by linarith only [hC])
      (sub_nonneg.mpr hC1) (by norm_num)
    unfold holeThreshold
    linarith only [H]
  have hMono := holePhi_monotone paperBFaceEpsilon 12 hE.1 hE.2 hT
    (by linarith only [Real.pi_gt_d20])
  exact (hMono ⟨hw,hG.trans hG12⟩ ⟨hw.trans hG,hG12⟩ hG).trans
    (actual_hole_endpoint_certificate _ _ _ (hw.trans hG) hRoot hUpper hSqrt hCert)

theorem quad_physical_free_first_window {w : ℝ} (hw : w ∈ Icc (0:ℝ) 0.001)
    (hG0 : 0 ≤ quadRFreeUpper w) : holePhi paperBFaceEpsilon (quadRFreeUpper w) ≤ 0.00727621 := by
  have hCos : Real.cos (1.04748621:ℝ) ≤ 1/2-0.001/4 :=
    (faceEnvelope_cos_upper_sixteen _ (by norm_num)).trans (by norm_num)
  have hG : quadRFreeUpper w ≤ 0.32272556 :=
    quad_Rfree_upper_of_endpoint (root:=4.68217682) hw (by norm_num)
      (by norm_num) (by linarith only [Real.pi_gt_three]) hCos (by norm_num)
      (by norm_num) (by norm_num)
  exact quad_physical_free_upper_of_Rfree_bound (root:=1.98779707) hG0 hG
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms pentagon_physical_free_base_upper
#print axioms quad_Rfree_monotone
#print axioms quad_Rfree_upper_of_endpoint
#print axioms quad_physical_free_upper_of_Rfree_bound
#print axioms quad_physical_free_first_window

end

end Erdos1084.PaperBUniform
