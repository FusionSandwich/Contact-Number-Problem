import Chain3D.PaperBFaceAdmission
import Mathlib.Analysis.Real.Pi.Bounds

namespace Erdos1084.Chain3D.PaperB
open Set
noncomputable def paperBFaceEpsilon : ℝ :=
  Real.arccos (100000/158731 : ℝ)-lensRadius

/-- The actual angular enlargement lies in the range of the clipped-hole theorem. -/
theorem paperBFaceEpsilon_bounds : 0 ≤ paperBFaceEpsilon ∧ paperBFaceEpsilon ≤ Real.pi/2 := by
  have hr := lensRadius_bounds
  have hg := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)
  have hg0 := Real.sqrt_nonneg (2/3 : ℝ)
  have hc : (100000/158731 : ℝ) ≤ Real.sqrt (2/3) := by nlinarith
  have H := Real.arccos_le_arccos hc
  have H' := Real.arccos_le_pi_div_two.mpr (by norm_num : (0 : ℝ) ≤ 100000/158731)
  dsimp [lensRadius] at hr
  unfold paperBFaceEpsilon lensRadius
  constructor <;> linarith

/-- Rational trigonometric envelopes for the ACTUAL epsilon; no trigonometric
values or interval-output propositions are assumed. -/
theorem paperBFaceEpsilon_trig :
    (96275909244/10^11 : ℝ) ≤ Real.cos paperBFaceEpsilon ∧
    Real.cos paperBFaceEpsilon ≤ (96275909245/10^11 : ℝ) ∧
    (27036074034/10^11 : ℝ) ≤ Real.sin paperBFaceEpsilon := by
  let g : ℝ := Real.sqrt (2/3)
  let a : ℝ := Real.sqrt (1-(100000/158731 : ℝ)^2)
  let b : ℝ := Real.sqrt (1/3)
  have hg : (8164965809277/10^13 : ℝ) ≤ g ∧ g ≤ 8164965809278/10^13 := by
    dsimp [g]
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3),Real.sqrt_nonneg (2/3 : ℝ)]
  have ha : (7765978412966/10^13 : ℝ) ≤ a ∧ a ≤ 7765978412967/10^13 := by
    dsimp [a]
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1-(100000/158731 : ℝ)^2),Real.sqrt_nonneg (1-(100000/158731 : ℝ)^2)]
  have hb : (5773502691896/10^13 : ℝ) ≤ b ∧ b ≤ 5773502691897/10^13 := by
    dsimp [b]
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/3),Real.sqrt_nonneg (1/3 : ℝ)]
  have hr := lensRadius_bounds
  have hsin : Real.sin lensRadius = b := by
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr.1.le (by linarith [Real.pi_pos])
    have hsq := Real.sin_sq_add_cos_sq lensRadius
    rw [lensRadius_cos,Real.sq_sqrt (by norm_num)] at hsq
    have hb2 : b^2 = (1/3 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (1/3 : ℝ)]
  have hc : Real.cos paperBFaceEpsilon = (100000/158731 : ℝ)*g+a*b := by
    unfold paperBFaceEpsilon
    rw [Real.cos_sub,Real.cos_arccos (by norm_num) (by norm_num),Real.sin_arccos,
      lensRadius_cos,hsin]
  have hs : Real.sin paperBFaceEpsilon = a*g-(100000/158731 : ℝ)*b := by
    unfold paperBFaceEpsilon
    rw [Real.sin_sub,Real.cos_arccos (by norm_num) (by norm_num),Real.sin_arccos,
      lensRadius_cos,hsin]
  have habL := mul_le_mul ha.1 hb.1 (by norm_num : (0 : ℝ) ≤ 5773502691896/10^13) (by linarith [ha.1] : 0 ≤ a)
  have habU := mul_le_mul ha.2 hb.2 (by linarith [hb.1] : 0 ≤ b) (by norm_num : (0 : ℝ) ≤ 7765978412967/10^13)
  have hagL := mul_le_mul ha.1 hg.1 (by norm_num : (0 : ℝ) ≤ 8164965809277/10^13) (by linarith [ha.1] : 0 ≤ a)
  constructor
  · rw [hc]; nlinarith [hg.1]
  constructor
  · rw [hc]; nlinarith [hg.2]
  · rw [hs]; nlinarith [hb.2]

/-- A rational square-root witness certifies an endpoint of the actual hole
function. The only transcendental input here is the proved epsilon bound. -/
theorem actual_hole_endpoint_certificate (v root y : ℝ)
    (hv : 0 ≤ v) (_hr : 0 ≤ root) (hy : 0 ≤ y)
    (hsq : root^2 ≤ v*(4*(3.14159265358979323846 : ℝ)-v))
    (hcert : 2*(3.14159265358979323847 : ℝ)*(1-(96275909244/10^11 : ℝ))+
      v*(96275909245/10^11 : ℝ)-root*(27036074034/10^11 : ℝ) ≤ y) :
    holePhi paperBFaceEpsilon v ≤ y := by
  have hpL := Real.pi_gt_d20.le
  have hpU := Real.pi_lt_d20.le
  have htrig := paperBFaceEpsilon_trig
  have hcos : Real.cos paperBFaceEpsilon ≤ 1 := Real.cos_le_one _
  have hroot : root ≤ sphericalPerimeterProfile (4*Real.pi) v := by
    unfold sphericalPerimeterProfile
    have H : root^2 ≤ v*(4*Real.pi-v) := by
      nlinarith [mul_nonneg hv (sub_nonneg.mpr hpL)]
    nlinarith [Real.sq_sqrt (show 0 ≤ v*(4*Real.pi-v) from (sq_nonneg root).trans H),
      Real.sqrt_nonneg (v*(4*Real.pi-v))]
  have hsin : 0 ≤ Real.sin paperBFaceEpsilon := by linarith [htrig.2.2]
  unfold holePhi
  split_ifs with H
  · exact hy
  · unfold holeBranch
    have h1 := mul_le_mul hpU (sub_le_sub_left htrig.1 1)
      (by linarith : 0 ≤ 1-Real.cos paperBFaceEpsilon) (by norm_num : (0 : ℝ) ≤ 3.14159265358979323847)
    have h2 := mul_le_mul_of_nonneg_left htrig.2.1 hv
    have h3 := mul_le_mul hroot htrig.2.2 (by norm_num : (0 : ℝ) ≤ 27036074034/10^11)
      (Real.sqrt_nonneg _)
    nlinarith

theorem paperBFaceHole_range : holeThreshold paperBFaceEpsilon ≤ 12 ∧ (12 : ℝ) < 4*Real.pi := by
  have ht := paperBFaceEpsilon_trig
  have hc := Real.cos_le_one paperBFaceEpsilon
  have hp := Real.pi_lt_d20
  have hp0 := Real.pi_gt_three
  unfold holeThreshold
  constructor <;> nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ Real.cos paperBFaceEpsilon by linarith [ht.1])]

theorem actual_hole_le_at_upper (a v : ℝ) (hav : a ≤ v) (hv : 0 ≤ v) (hvU : v ≤ 12) :
    holePhi paperBFaceEpsilon a ≤ holePhi paperBFaceEpsilon v := by
  rw [← holePhi_clip_zero paperBFaceEpsilon a]
  exact holePhi_monotone paperBFaceEpsilon 12 paperBFaceEpsilon_bounds.1
    paperBFaceEpsilon_bounds.2 paperBFaceHole_range.1 paperBFaceHole_range.2
    ⟨le_max_left _ _, max_le (by norm_num) (hav.trans hvU)⟩ ⟨hv,hvU⟩ (max_le hv hav)

noncomputable def rationalFaceEnvelope (g C k A : ℝ) : ℝ :=
  g*A+C-k*sphericalPerimeterProfile (4*Real.pi) A

/-- Two rational root witnesses check one endpoint, including its image range. -/
theorem rational_face_endpoint_certificate (g C k A r v root y : ℝ)
    (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hsq : r^2 ≤ A*(4*(3.14159265358979323846 : ℝ)-A))
    (hval : g*A+C-k*r ≤ v) (hv : 0 ≤ v) (hvU : v ≤ 12)
    (hr : 0 ≤ root) (hy : 0 ≤ y)
    (hroot : root^2 ≤ v*(4*(3.14159265358979323846 : ℝ)-v))
    (hcert : 2*(3.14159265358979323847 : ℝ)*(1-(96275909244/10^11 : ℝ))+
      v*(96275909245/10^11 : ℝ)-root*(27036074034/10^11 : ℝ) ≤ y) :
    rationalFaceEnvelope g C k A ≤ 12 ∧ holePhi paperBFaceEpsilon (rationalFaceEnvelope g C k A) ≤ y := by
  have hrA : r ≤ sphericalPerimeterProfile (4*Real.pi) A := by
    have H : r^2 ≤ A*(4*Real.pi-A) := by
      nlinarith [mul_nonneg hA (sub_nonneg.mpr Real.pi_gt_d20.le)]
    unfold sphericalPerimeterProfile
    nlinarith [Real.sqrt_nonneg (A*(4*Real.pi-A)),
      Real.sq_sqrt (show 0 ≤ A*(4*Real.pi-A) from (sq_nonneg r).trans H)]
  have henv : rationalFaceEnvelope g C k A ≤ v := by
    unfold rationalFaceEnvelope
    nlinarith [mul_le_mul_of_nonneg_left hrA hk]
  exact ⟨henv.trans hvU, (actual_hole_le_at_upper _ v henv hv hvU).trans
    (actual_hole_endpoint_certificate v root y hv hr hy hroot hcert)⟩

/-- Admission of a numerical face piece from its TWO certified endpoints.
The genuine face free area z, its area interval and its envelope bound are explicit. -/
theorem numerical_face_piece_admission (g C k l u A z q c : ℝ)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hu : u ≤ 4*Real.pi)
    (hA : A ∈ Icc l u) (hz : 0 ≤ z)
    (hzF : z ≤ rationalFaceEnvelope g C k A)
    (hlU : rationalFaceEnvelope g C k l ≤ 12)
    (huU : rationalFaceEnvelope g C k u ≤ 12)
    (hlprice : holePhi paperBFaceEpsilon (rationalFaceEnvelope g C k l) ≤ q*l+c)
    (huprice : holePhi paperBFaceEpsilon (rationalFaceEnvelope g C k u) ≤ q*u+c) :
    holePhi paperBFaceEpsilon z ≤ q*A+c := by
  have hf : ConvexOn ℝ (Icc l u) (rationalFaceEnvelope g C k) :=
    (affine_sub_perimeter_convex (4*Real.pi) g C k hk).subset
      (fun a ha => ⟨hl.trans ha.1,ha.2.trans hu⟩) (convex_Icc _ _)
  have hpoint := facial_scalar_endpoint_bound _ l u A hf hA
  have hU : rationalFaceEnvelope g C k A ≤ 12 := hpoint.trans (max_le hlU huU)
  have H := hole_face_affine_certificate paperBFaceEpsilon 12 l u A q c
    (rationalFaceEnvelope g C k) paperBFaceEpsilon_bounds.1 paperBFaceEpsilon_bounds.2
    paperBFaceHole_range.1 paperBFaceHole_range.2 (by norm_num) hf hlU huU hA hlprice huprice
  exact (actual_hole_le_at_upper z _ hzF (hz.trans hzF) hU).trans H

theorem actual_hole_zero_below (v : ℝ) (hv : v ≤ (2339915231/10^10 : ℝ)) :
    holePhi paperBFaceEpsilon v = 0 := by
  have ht := paperBFaceEpsilon_trig
  have hc := Real.cos_le_one paperBFaceEpsilon
  have H := mul_le_mul Real.pi_gt_d20.le (sub_le_sub_left ht.2.1 1)
    (by norm_num : (0 : ℝ) ≤ 1-(96275909245/10^11 : ℝ)) Real.pi_pos.le
  have hvT : v ≤ holeThreshold paperBFaceEpsilon := by unfold holeThreshold; nlinarith
  simp [holePhi,hvT]

theorem rational_face_endpoint_upper (g C k A r v : ℝ) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hsq : r^2 ≤ A*(4*(3.14159265358979323846 : ℝ)-A))
    (hval : g*A+C-k*r ≤ v) : rationalFaceEnvelope g C k A ≤ v := by
  have H : r^2 ≤ A*(4*Real.pi-A) := by
    nlinarith [mul_nonneg hA (sub_nonneg.mpr Real.pi_gt_d20.le)]
  have hroot : r ≤ sphericalPerimeterProfile (4*Real.pi) A := by
    unfold sphericalPerimeterProfile
    nlinarith [Real.sqrt_nonneg (A*(4*Real.pi-A)),
      Real.sq_sqrt (show 0 ≤ A*(4*Real.pi-A) from (sq_nonneg r).trans H)]
  unfold rationalFaceEnvelope
  nlinarith [mul_le_mul_of_nonneg_left hroot hk]


#print axioms paperBFaceEpsilon_trig
#print axioms numerical_face_piece_admission
#print axioms actual_hole_zero_below
end Erdos1084.Chain3D.PaperB
