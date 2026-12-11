import PaperBUniform.LensTaylorUpper

/-! Cosines at the three rational enclosure points are bounded by repeated
angle doubling. Every interval endpoint and each rounding step is rational. -/
namespace Erdos1084.PaperBUniform

private theorem cosine_seed (x lo hi : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hl : lo ≤ 1 - x^2/2) (hu : 1 - x^2/2 + x^4*(5/96) ≤ hi) :
    lo ≤ Real.cos x ∧ Real.cos x ≤ hi := by
  have hb := (abs_le.mp (Real.cos_bound (by rwa [abs_of_nonneg hx]))).2
  rw [abs_of_nonneg hx] at hb
  exact ⟨hl.trans Real.one_sub_sq_div_two_le_cos, by linarith only [hb,hu]⟩

private theorem cosine_double (x lo hi L U : ℝ) (hlo : 0 ≤ lo)
    (h : lo ≤ Real.cos x ∧ Real.cos x ≤ hi)
    (hL : L ≤ 2*lo^2-1) (hU : 2*hi^2-1 ≤ U) :
    L ≤ Real.cos (2*x) ∧ Real.cos (2*x) ≤ U := by
  have hleft := pow_le_pow_left₀ hlo h.1 2
  have hright := pow_le_pow_left₀ (hlo.trans h.1) h.2 2
  rw [Real.cos_two_mul]
  constructor <;> linarith only [hleft,hright,hL,hU]

private theorem cosine_upper_radius : Real.cos (0.626645 : ℝ) ≤ 0.81 := by
  have h0 := cosine_seed (0.626645 / 512) (999999251014793 / 1000000000000000) (999999251014911 / 1000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := cosine_double (0.626645 / 512) _ _ (999997004060293 / 1000000000000000) (999997004060766 / 1000000000000000)
    (by norm_num) h0 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 512) = (0.626645 / 256 : ℝ) by norm_num] at h1
  have h2 := cosine_double (0.626645 / 256) _ _ (999988016259123 / 1000000000000000) (999988016261016 / 1000000000000000)
    (by norm_num) h1 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 256) = (0.626645 / 128 : ℝ) by norm_num] at h2
  have h3 := cosine_double (0.626645 / 128) _ _ (999952065323712 / 1000000000000000) (999952065331285 / 1000000000000000)
    (by norm_num) h2 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 128) = (0.626645 / 64 : ℝ) by norm_num] at h3
  have h4 := cosine_double (0.626645 / 64) _ _ (999808265890314 / 1000000000000000) (999808265920605 / 1000000000000000)
    (by norm_num) h3 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 64) = (0.626645 / 32 : ℝ) by norm_num] at h4
  have h5 := cosine_double (0.626645 / 32) _ _ (999233137085193 / 1000000000000000) (999233137206335 / 1000000000000000)
    (by norm_num) h4 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 32) = (0.626645 / 16 : ℝ) by norm_num] at h5
  have h6 := cosine_double (0.626645 / 16) _ _ (996933724498232 / 1000000000000000) (996933724982429 / 1000000000000000)
    (by norm_num) h5 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 16) = (0.626645 / 8 : ℝ) by norm_num] at h6
  have h7 := cosine_double (0.626645 / 8) _ _ (987753702083833 / 1000000000000000) (987753704014683 / 1000000000000000)
    (by norm_num) h6 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 8) = (0.626645 / 4 : ℝ) by norm_num] at h7
  have h8 := cosine_double (0.626645 / 4) _ _ (951314751960635 / 1000000000000000) (951314759589452 / 1000000000000000)
    (by norm_num) h7 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 4) = (0.626645 / 2 : ℝ) by norm_num] at h8
  have h9 := cosine_double (0.626645 / 2) _ _ (809999514595848 / 1000000000000000) (809999543625474 / 1000000000000000)
    (by norm_num) h8 (by norm_num) (by norm_num)
  rw [show 2*(0.626645 / 2) = (0.626645 : ℝ) by norm_num] at h9
  linarith only [h9.2]

private theorem cosine_lower_third : (1/3 : ℝ) ≤ Real.cos 1.230956 := by
  have h0 := cosine_seed (1.230956 / 512) (999997109884884 / 1000000000000000) (999997109886625 / 1000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := cosine_double (1.230956 / 512) _ _ (999988439556241 / 1000000000000000) (999988439563206 / 1000000000000000)
    (by norm_num) h0 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 512) = (1.230956 / 256 : ℝ) by norm_num] at h1
  have h2 := cosine_double (1.230956 / 256) _ _ (999953758492251 / 1000000000000000) (999953758520112 / 1000000000000000)
    (by norm_num) h1 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 256) = (1.230956 / 128 : ℝ) by norm_num] at h2
  have h3 := cosine_double (1.230956 / 128) _ _ (999815038245558 / 1000000000000000) (999815038356997 / 1000000000000000)
    (by norm_num) h2 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 128) = (1.230956 / 64 : ℝ) by norm_num] at h3
  have h4 := cosine_double (1.230956 / 64) _ _ (999260221403933 / 1000000000000000) (999260221849607 / 1000000000000000)
    (by norm_num) h3 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 64) = (1.230956 / 32 : ℝ) by norm_num] at h4
  have h5 := cosine_double (1.230956 / 32) _ _ (997041980160474 / 1000000000000000) (997041981941852 / 1000000000000000)
    (by norm_num) h4 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 32) = (1.230956 / 16 : ℝ) by norm_num] at h5
  have h6 := cosine_double (1.230956 / 16) _ _ (988185420404638 / 1000000000000000) (988185427509073 / 1000000000000000)
    (by norm_num) h5 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 16) = (1.230956 / 8 : ℝ) by norm_num] at h6
  have h7 := cosine_double (1.230956 / 8) _ _ (953020850200582 / 1000000000000000) (953020878282579 / 1000000000000000)
    (by norm_num) h6 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 8) = (1.230956 / 4 : ℝ) by norm_num] at h7
  have h8 := cosine_double (1.230956 / 4) _ _ (816497481834080 / 1000000000000000) (816497588884997 / 1000000000000000)
    (by norm_num) h7 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 4) = (1.230956 / 2 : ℝ) by norm_num] at h8
  have h9 := cosine_double (1.230956 / 2) _ _ (333336275682787 / 1000000000000000) (333336625310028 / 1000000000000000)
    (by norm_num) h8 (by norm_num) (by norm_num)
  rw [show 2*(1.230956 / 2) = (1.230956 : ℝ) by norm_num] at h9
  linarith only [h9.1]

private theorem cosine_lower_other : (23/72 : ℝ) ≤ Real.cos 1.24565 := by
  have h0 := cosine_seed (1.24565 / 512) (999997040474085 / 1000000000000000) (999997040475911 / 1000000000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := cosine_double (1.24565 / 512) _ _ (999988161913857 / 1000000000000000) (999988161921162 / 1000000000000000)
    (by norm_num) h0 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 512) = (1.24565 / 256 : ℝ) by norm_num] at h1
  have h2 := cosine_double (1.24565 / 256) _ _ (999952647935708 / 1000000000000000) (999952647964929 / 1000000000000000)
    (by norm_num) h1 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 256) = (1.24565 / 128 : ℝ) by norm_num] at h2
  have h3 := cosine_double (1.24565 / 128) _ _ (999810596227267 / 1000000000000000) (999810596344147 / 1000000000000000)
    (by norm_num) h2 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 128) = (1.24565 / 64 : ℝ) by norm_num] at h3
  have h4 := cosine_double (1.24565 / 64) _ _ (999242456656646 / 1000000000000000) (999242457124078 / 1000000000000000)
    (by norm_num) h3 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 64) = (1.24565 / 32 : ℝ) by norm_num] at h4
  have h5 := cosine_double (1.24565 / 32) _ _ (996970974370418 / 1000000000000000) (996970976238730 / 1000000000000000)
    (by norm_num) h4 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 32) = (1.24565 / 16 : ℝ) by norm_num] at h5
  have h6 := cosine_double (1.24565 / 16) _ _ (987902247474201 / 1000000000000000) (987902254924813 / 1000000000000000)
    (by norm_num) h5 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 16) = (1.24565 / 8 : ℝ) by norm_num] at h6
  have h7 := cosine_double (1.24565 / 8) _ _ (951901701129154 / 1000000000000000) (951901730571061 / 1000000000000000)
    (by norm_num) h6 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 8) = (1.24565 / 4 : ℝ) by norm_num] at h7
  have h8 := cosine_double (1.24565 / 4) _ _ (812233697225154 / 1000000000000000) (812233809328362 / 1000000000000000)
    (by norm_num) h7 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 4) = (1.24565 / 2 : ℝ) by norm_num] at h8
  have h9 := cosine_double (1.24565 / 2) _ _ (319447157816086 / 1000000000000000) (319447522032124 / 1000000000000000)
    (by norm_num) h8 (by norm_num) (by norm_num)
  rw [show 2*(1.24565 / 2) = (1.24565 : ℝ) by norm_num] at h9
  linarith only [h9.1]


private theorem arccos081_upper : Real.arccos (0.81 : ℝ) ≤ 0.626645 := by
  rw [← Real.arccos_cos (show (0 : ℝ) ≤ 0.626645 by norm_num)
    (by linarith [Real.pi_gt_three])]
  exact Real.arccos_le_arccos cosine_upper_radius

private theorem arccos_half_lower (p : ℝ) (hp : p ≤ 1/2) :
    Real.pi/3 ≤ Real.arccos p := by
  rw [← Real.arccos_cos (show 0 ≤ Real.pi/3 by positivity) (by linarith [Real.pi_pos]),
    Real.cos_pi_div_three]
  exact Real.arccos_le_arccos hp

private theorem width_nonneg (p : ℝ) (hp : 2*(0.81 : ℝ)^2-1 ≤ p) :
    Real.arccos p / 2 ≤ Real.arccos (0.81 : ℝ) := by
  have h₁ := Real.arccos_le_arccos hp
  have he : Real.arccos (2*(0.81 : ℝ)^2-1) = 2*Real.arccos (0.81 : ℝ) := by
    have h := Real.cos_two_mul (Real.arccos (0.81 : ℝ))
    rw [Real.cos_arccos (by norm_num) (by norm_num)] at h
    rw [← h, Real.arccos_cos (by linarith [Real.arccos_nonneg (0.81 : ℝ)])]
    exact (mul_le_mul_of_nonneg_left
      (Real.arccos_le_pi_div_two.mpr (by norm_num : (0 : ℝ) ≤ 0.81)) (by norm_num)).trans_eq (by ring)
  linarith only [h₁,he]

private theorem checked_lens_width (p W s bound : ℝ) (hW : W ≤ 0.104)
    (hp : 2*(0.81 : ℝ)^2-1 ≤ p) (hwidth : Real.arccos (0.81 : ℝ) - Real.arccos p / 2 ≤ W)
    (hs : 0 ≤ s) (hsq : W ≤ s^2)
    (hpoly : 0 ≤ 2*W/3 - 0.887*(2*W^2/5) + 1.278*(2*W^3/7))
    (hcheck : 4*1.204*s*(2*W/3 - 0.887*(2*W^2/5) + 1.278*(2*W^3/7)) ≤ bound) :
    intermediateLensEndpoint 0.81 p ≤ bound := by
  have h := lens081_upper_of_width p W hW (width_nonneg p hp) hwidth
  have hroot := Real.sqrt_le_iff.mpr ⟨hs,hsq⟩
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 4*1.204)) hpoly
  exact h.trans (hb.trans hcheck)

theorem lens081_contact_upper : intermediateLensEndpoint 0.81 (1/2) ≤ 0.10101 := by
  have hangle := arccos_half_lower (1/2) le_rfl
  refine checked_lens_width _ 0.103047 0.32101 _ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [arccos081_upper, hangle, Real.pi_gt_d20]

theorem lens081_eligible_upper : intermediateLensEndpoint 0.81 (1/3) ≤ 0.003767 := by
  have hangle : (1.230956 : ℝ) ≤ Real.arccos (1/3 : ℝ) := by
    rw [← Real.arccos_cos (show (0 : ℝ) ≤ 1.230956 by norm_num)
      (by linarith [Real.pi_gt_three])]
    exact Real.arccos_le_arccos cosine_lower_third
  refine checked_lens_width _ 0.011167 0.1056741 _ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [arccos081_upper, hangle]

theorem lens081_other_upper : intermediateLensEndpoint 0.81 (23/72) ≤ 0.000757 := by
  have hangle : (1.24565 : ℝ) ≤ Real.arccos (23/72 : ℝ) := by
    rw [← Real.arccos_cos (show (0 : ℝ) ≤ 1.24565 by norm_num)
      (by linarith [Real.pi_gt_three])]
    exact Real.arccos_le_arccos cosine_lower_other
  refine checked_lens_width _ 0.00382 0.0618062 _ (by norm_num) (by norm_num) ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [arccos081_upper, hangle]

#print axioms lens081_contact_upper
#print axioms lens081_eligible_upper
#print axioms lens081_other_upper

end Erdos1084.PaperBUniform
