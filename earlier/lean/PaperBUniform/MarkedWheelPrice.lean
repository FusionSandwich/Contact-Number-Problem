import PaperBUniform.Lens808Constants
import PaperBUniform.MarkedSingleRim
import PaperBUniform.MarkedWheelCapAccounting
import PaperBUniform.DegreeResolvedArea

/-! The actual marked wheel with one distorted rim and two exact outside
short pairs satisfies the final degree-seven price. -/
namespace Erdos1084.PaperBUniform

open Classical MeasureTheory Set BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

theorem epsilon808_bounds :
    0 ≤ intermediateEpsilon 0.808 ∧ intermediateEpsilon 0.808 ≤ Real.pi / 2 := by
  have h₁ := Real.arccos_le_arccos (show (100000 / 158731 : ℝ) ≤ 0.808 by norm_num)
  have h₂ := Real.arccos_le_pi_div_two.mpr (by norm_num : (0 : ℝ) ≤ 100000 / 158731)
  unfold intermediateEpsilon
  constructor <;> linarith [Real.arccos_nonneg (0.808 : ℝ)]

private theorem epsilon808_trig :
    (0.966595 : ℝ) ≤ Real.cos (intermediateEpsilon 0.808) ∧
    (0.256308 : ℝ) ≤ Real.sin (intermediateEpsilon 0.808) := by
  let a := Real.sqrt (1 - (100000 / 158731 : ℝ)^2)
  let b := Real.sqrt (1 - (0.808 : ℝ)^2)
  have ha : (0.7765978 : ℝ) ≤ a := Real.le_sqrt_of_sq_le (by norm_num)
  have hb0 : (0.58918248 : ℝ) ≤ b := Real.le_sqrt_of_sq_le (by norm_num)
  have hb1 : b ≤ (0.58918249 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  have hab := mul_le_mul ha hb0 (by norm_num) (by positivity : 0 ≤ a)
  unfold intermediateEpsilon
  constructor
  · rw [Real.cos_sub, Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos, Real.sin_arccos]
    change (0.966595 : ℝ) ≤ (100000 / 158731) * 0.808 + a * b
    linarith only [hab]
  · rw [Real.sin_sub, Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos, Real.sin_arccos]
    change (0.256308 : ℝ) ≤ a * 0.808 - (100000 / 158731) * b
    linarith only [ha, hb1]

theorem epsilon808_threshold : holeThreshold (intermediateEpsilon 0.808) ≤ 12 := by
  unfold holeThreshold
  have hi := mul_le_mul_of_nonneg_left (sub_le_sub_left epsilon808_trig.1 1)
    (by positivity : 0 ≤ 2 * Real.pi)
  linarith only [hi, Real.pi_lt_d20]

theorem intermediate808_endpoint_hole (G S W : ℝ) (hG : 0 ≤ G) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hGpi : G ≤ 2 * 3.14159) (hroot : S^2 ≤ G * (4 * 3.14159 - G))
    (hcheck : 2 * 3.14160 - (2 * 3.14159 - G) * 0.966595 - S * 0.256308 ≤ W) :
    holePhi (intermediateEpsilon 0.808) G ≤ W := by
  have hpi0 : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hpi1 : Real.pi ≤ 3.14160 := by linarith [Real.pi_lt_d20]
  have hS' : S ≤ sphericalPerimeterProfile (4*Real.pi) G := by
    unfold sphericalPerimeterProfile
    apply Real.le_sqrt_of_sq_le
    apply hroot.trans
    gcongr
  have hcos := mul_le_mul (show 2 * 3.14159 - G ≤ 2 * Real.pi - G by linarith)
    epsilon808_trig.1 (by linarith) (by linarith : 0 ≤ 2 * Real.pi - G)
  have hsin := mul_le_mul hS' epsilon808_trig.2 (by norm_num) (hS.trans hS')
  unfold holePhi
  split_ifs
  · exact hW
  · unfold holeBranch
    linarith only [hpi1, hcos, hsin, hcheck]

private theorem marked_lens808_eq {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (v w : ContactStarVertex X o) (p : ℝ)
    (hp : ⟪contactStarRay v,contactStarRay w⟫ = p)
    (hp0 : 2*(0.808:ℝ)^2-1 ≤ p) (hp1 : p ≤ 1/2) :
    markedWheelLens W 0.808 v w = intermediateLensEndpoint 0.808 p := by
  unfold markedWheelLens
  rw [actual_intermediate_lens_eq 0.808 (by norm_num) (by norm_num) _ _
    (contactStarRay_norm _) (contactStarRay_norm _) (hp.symm ▸ hp0) (hp.symm ▸ hp1), hp]

private theorem marked_lens808_null {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (v w : ContactStarVertex X o)
    (hp : ⟪contactStarRay v,contactStarRay w⟫ ≤ 0) : markedWheelLens W 0.808 v w = 0 := by
  have he := intermediate_lens_null_below_threshold _ _ (contactStarRay_norm v)
    (contactStarRay_norm w) 0.808 (by norm_num) (hp.trans (by norm_num))
  unfold markedWheelLens Measure.real
  simpa only [ENNReal.toReal_zero] using congrArg ENNReal.toReal he

theorem marked_wheel_single_rim_exact_outside_free {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (W : MarkedWheel (o:=o) hX) (hseven : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hshape : actualNontriangularLengths (o:=o) hX = [6])
    (hcount : W.fan.distortionCount = 1)
    (hexact : ∀ i, (contactShortGraph X o).Adj W.outside (W.rim i) →
      ⟪contactStarRay W.outside,contactStarRay (W.rim i)⟫ = 1/2) :
    solidAngle.real (intermediateFree X o 0.808) ≤ 5.32630 := by
  obtain ⟨j,hsp,hrim,hj⟩ := marked_single_distortion_shape W hcount
  have hZ := marked_exact_outside_nonanchor_dots hX W hseven hconn hshape hcount hexact
  have hfree := marked_wheel_cap_pair_bound hX W hseven 0.808
    (by norm_num) (by norm_num) (by norm_num)
  let L := intermediateLensEndpoint 0.808 (1/2)
  let D := intermediateLensEndpoint 0.808 (11/27)
  have hsp' (i : Fin 5) : markedWheelLens W 0.808 W.hub (W.rim i) = L :=
    marked_lens808_eq W _ _ _ (hsp i) (by norm_num) (by norm_num)
  have hr' (i : Fin 5) : markedWheelLens W 0.808 (W.rim i) (W.rim (i+1)) = if i=j then D else L := by
    split_ifs with h
    · subst i
      exact marked_lens808_eq W _ _ _ hj (by norm_num) (by norm_num)
    · exact marked_lens808_eq W _ _ _ (hrim i h) (by norm_num) (by norm_num)
  have hZ' (i : Fin 5) : markedWheelLens W 0.808 W.outside (W.rim i) =
      if (contactShortGraph X o).Adj W.outside (W.rim i) then L else 0 := by
    split_ifs with h
    · exact marked_lens808_eq W _ _ _ (hexact i h) (by norm_num) (by norm_num)
    · exact marked_lens808_null W _ _ (hZ.2 i h)
  have hext : (∑ i : Fin 5, if (contactShortGraph X o).Adj W.outside (W.rim i) then L else 0) =
      2*L := by
    rw [← Finset.sum_filter]
    simp [marked_wheel_two_outside_short_pairs hX W hseven hconn hshape, two_mul]
  simp_rw [hsp',hr',hZ',marked_lens808_null W _ _ hZ.1] at hfree
  rw [wheel_five_single_table_sum, hext] at hfree
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hfree
  have hL : L ≤ 0.10588561 := lens808_contact_upper
  have hD : D ≤ 0.03977274 := lens808_rim_upper
  linarith only [hfree,hL,hD,Real.pi_lt_d20]

theorem uniform_paid_marked_single_rim_exact_outside (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (ho : o∈X)
    (W : MarkedWheel (o:=o) hX) (hseven : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hshape : actualNontriangularLengths (o:=o) hX = [6])
    (hcount : W.fan.distortionCount = 1)
    (hexact : ∀ i, (contactShortGraph X o).Adj W.outside (W.rim i) →
      ⟪contactStarRay W.outside,contactStarRay (W.rim i)⟫ = 1/2) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have hfree := marked_wheel_single_rim_exact_outside_free hX W hseven hconn hshape hcount hexact
  have h12 : (12:ℝ) < 4*Real.pi := by linarith [Real.pi_gt_three]
  have hG12 : (5.32630:ℝ) ≤ 12 := by norm_num
  have harea := physical_area_from_intermediate_free hInner X o 0.808 (by norm_num)
    ((hfree.trans hG12).trans_lt h12)
  have hmono := holePhi_monotone (intermediateEpsilon 0.808) 12 epsilon808_bounds.1
    epsilon808_bounds.2 epsilon808_threshold h12
    ⟨ENNReal.toReal_nonneg,hfree.trans hG12⟩ ⟨by norm_num,hG12⟩ hfree
  have hnum : holePhi (intermediateEpsilon 0.808) 5.32630 ≤ 3.76665 :=
    intermediate808_endpoint_hole _ 6.20988 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hI := actual_marked_hexagon_funded hX ho hconn hseven hshape
  have hupper := harea.trans (mul_le_mul_of_nonneg_left (hmono.trans hnum) (sq_nonneg _))
  have hd : contactDegree X o = 7 := (contactStarVertex_card X o).symm.trans hseven
  rw [degreePriceBill_at_degree X o (1 : DegreeIndex) hd]
  have hindex : (1 : DegreeIndex) = ⟨1, by decide⟩ := rfl
  rw [hindex]
  norm_num [missing,price,paperBMarkPrice] at hI hupper ⊢
  linarith only [hI,hupper]

#print axioms marked_wheel_single_rim_exact_outside_free
#print axioms uniform_paid_marked_single_rim_exact_outside
end
end Erdos1084.PaperBUniform

