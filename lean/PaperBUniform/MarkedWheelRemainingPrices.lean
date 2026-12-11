import PaperBUniform.MarkedWheelPrice
import PaperBUniform.MarkedWheelCreditCases

/-! The four remaining marked-wheel estimates use the same count of
outside pairs and the same two-endpoint spherical enlargement bound.
The loss on a distorted spoke and the loss on the rims enter separate
sums. All credits refer to the original common-contact income. -/
namespace Erdos1084.PaperBUniform

open Classical MeasureTheory Set BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000

private def markedFreeBase (S : ℝ) : ℝ :=
  4*Real.pi-7*(2*Real.pi*(1-0.808)) + S + (4*0.10588561 + 0.03977274) + 2*0.10588561

private theorem marked_spoke_lens_sum {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) :
    (∑ i : Fin 5, markedWheelLens W 0.808 W.hub (W.rim i)) ≤ 5*0.10588561 := by
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5)))
    (fun i _ => (marked_lens808_upper W W.hub (W.rim i) _ (W.fan.spoke_bounds i).2
      (by norm_num) (by norm_num)).trans lens808_contact_upper)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using H

private theorem marked_spoke_lens_sum_of_low_dot {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (j : Fin 5) (hj : W.fan.spoke j ≤ 0.48) :
    (∑ i : Fin 5, markedWheelLens W 0.808 W.hub (W.rim i)) ≤ 4*0.10588561+0.08974965 := by
  have H : (∑ i : Fin 5, markedWheelLens W 0.808 W.hub (W.rim i)) ≤
      ∑ i : Fin 5, if i=j then (0.08974965:ℝ) else 0.10588561 := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · subst i
      exact (marked_lens808_upper W _ _ _ hj (by norm_num) (by norm_num)).trans lens808_spoke_upper
    · exact (marked_lens808_upper W _ _ _ (W.fan.spoke_bounds i).2
        (by norm_num) (by norm_num)).trans lens808_contact_upper
  rw [wheel_five_single_table_sum] at H
  linarith only [H]

private theorem marked_free_with_spoke_allowance {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (W : MarkedWheel (o:=o) hX) (hc : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hs : actualNontriangularLengths (o:=o) hX = [6])
    (S : ℝ) (hS : (∑ i : Fin 5, markedWheelLens W 0.808 W.hub (W.rim i)) ≤ S) :
    solidAngle.real (intermediateFree X o 0.808) ≤ markedFreeBase S +
      (W.outsideEligible.card:ℝ)*0.00561829 + (W.outsideLow.card:ℝ)*0.00196816 := by
  have H := marked_wheel_cap_pair_bound hX W hc 0.808 (by norm_num) (by norm_num) (by norm_num)
  have hr := marked_rim_lens_sum W
  have he := marked_outside_lens_sum hX W hc hconn hs
  rw [Fin.sum_univ_succ] at he
  simp only [W.site_zero,W.site_succ] at he
  unfold markedFreeBase
  linarith only [H,hr,hS,he]

private theorem marked_area_from_endpoints (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (W : MarkedWheel (o:=o) hX)
    (hc : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hs : actualNontriangularLengths (o:=o) hX = [6])
    (S c G0 G4 : ℝ)
    (hS : (∑ i : Fin 5, markedWheelLens W 0.808 W.hub (W.rim i)) ≤ S)
    (hG0 : G0∈Icc 0 12) (hG4 : G4∈Icc 0 12)
    (hb0 : markedFreeBase S + 4*0.00196816 ≤ G0)
    (hb4 : markedFreeBase S + 4*0.00561829 ≤ G4)
    (h0 : (158731/100000:ℝ)^2*holePhi (intermediateEpsilon 0.808) G0 ≤ 9.45+c)
    (h4 : (158731/100000:ℝ)^2*holePhi (intermediateEpsilon 0.808) G4 ≤ 9.45+c+4*0.01364)
    (hcredit : c + (W.outsideEligible.card:ℝ)*0.01364 ≤ commonContactIncome X o) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  let j : ℝ := W.outsideEligible.card
  let k : ℝ := W.outsideLow.card
  let q := j/4
  let G := (1-q)*G0 + q*G4
  have hz : j+k=4 := by
    dsimp only [j,k]
    exact_mod_cast marked_outside_nonshort_card hX W hc hconn hs
  have hj : 0≤j := by positivity
  have hk : 0≤k := by positivity
  have hj4 : j≤4 := by linarith only [hz,hk]
  have hq0 : 0≤q := by unfold q; positivity
  have hq1 : q≤1 := by dsimp [q]; linarith only [hj4]
  have hqj : q*4=j := by unfold q; ring
  have hqk : (1-q)*4=k := by linear_combination -hqj - hz
  have hfree := marked_free_with_spoke_allowance hX W hc hconn hs S hS
  have hG : solidAngle.real (intermediateFree X o 0.808) ≤ G := by
    calc
      _ ≤ markedFreeBase S + j*0.00561829 + k*0.00196816 := hfree
      _ = (1-q)*(markedFreeBase S + 4*0.00196816)+q*(markedFreeBase S + 4*0.00561829) := by
        linear_combination -0.00196816*hqk - 0.00561829*hqj
      _ ≤ G := add_le_add (mul_le_mul_of_nonneg_left hb0 (sub_nonneg.mpr hq1))
        (mul_le_mul_of_nonneg_left hb4 hq0)
  have hG12 : G≤12 := by
    have h₁ := mul_le_mul_of_nonneg_left hG0.2 (sub_nonneg.mpr hq1)
    have h₂ := mul_le_mul_of_nonneg_left hG4.2 hq0
    dsimp only [G]
    linarith only [h₁,h₂]
  have h12 : (12:ℝ)<4*Real.pi := by linarith [Real.pi_gt_three]
  have harea := physical_area_from_intermediate_free hInner X o 0.808 (by norm_num)
    ((hG.trans hG12).trans_lt h12)
  have hm := holePhi_monotone (intermediateEpsilon 0.808) 12 epsilon808_bounds.1
    epsilon808_bounds.2 epsilon808_threshold h12 ⟨ENNReal.toReal_nonneg,hG.trans hG12⟩
      ⟨ENNReal.toReal_nonneg.trans hG,hG12⟩ hG
  have hpaid := pair_paid_scalar_two_endpoints (intermediateEpsilon 0.808) (158731/100000)
    G0 G4 0.01364 (9.45+c) 12 4 epsilon808_bounds.1 epsilon808_bounds.2 epsilon808_threshold h12
      hG0 hG4 h0 h4 (by norm_num) j hj hj4
  have hupper := (harea.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))).trans hpaid
  have hd : contactDegree X o = 7 := (contactStarVertex_card X o).symm.trans hc
  rw [degreePriceBill_at_degree X o (1 : DegreeIndex) hd]
  have hindex : (1 : DegreeIndex) = ⟨1, by decide⟩ := rfl
  rw [hindex]
  norm_num [missing,price] at hupper ⊢
  linarith only [hupper,hcredit]

private theorem marked_area_of_added_credit (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (W : MarkedWheel (o:=o) hX)
    (hc : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hs : actualNontriangularLengths (o:=o) hX = [6])
    (hcredit : (0.0616:ℝ) + (W.outsideEligible.card:ℝ)*0.01364 ≤ commonContactIncome X o) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have h₀ : holePhi (intermediateEpsilon 0.808) 5.33417 ≤ 3.773938 :=
    intermediate808_endpoint_hole _ 6.211097 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h₄ : holePhi (intermediateEpsilon 0.808) 5.34877 ≤ 3.787483 :=
    intermediate808_endpoint_hole _ 6.21331 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact marked_area_from_endpoints hInner hX W hc hconn hs _ 0.0616 5.33417 5.34877
    (marked_spoke_lens_sum W) (by norm_num) (by norm_num)
    (by unfold markedFreeBase; linarith only [Real.pi_lt_d20])
    (by unfold markedFreeBase; linarith only [Real.pi_lt_d20])
    ((mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)).trans (by norm_num)) hcredit

private theorem marked_area_of_low_dot_spoke (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (W : MarkedWheel (o:=o) hX)
    (hc : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hs : actualNontriangularLengths (o:=o) hX = [6])
    (i : Fin 5) (hi : W.fan.spoke i ≤ 0.48)
    (hcredit : (0.0443:ℝ) + (W.outsideEligible.card:ℝ)*0.01364 ≤ commonContactIncome X o) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have h₀ : holePhi (intermediateEpsilon 0.808) 5.31804 ≤ 3.758984 :=
    intermediate808_endpoint_hole _ 6.208611 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h₄ : holePhi (intermediateEpsilon 0.808) 5.33264 ≤ 3.772519 :=
    intermediate808_endpoint_hole _ 6.210863 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  exact marked_area_from_endpoints hInner hX W hc hconn hs _ 0.0443 5.31804 5.33264
    (marked_spoke_lens_sum_of_low_dot W i hi) (by norm_num) (by norm_num)
    (by unfold markedFreeBase; linarith only [Real.pi_lt_d20])
    (by unfold markedFreeBase; linarith only [Real.pi_lt_d20])
    ((mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)).trans (by norm_num)) hcredit

theorem uniform_paid_marked_seven_hexagon (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (ho : o∈X)
    (hc : Fintype.card (ContactStarVertex X o) = 7)
    (hconn : (contactShortGraph X o).Connected) (hs : actualNontriangularLengths (o:=o) hX = [6]) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  obtain ⟨W⟩ := marked_wheel_exists hX hconn hc hs
  have hI := marked_combined_credit hX ho W
  have hraw := marked_wheel_raw_credit hX ho W
  have hd0 : (0:ℝ) ≤ W.outsideDistorted.card := by positivity
  have hpos : 0<W.fan.distortionCount := by
    have h := Finset.card_pos.mpr (actual_fan_rim_distortions_nonempty W.fan)
    change 0<W.fan.rimDistortions.card + W.fan.spokeDistortions.card
    omega
  unfold paperBMarkPrice at hraw
  by_cases hsingle : W.fan.distortionCount=1
  · by_cases hex : ∀ i : Fin 5, (contactShortGraph X o).Adj W.outside (W.rim i) →
        ⟪contactStarRay W.outside,contactStarRay (W.rim i)⟫ = 1/2
    · exact uniform_paid_marked_single_rim_exact_outside hInner hX ho W hc hconn hs hsingle hex
    · have hD : (1:ℝ) ≤ W.outsideDistorted.card := by
        exact_mod_cast marked_outside_distorted_of_not_exact hX W hex
      exact marked_area_of_added_credit hInner hX W hc hconn hs (by linarith only [hD,hI,hraw])
  · by_cases hsp : ∀ i,W.fan.spoke i=1/2
    · have h2 := marked_credit_of_all_contact_spokes hX ho W hsp (by omega)
      unfold paperBMarkPrice at h2
      exact marked_area_of_added_credit hInner hX W hc hconn hs (by linarith only [hd0,hI,h2])
    · push_neg at hsp
      obtain ⟨i,hi⟩ := hsp
      have hlt : W.fan.spoke i < 1/2 := lt_of_le_of_ne (W.fan.spoke_bounds i).2 hi
      by_cases hnear : (0.48:ℝ) ≤ W.fan.spoke i
      · have hS := marked_credit_of_nearly_contact_spoke hX ho W i hnear hlt
        exact marked_area_of_added_credit hInner hX W hc hconn hs (by linarith only [hd0,hI,hS])
      · exact marked_area_of_low_dot_spoke hInner hX W hc hconn hs i (le_of_not_ge hnear)
          (by linarith only [hd0,hI,hraw])

#print axioms uniform_paid_marked_seven_hexagon
end
end Erdos1084.PaperBUniform

