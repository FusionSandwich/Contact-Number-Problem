import PaperBUniform.Lens081Constants
import PaperBUniform.SparseSixPrice

/-! A paid estimate using both the intermediate lens census and the
original disk credits settles the sparse six- and seven-contact branches. -/

namespace Erdos1084.PaperBUniform
open Set MeasureTheory Classical Chain3D Chain3D.PaperB PaperBCompletion
noncomputable section

private theorem epsilon081_bounds :
    0 ≤ intermediateEpsilon 0.81 ∧ intermediateEpsilon 0.81 ≤ Real.pi / 2 := by
  have h₁ := Real.arccos_le_arccos (show (100000 / 158731 : ℝ) ≤ 0.81 by norm_num)
  have h₂ := Real.arccos_le_pi_div_two.mpr (by norm_num : (0 : ℝ) ≤ 100000 / 158731)
  unfold intermediateEpsilon
  constructor <;> linarith [Real.arccos_nonneg (0.81 : ℝ)]

private theorem epsilon081_trig :
    (0.96571 : ℝ) ≤ Real.cos (intermediateEpsilon 0.81) ∧
    (0.25959 : ℝ) ≤ Real.sin (intermediateEpsilon 0.81) := by
  let a := Real.sqrt (1 - (100000 / 158731 : ℝ)^2)
  let b := Real.sqrt (1 - (0.81 : ℝ)^2)
  have ha : (0.7765978 : ℝ) ≤ a := Real.le_sqrt_of_sq_le (by norm_num)
  have hb0 : (0.5864298 : ℝ) ≤ b := Real.le_sqrt_of_sq_le (by norm_num)
  have hb1 : b ≤ (0.5864299 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
  have hab := mul_le_mul ha hb0 (by norm_num) (by positivity : 0 ≤ a)
  unfold intermediateEpsilon
  constructor
  · rw [Real.cos_sub, Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos, Real.sin_arccos]
    change (0.96571 : ℝ) ≤ (100000 / 158731) * 0.81 + a * b
    linarith only [hab]
  · rw [Real.sin_sub, Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos, Real.sin_arccos]
    change (0.25959 : ℝ) ≤ a * 0.81 - (100000 / 158731) * b
    linarith only [ha, hb1]

private theorem epsilon081_threshold : holeThreshold (intermediateEpsilon 0.81) ≤ 12 := by
  unfold holeThreshold
  have hi := mul_le_mul_of_nonneg_left (sub_le_sub_left epsilon081_trig.1 1)
    (by positivity : 0 ≤ 2 * Real.pi)
  linarith only [hi, Real.pi_lt_d20]

private theorem intermediate081_endpoint_hole (G S W : ℝ) (hG : 0 ≤ G) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hGpi : G ≤ 2 * 3.14159) (hroot : S^2 ≤ G * (4 * 3.14159 - G))
    (hcheck : 2 * 3.14160 - (2 * 3.14159 - G) * 0.96571 - S * 0.25959 ≤ W) :
    holePhi (intermediateEpsilon 0.81) G ≤ W := by
  have hpi0 : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hpi1 : Real.pi ≤ 3.14160 := by linarith [Real.pi_lt_d20]
  have hS' : S ≤ sphericalPerimeterProfile (4*Real.pi) G := by
    unfold sphericalPerimeterProfile
    apply Real.le_sqrt_of_sq_le
    apply hroot.trans
    gcongr
  have hcos := mul_le_mul (show 2 * 3.14159 - G ≤ 2 * Real.pi - G by linarith)
    epsilon081_trig.1 (by linarith) (by linarith : 0 ≤ 2 * Real.pi - G)
  have hsin := mul_le_mul hS' epsilon081_trig.2 (by norm_num) (hS.trans hS')
  unfold holePhi
  split_ifs
  · exact hW
  · unfold holeBranch
    linarith only [hpi1, hcos, hsin, hcheck]

private theorem credit081_lower :
    (0.01364 : ℝ) ≤ (158731 / 100000 : ℝ)^2 * Real.pi * (1 - physicalDiskCos (7 / 6)) := by
  have hs : Real.sqrt ((4 - (7/6 : ℝ)^2) * ((158731/100000 : ℝ)^2 - 1)) ≤ 2.00248137 :=
    Real.sqrt_le_iff.mpr (by norm_num)
  have hp : (3.14159 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  let C : ℝ := 1 - (7/6 + 2.00248137) / (2 * (158731/100000 : ℝ))
  have hC : C ≤ 1 - physicalDiskCos (7 / 6) := by
    unfold C physicalDiskCos
    gcongr
  have H := mul_le_mul_of_nonneg_left (mul_le_mul hp hC (by norm_num [C])
    (Real.pi_pos.le)) (sq_nonneg (158731 / 100000 : ℝ))
  calc
    _ ≤ (158731 / 100000 : ℝ)^2 * (3.14159 * C) := by norm_num [C]
    _ ≤ _ := by convert H using 1; ring

private def intermediate081Base (d e : ℕ) : ℝ :=
  4*Real.pi - (d : ℝ)*(2*Real.pi*(1-0.81)) + (e : ℝ)*0.10101

private theorem uniform_paid_081_of_pair_endpoints (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (ho : o ∈ X)
    (d e m : ℕ) (hd : contactDegree X o = d) (he : (contactShortGraph X o).edgeFinset.card = e)
    (hcount : (upperIndexPairs d).card = e + m) (hm : 0 < m)
    (G0 Gmax target : ℝ) (hG0 : G0 ∈ Icc 0 12) (hGmax : Gmax ∈ Icc 0 12)
    (hbase0 : intermediate081Base d e + (m : ℝ)*0.000757 ≤ G0)
    (hbasem : intermediate081Base d e + (m : ℝ)*0.003767 ≤ Gmax)
    (h0 : (158731/100000 : ℝ)^2 * holePhi (intermediateEpsilon 0.81) G0 ≤ target)
    (hmax : (158731/100000 : ℝ)^2 * holePhi (intermediateEpsilon 0.81) Gmax ≤
      target + (m : ℝ)*0.01364) :
    actualContactArea X o ≤ target + commonContactIncome X o := by
  let j : ℝ := (starEligibleNonshortPairs X o).card
  let k : ℝ := (starOtherPairs X o).card
  let q : ℝ := j / (m : ℝ)
  let G : ℝ := (1-q)*G0 + q*Gmax
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hz : j + k = (m : ℝ) := by
    have H := star_pair_partition_counts X o
    rw [show contactDeg X o = d from hd, he, hcount] at H
    have hc : (starEligibleNonshortPairs X o).card + (starOtherPairs X o).card = m := by omega
    dsimp [j,k]
    exact_mod_cast hc
  have hj : 0 ≤ j := by positivity
  have hk : 0 ≤ k := by positivity
  have hjm : j ≤ (m : ℝ) := by linarith only [hz,hk]
  have hq0 : 0 ≤ q := div_nonneg hj hmR.le
  have hq1 : q ≤ 1 := (div_le_one hmR).mpr hjm
  have hq' : 0 ≤ 1-q := sub_nonneg.mpr hq1
  have hqj : q * (m : ℝ) = j := div_mul_cancel₀ _ hmR.ne'
  have hqk : (1-q) * (m : ℝ) = k := by linear_combination -hqj - hz
  have hfree := intermediate_free_from_pair_census X hX o 0.81
    (by norm_num) (by norm_num) (by norm_num)
  rw [show contactDeg X o = d from hd, he] at hfree
  have hG : solidAngle.real (intermediateFree X o 0.81) ≤ G := by
    have ha := mul_le_mul_of_nonneg_left lens081_contact_upper (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
    have hb := mul_le_mul_of_nonneg_left lens081_eligible_upper hj
    have hc := mul_le_mul_of_nonneg_left lens081_other_upper hk
    calc
      _ ≤ intermediate081Base d e + j*0.003767 + k*0.000757 := by
        unfold intermediate081Base
        change _ ≤ _ + _ * intermediateLensEndpoint 0.81 (1/2) +
          j * intermediateLensEndpoint 0.81 (1/3) + k * intermediateLensEndpoint 0.81 (23/72) at hfree
        linarith only [ha,hb,hc,hfree]
      _ = (1-q)*(intermediate081Base d e + (m : ℝ)*0.000757) +
          q*(intermediate081Base d e + (m : ℝ)*0.003767) := by
        linear_combination -0.000757*hqk - 0.003767*hqj
      _ ≤ G := add_le_add (mul_le_mul_of_nonneg_left hbase0 hq')
        (mul_le_mul_of_nonneg_left hbasem hq0)
  have hGnonneg : 0 ≤ G := ENNReal.toReal_nonneg.trans hG
  have hG12 : G ≤ 12 := by
    have h₁ := mul_le_mul_of_nonneg_left hG0.2 hq'
    have h₂ := mul_le_mul_of_nonneg_left hGmax.2 hq0
    dsimp only [G]
    linarith only [h₁,h₂]
  have h12 : (12 : ℝ) < 4*Real.pi := by linarith [Real.pi_gt_three]
  have hproper := (hG.trans hG12).trans_lt h12
  have harea := physical_area_from_intermediate_free hInner X o 0.81 (by norm_num) hproper
  let ε := intermediateEpsilon 0.81
  let r : ℝ := 158731 / 100000
  have hmono := holePhi_monotone ε 12 epsilon081_bounds.1 epsilon081_bounds.2
    epsilon081_threshold h12 ⟨ENNReal.toReal_nonneg, hG.trans hG12⟩ ⟨hGnonneg, hG12⟩ hG
  have hprice := pair_paid_scalar_two_endpoints ε r G0 Gmax 0.01364 target 12 m
    epsilon081_bounds.1 epsilon081_bounds.2 epsilon081_threshold h12 hG0 hGmax h0 hmax hmR j hj hjm
  have hI := star_eligible_income_lower X hX o ho
  have hC := mul_le_mul_of_nonneg_left credit081_lower hj
  have hJ : j * (0.01364 : ℝ) ≤ commonContactIncome X o := by
    apply hC.trans
    convert hI using 1
    change j * _ = (2 * j) * _
    ring
  exact (harea.trans ((mul_le_mul_of_nonneg_left hmono (sq_nonneg r)).trans hprice)).trans
    (add_le_add_right hJ target)

theorem uniform_paid_seven_eleven_edges (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (ho : o ∈ X)
    (hd : contactDegree X o = 7) (he : (contactShortGraph X o).edgeFinset.card = 11) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have hL : holePhi (intermediateEpsilon 0.81) 5.3285 ≤ 3.749151 :=
    intermediate081_endpoint_hole _ 6.2102 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hU : holePhi (intermediateEpsilon 0.81) 5.3586 ≤ 3.777050 :=
    intermediate081_endpoint_hole _ 6.2147 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have H := uniform_paid_081_of_pair_endpoints hInner X hX o ho 7 11 10 hd he (by decide)
    (by norm_num) 5.3285 5.3586 9.45 (by norm_num) (by norm_num)
    (by unfold intermediate081Base; linarith only [Real.pi_lt_d20])
    (by unfold intermediate081Base; linarith only [Real.pi_lt_d20])
    ((mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left hU (sq_nonneg _)).trans (by norm_num))
  rw [degreePriceBill_at_degree X o (1 : DegreeIndex) hd]
  have hindex : (1 : DegreeIndex) = ⟨1, by decide⟩ := rfl
  rw [hindex]
  norm_num [missing, price] at H ⊢
  exact H

theorem uniform_paid_six_of_seven (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (ho : o ∈ X)
    (hd : contactDegree X o = 6) (he : (contactShortGraph X o).edgeFinset.card ≤ 7) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  by_cases he' : (contactShortGraph X o).edgeFinset.card ≤ 6
  · exact uniform_paid_sparse_six_of_six hInner X hX o hd he'
  have heq : (contactShortGraph X o).edgeFinset.card = 7 := by omega
  have hL : holePhi (intermediateEpsilon 0.81) 6.1167 ≤ 4.491970 :=
    intermediate081_endpoint_hole _ 6.2809 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hU : holePhi (intermediateEpsilon 0.81) 6.1408 ≤ 4.515088 :=
    intermediate081_endpoint_hole _ 6.2815 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have H := uniform_paid_081_of_pair_endpoints hInner X hX o ho 6 7 8 hd heq (by decide)
    (by norm_num) 6.1167 6.1408 11.3421 (by norm_num) (by norm_num)
    (by unfold intermediate081Base; linarith only [Real.pi_lt_d20])
    (by unfold intermediate081Base; linarith only [Real.pi_lt_d20])
    ((mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left hU (sq_nonneg _)).trans (by norm_num))
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  have hindex : (0 : DegreeIndex) = ⟨0, by decide⟩ := rfl
  rw [hindex]
  norm_num [missing, price] at H ⊢
  exact H

#print axioms uniform_paid_seven_eleven_edges
#print axioms uniform_paid_six_of_seven

end
end Erdos1084.PaperBUniform

