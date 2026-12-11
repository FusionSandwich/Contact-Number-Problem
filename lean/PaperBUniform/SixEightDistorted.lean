import PaperBUniform.SixEightNumerics
import PaperBUniform.StarPairFunding
import PaperBUniform.WheelCreditSubsum
import PaperBUniform.SixOverlapBound

/-! Bound every eight-edge star with a distorted short pair using the
quarter-dot overlap count. Short and nonshort disk credits
are taken from disjoint sets of original ordered endpoint pairs. -/
namespace Erdos1084.PaperBUniform
open Classical Set Finset BigOperators MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000

def starQuarterPairs (X : Finset Pt) (o : Pt) : Finset (StarIndexPair X o) :=
  (upperIndexPairs (Fintype.card (ContactStarVertex X o))).filter
    (fun p => (1/4:ℝ)<starPairDot p)

theorem star_quarter_pairs_card_le_ten {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (hd : contactDegree X o = 6) :
    (starQuarterPairs X o).card ≤ 10 := by
  let v : ActualRCapIndex X o → Pt := fun i => contactStarRay (actualRCapEnumeration X o i)
  have hcard := (contactStarVertex_card X o).trans hd
  have H := cap_overlap_pairs_at_quarter_of_card_six hcard v
    (fun i => contactStarRay_norm (actualRCapEnumeration X o i))
    (fun i j hij => contactStarRay_inner_le_half hX _ _
      ((actualRCapEnumeration X o).injective.ne hij))
  refine le_trans (le_of_eq ?_) H
  congr 1
  ext p
  simp [starQuarterPairs, upperIndexPairs, starPairDot, v]

def starQuarterOther (X : Finset Pt) (o : Pt) : Finset (StarIndexPair X o) :=
  (starOtherPairs X o).filter (fun p => (1/4:ℝ)<starPairDot p)

private theorem quarter_partition (X : Finset Pt) (o : Pt) :
    starQuarterPairs X o = actualRShortPairs X o ∪
      (starEligibleNonshortPairs X o ∪ starQuarterOther X o) := by
  ext p
  simp only [starQuarterPairs,starQuarterOther,starOtherPairs,starEligibleNonshortPairs,
    starNonshortPairs,actualRShortPairs,upperIndexPairs,Finset.mem_filter,Finset.mem_univ,
    Finset.mem_union,true_and]
  constructor
  · intro h
    by_cases hs : (1/3:ℝ)<starPairDot p
    · exact Or.inl ⟨h.1,fun he => (ne_of_lt h.1) ((actualRCapEnumeration X o).injective he),hs⟩
    · by_cases ht : (23/72:ℝ)≤starPairDot p
      · exact Or.inr (Or.inl ⟨⟨h.1,le_of_not_gt hs⟩,ht⟩)
      · exact Or.inr (Or.inr ⟨⟨⟨h.1,le_of_not_gt hs⟩,ht⟩,h.2⟩)
  · rintro (h|(h|h))
    · exact ⟨h.1,(by norm_num : (1/4:ℝ)≤1/3).trans_lt h.2.2⟩
    · exact ⟨h.1.1,(by norm_num : (1/4:ℝ)<23/72).trans_le h.2⟩
    · exact ⟨h.1.1.1,h.2⟩

private theorem quarter_short_disjoint (X : Finset Pt) (o : Pt) :
    Disjoint (actualRShortPairs X o) (starEligibleNonshortPairs X o ∪ starQuarterOther X o) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have H : (1/3:ℝ)<starPairDot p := (Finset.mem_filter.mp hp).2.2.2
  have hp' : starPairDot p≤1/3 := by
    rcases Finset.mem_union.mp hq with h|h
    · exact (star_eligible_dots h).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
  exact not_lt_of_ge hp' H

private theorem quarter_eligible_disjoint (X : Finset Pt) (o : Pt) :
    Disjoint (starEligibleNonshortPairs X o) (starQuarterOther X o) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (star_eligible_dots hp).1

private theorem quarter_pair_count {X : Finset Pt} {o : Pt}
    (he : (contactShortGraph X o).edgeFinset.card=8) (hq : (starQuarterPairs X o).card≤10) :
    (starEligibleNonshortPairs X o).card + (starQuarterOther X o).card ≤ 2 := by
  rw [quarter_partition,Finset.card_union_of_disjoint (quarter_short_disjoint X o),
    Finset.card_union_of_disjoint (quarter_eligible_disjoint X o),actual_R_short_pairs_card,he] at hq
  omega

theorem quarter_lens_null {X : Finset Pt} {o : Pt} (p : StarIndexPair X o)
    (h : starPairDot p≤1/4) :
    solidAngle.real (intermediateCaps X o 0.7906 p.1 ∩ intermediateCaps X o 0.7906 p.2) = 0 := by
  have H := intermediate_lens_null_below_threshold
    (contactStarRay (actualRCapEnumeration X o p.1))
    (contactStarRay (actualRCapEnumeration X o p.2))
    (contactStarRay_norm _) (contactStarRay_norm _) 0.7906 (by norm_num)
    (show starPairDot p ≤ 2*(0.7906:ℝ)^2-1 from h.trans (by norm_num))
  exact (congrArg ENNReal.toReal H).trans ENNReal.toReal_zero

private theorem eight_selected_free {X : Finset Pt} {o : Pt} (hX : UnitSeparated X)
    (hd : contactDeg X o=6) (he : (contactShortGraph X o).edgeFinset.card=8)
    (hq : (starQuarterPairs X o).card≤10) (p : StarIndexPair X o) (hp : p∈actualRShortPairs X o)
    (b L : ℝ) (hb : starPairDot p≤b) (hb0 : 2*(0.7906:ℝ)^2-1≤b) (hb1 : b≤1/2)
    (hL : intermediateLensEndpoint 0.7906 b≤L) :
    solidAngle.real (intermediateFree X o 0.7906) ≤
      (12*0.7906-8)*Real.pi + 7*0.154239+L+
        (starEligibleNonshortPairs X o).card*0.029461+
        (2-(starEligibleNonshortPairs X o).card)*0.022417 := by
  let A := intermediateCaps X o 0.7906
  let cost := fun p : StarIndexPair X o => solidAngle.real (A p.1 ∩ A p.2)
  have H := intermediate_free_pair_upper X o 0.7906 (by norm_num) (by norm_num)
  have hsum : finiteCapPairSum solidAngle A = ∑ p ∈ upperIndexPairs _, cost p := by
    rw [upperIndexPairs,Finset.sum_filter,Fintype.sum_prod_type]
    rfl
  have hs : (∑ p ∈ upperIndexPairs _, cost p) = ∑ p ∈ starQuarterPairs X o, cost p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hA hQ
    apply quarter_lens_null
    exact le_of_not_gt (fun h => hQ (Finset.mem_filter.mpr ⟨hA,h⟩))
  rw [hsum,hs,quarter_partition,Finset.sum_union (quarter_short_disjoint X o),
      Finset.sum_union (quarter_eligible_disjoint X o),hd] at H
  have hcase (q : StarIndexPair X o) (b : ℝ) (hb0 : 2*(0.7906:ℝ)^2-1≤b) (hb1 : b≤1/2)
      (h : starPairDot q≤b) : cost q ≤ intermediateLensEndpoint 0.7906 b :=
    actual_param_lens_upper 0.7906 b (by norm_num) (by norm_num) hb0 hb1 _ _
      (contactStarRay_norm _) (contactStarRay_norm _) h
  have hpL : cost p≤L := (hcase p b hb0 hb1 hb).trans hL
  have hotherShort : (∑ q ∈ (actualRShortPairs X o).erase p, cost q) ≤
      ∑ _q ∈ (actualRShortPairs X o).erase p, (0.154239:ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq' := (Finset.mem_erase.mp hq).2
    exact (hcase q (1/2) (by norm_num) le_rfl (contactStarRay_inner_le_half hX _ _
      (Finset.mem_filter.mp hq').2.2.1)).trans eightLens_half
  have hrest : ((actualRShortPairs X o).erase p).card=7 := by
    rw [Finset.card_erase_of_mem hp,actual_R_short_pairs_card,he]
  simp only [Finset.sum_const,nsmul_eq_mul,hrest,Nat.cast_ofNat] at hotherShort
  have htotalShort := Finset.sum_erase_add (actualRShortPairs X o) cost hp
  have heligible : (∑ q ∈ starEligibleNonshortPairs X o,cost q) ≤
      ∑ _q ∈ starEligibleNonshortPairs X o, (0.029461:ℝ) :=
    Finset.sum_le_sum (fun q hq =>
      (hcase q (1/3) (by norm_num) (by norm_num) (star_eligible_dots hq).2).trans eightLens_third)
  have hother : (∑ q ∈ starQuarterOther X o,cost q) ≤
      ∑ _q ∈ starQuarterOther X o, (0.022417:ℝ) := by
    apply Finset.sum_le_sum
    intro q hq
    have hdot := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)
    exact (hcase q (23/72) (by norm_num) (by norm_num) hdot).trans eightLens_low
  simp only [Finset.sum_const,nsmul_eq_mul] at heligible hother
  have hcnt : ((starEligibleNonshortPairs X o).card:ℝ) +
      (starQuarterOther X o).card ≤ 2 := by exact_mod_cast quarter_pair_count he hq
  norm_num at H
  linarith only [H,hotherShort,htotalShort,hpL,heligible,hother,hcnt]

private theorem eight_selected_and_eligible_credit {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (p : StarIndexPair X o)
    (hp : p∈actualRShortPairs X o) (hδ : starPairDot p<1/2)
    (v C : ℝ) (hv : 2-2*starPairDot p≤v)
    (hpay : ∀ x z : Pt, z∈nearNoncontacts X x → o∈pairCommonHubs X x z →
      ‖z-x‖^2≤v → C/2 ≤ commonContactCredit X o x z) :
    C + ((starEligibleNonshortPairs X o).card:ℝ)*0.01364 ≤ commonContactIncome X o := by
  let S : Finset (StarIndexPair X o) := {p}
  let T := starEligibleNonshortPairs X o
  let P := starOrientedSet S
  let Q := starOrientedSet T
  have hi : p.1<p.2 := (Finset.mem_filter.mp hp).2.1
  have hshort : (1/3:ℝ)≤starPairDot p := (Finset.mem_filter.mp hp).2.2.2.le
  have hS : ∀ q∈S,q.1<q.2 := fun q hq => by simpa [S,Finset.mem_singleton.mp hq] using hi
  have hT : ∀ q∈T,q.1<q.2 := fun _ h => star_eligible_upper h
  have hdisj : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro q hq hTq
    have he := Finset.mem_singleton.mp hq
    subst q
    exact not_lt_of_ge (star_eligible_dots hTq).2 (Finset.mem_filter.mp hp).2.2.2
  have H (x z : ContactStarVertex X o) (hz : (1/3:ℝ)≤⟪contactStarRay x,contactStarRay z⟫)
      (hδ : ⟪contactStarRay x,contactStarRay z⟫<1/2) (hsv : 2-2*⟪contactStarRay x,contactStarRay z⟫≤v) :
      (x.val,z.val)∈eligibleEndpointPairs X ∧ C/2≤commonContactCredit X o x.val z.val := by
    have hd := contactStar_pair_distorted x z hδ
    have hs := contactStar_pair_ordinary x z hz
    have H' := contactStar_pair_distance_sq x z
    have hmax : ‖z.val-x.val‖≤(7/6:ℝ) := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
      exact hs.trans (by norm_num)
    have hm : z.val∈nearNoncontacts X x.val := Finset.mem_filter.mpr ⟨contactStarVertex_mem z,hd,hmax⟩
    have ho' : o∈pairCommonHubs X x.val z.val := by
      simp [pairCommonHubs,contactNeighbors,ho,dist_comm o x.val,dist_comm o z.val,
        contactStarVertex_dist x,contactStarVertex_dist z]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨contactStarVertex_mem x,contactStarVertex_mem z⟩,hm⟩,
      hpay _ _ hm ho' (H'.le.trans hsv)⟩
  have hP (q : Pt × Pt) (hq : q∈P) : q∈eligibleEndpointPairs X ∧ C/2≤commonContactCredit X o q.1 q.2 := by
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hq
    have he : i=p := Finset.mem_singleton.mp (Finset.mem_product.mp hi).1
    subst i
    cases b
    · exact H (actualRCapEnumeration X o p.2) (actualRCapEnumeration X o p.1)
        (by rw [real_inner_comm]; exact hshort) (by rw [real_inner_comm]; exact hδ)
        (by rw [real_inner_comm]; exact hv)
    · exact H (actualRCapEnumeration X o p.1) (actualRCapEnumeration X o p.2) hshort hδ hv
  have hQ (q : Pt × Pt) (hq : q∈Q) :
      q∈eligibleEndpointPairs X ∧ 0.00682≤commonContactCredit X o q.1 q.2 := by
    have H' := star_eligible_oriented_credit hX ho q hq
    exact ⟨H'.1,by linarith only [H'.2,eightEligibleDisk]⟩
  have h := endpointCreditSum_add_le_income (fun q hq => (hP q hq).1)
    (fun q hq => (hQ q hq).1) (starOrientedSet_disjoint S T hS hT hdisj) (o:=o)
  have hP' := finite_endpoint_credit_floor (X:=X) (o:=o) P (C/2) (fun q hq => (hP q hq).2)
  have hQ' := finite_endpoint_credit_floor (X:=X) (o:=o) Q 0.00682 (fun q hq => (hQ q hq).2)
  have hcardP : P.card=2 := by
    rw [show P=starOrientedSet S from rfl,starOrientedSet_card S hS]
    simp [S]
  have hcardQ : Q.card=T.card*2 := starOrientedSet_card T hT
  rw [hcardP] at hP'
  rw [hcardQ,Nat.cast_mul,Nat.cast_ofNat] at hQ'
  linarith only [h,hP',hQ']

private theorem eight_paid_of_short_slot (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (ho : o∈X)
    (hd : contactDegree X o=6) (he : (contactShortGraph X o).edgeFinset.card=8)
    (hq : (starQuarterPairs X o).card≤10) (p : StarIndexPair X o) (hp : p∈actualRShortPairs X o)
    (hδ : starPairDot p<1/2) (b L v C G0 G2 : ℝ)
    (hb : starPairDot p≤b) (hb0 : 2*(0.7906:ℝ)^2-1≤b) (hb1 : b≤1/2)
    (hL : intermediateLensEndpoint 0.7906 b≤L)
    (hv : 2-2*starPairDot p≤v)
    (hpay : ∀ x z : Pt, z∈nearNoncontacts X x → o∈pairCommonHubs X x z →
      ‖z-x‖^2≤v → C/2 ≤ commonContactCredit X o x z)
    (hG0 : G0 ∈ Set.Icc 0 12) (hG2 : G2 ∈ Set.Icc 0 12)
    (hbase0 : (12*0.7906-8)*Real.pi+7*0.154239+L+2*0.022417 ≤ G0)
    (hbase2 : (12*0.7906-8)*Real.pi+7*0.154239+L+2*0.029461 ≤ G2)
    (h0 : (158731/100000:ℝ)^2*holePhi (intermediateEpsilon 0.7906) G0≤6*1.89035+C)
    (h2 : (158731/100000:ℝ)^2*holePhi (intermediateEpsilon 0.7906) G2≤6*1.89035+C+2*0.01364) :
    actualContactArea X o≤degreePriceBill X o+commonContactIncome X o := by
  let j : ℝ := (starEligibleNonshortPairs X o).card
  let q := j/2
  let G := (1-q)*G0+q*G2
  let base := (12*0.7906-8)*Real.pi+7*0.154239+L
  have hf := eight_selected_free hX hd he hq p hp b L hb hb0 hb1 hL
  have hI := eight_selected_and_eligible_credit hX ho p hp hδ v C hv hpay
  have hj0 : 0≤j := by positivity
  have hj2 : j≤2 := by
    show ((starEligibleNonshortPairs X o).card : ℝ) ≤ 2
    exact_mod_cast (show (starEligibleNonshortPairs X o).card≤2 by
      have H := quarter_pair_count he hq
      omega)
  have hq0 : 0≤q := by unfold q; positivity
  have hq1 : q≤1 := by unfold q; linarith
  have hG : solidAngle.real (intermediateFree X o 0.7906) ≤ G := by
    change solidAngle.real (intermediateFree X o 0.7906) ≤ base+j*0.029461+(2-j)*0.022417 at hf
    have H : base+j*0.029461+(2-j)*0.022417 =
        (1-q)*(base+2*0.022417)+q*(base+2*0.029461) := by unfold q; ring
    rw [H] at hf
    exact hf.trans (add_le_add (mul_le_mul_of_nonneg_left hbase0 (sub_nonneg.mpr hq1))
      (mul_le_mul_of_nonneg_left hbase2 hq0))
  have hG12 : G≤12 := by
    have ha := mul_le_mul_of_nonneg_left hG0.2 (sub_nonneg.mpr hq1)
    have hb := mul_le_mul_of_nonneg_left hG2.2 hq0
    unfold G
    linarith only [ha,hb]
  have h12 : (12:ℝ)<4*Real.pi := by linarith [Real.pi_gt_three]
  have harea := physical_area_from_intermediate_free hInner X o 0.7906 (by norm_num)
    ((hG.trans hG12).trans_lt h12)
  have hmono := holePhi_monotone (intermediateEpsilon 0.7906) 12 eightEpsilon_bounds.1
    eightEpsilon_bounds.2 eightEpsilon_threshold h12
    ⟨ENNReal.toReal_nonneg,hG.trans hG12⟩ ⟨ENNReal.toReal_nonneg.trans hG,hG12⟩ hG
  have hprice := pair_paid_scalar_two_endpoints (intermediateEpsilon 0.7906) (158731/100000)
    G0 G2 0.01364 (6*1.89035+C) 12 2 eightEpsilon_bounds.1 eightEpsilon_bounds.2
    eightEpsilon_threshold h12 hG0 hG2 h0 h2 (by norm_num) j hj0 hj2
  have H := (harea.trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))).trans hprice
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  have hindex : (0 : DegreeIndex) = ⟨0, by decide⟩ := rfl
  rw [hindex]
  norm_num [missing,price] at H ⊢
  linarith only [H,hI]

private theorem eight_credit_small_disk {X : Finset Pt} {o z x : Pt}
    (hX : UnitSeparated X) (hz : z∈nearNoncontacts X x) (hh : o∈pairCommonHubs X x z)
    (v L : ℝ) (hsv : ‖z-x‖^2≤v) (hmax : v≤49/36)
    (hL : L≤physicalDiskArea (Real.sqrt v)) :
    L/5≤commonContactCredit X o x z := by
  have F := physicalDiskArea_floor_of_sq _ v L (Finset.mem_filter.mp hz).2.1.le hmax hsv hL
  have H := actual_commonContactCredit_lower_five X hX o x z hz hh
  rw [endpointDiskArea_eq_physical] at H
  linarith only [F,H]

theorem uniform_paid_six_eight_distorted (hInner : GeneralSphericalInnerIsoperimetry)
    {X : Finset Pt} {o : Pt} (hX : UnitSeparated X) (ho : o∈X)
    (hd : contactDegree X o=6) (he : (contactShortGraph X o).edgeFinset.card=8)
    (p : StarIndexPair X o) (hp : p∈actualRShortPairs X o)
    (hδ : starPairDot p<1/2) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  have hq := star_quarter_pairs_card_le_ten hX hd
  by_cases ht : (0.493:ℝ)≤starPairDot p
  · have h0 := eight_endpoint_hole 5.950923 6.274388 4.527832
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := eight_endpoint_hole 5.965011 6.275119 4.541381
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine eight_paid_of_short_slot hInner hX ho hd he hq p hp hδ (1/2) 0.154239
      1.014 0.0748 5.950923 5.965011 hδ.le (by norm_num) le_rfl eightLens_half
      (by linarith only [ht]) ?_ (by norm_num) (by norm_num)
      (by linarith only [Real.pi_lt_d20]) (by linarith only [Real.pi_lt_d20]) ?_ ?_
    · intro x z hz hh H
      convert eight_credit_small_disk hX hz hh 1.014 0.187 H (by norm_num) eightDisk_first using 1 <;> norm_num
    · exact (mul_le_mul_of_nonneg_left h0 (sq_nonneg _)).trans (by norm_num)
    · exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (by norm_num)
  · by_cases hm : (0.47:ℝ)≤starPairDot p
    · have h0 := eight_endpoint_hole 5.944380 6.274039 4.521541
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := eight_endpoint_hole 5.958468 6.274783 4.535088
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine eight_paid_of_short_slot hInner hX ho hd he hq p hp hδ 0.493 0.147696
        1.06 0.0626 5.944380 5.958468 (le_of_not_ge ht) (by norm_num) (by norm_num)
        (by convert eightLens_first using 2; norm_num) (by linarith only [hm]) ?_ (by norm_num) (by norm_num)
        (by linarith only [Real.pi_lt_d20]) (by linarith only [Real.pi_lt_d20]) ?_ ?_
      · intro x z hz hh H
        convert eight_credit_small_disk hX hz hh 1.06 0.1565 H (by norm_num) eightDisk_second using 1 <;> norm_num
      · exact (mul_le_mul_of_nonneg_left h0 (sq_nonneg _)).trans (by norm_num)
      · exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (by norm_num)
    · have hp' : (1/3:ℝ)<starPairDot p := (Finset.mem_filter.mp hp).2.2.2
      have h0 := eight_endpoint_hole 5.923638 6.272884 4.501610
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h2 := eight_endpoint_hole 5.937726 6.273676 4.515146
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine eight_paid_of_short_slot hInner hX ho hd he hq p hp hδ 0.47 0.126954
        (4/3) 0.01725 5.923638 5.937726 (le_of_not_ge hm) (by norm_num) (by norm_num)
        (by convert eightLens_second using 2; norm_num) (by linarith only [hp']) ?_ (by norm_num) (by norm_num)
        (by linarith only [Real.pi_lt_d20]) (by linarith only [Real.pi_lt_d20]) ?_ ?_
      · intro x z hz hh H
        have h := actual_hub_credit_ordinary_floor X hX o x z hz hh H
        norm_num at h ⊢
        linarith only [h]
      · exact (mul_le_mul_of_nonneg_left h0 (sq_nonneg _)).trans (by norm_num)
      · exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans (by norm_num)

#print axioms uniform_paid_six_eight_distorted
end
end Erdos1084.PaperBUniform
