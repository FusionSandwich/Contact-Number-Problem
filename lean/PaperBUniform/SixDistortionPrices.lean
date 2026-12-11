import PaperBUniform.ShortDistortionChord
import PaperBUniform.WheelCreditSubsum
import PaperBUniform.SparseSixPrice

/-! The chord estimate pays the denser six-contact stars once their
total distortion is large enough. Every counted distorted pair pays
through both of its original ordered endpoint disks. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

theorem star_distorted_short_income (X : Finset Pt) (hX : UnitSeparated X)
    (o : Pt) (ho : o∈X) :
    ((starDistortedShortPairs X o).card:ℝ)*0.01725 ≤ commonContactIncome X o := by
  let S := starDistortedShortPairs X o
  let f : ActualRCapIndex X o × ActualRCapIndex X o → Pt × Pt := fun p =>
    ((actualRCapEnumeration X o p.1).val, (actualRCapEnumeration X o p.2).val)
  have hf : Function.Injective f := by
    intro p q he
    exact Prod.ext ((actualRCapEnumeration X o).injective (Subtype.ext (congrArg Prod.fst he)))
      ((actualRCapEnumeration X o).injective (Subtype.ext (congrArg Prod.snd he)))
  let P := S.image f ∪ (S.image f).image Prod.swap
  have hswap : Function.Injective (@Prod.swap Pt Pt) := fun _ _ h =>
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hdisj : Disjoint (S.image f) ((S.image f).image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hq
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    have he' : b.swap=a := hf he
    have ha' : a.1<a.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
    have hb' : b.1<b.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
    rw [←he'] at ha'
    exact (not_lt_of_ge hb'.le) ha'
  have hcard : P.card=2*S.card := by
    rw [show P = _ from rfl,Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hswap,Finset.card_image_of_injective _ hf]
    omega
  have hcredit (a b : ContactStarVertex X o)
      (hl : (1/3:ℝ) ≤ ⟪contactStarRay a,contactStarRay b⟫)
      (hh : ⟪contactStarRay a,contactStarRay b⟫ < (1/2:ℝ)) :
      (a.val,b.val)∈eligibleEndpointPairs X ∧ (69/8000:ℝ) ≤ commonContactCredit X o a.val b.val := by
    have hdist := contactStar_pair_distorted a b hh
    have hsq := contactStar_pair_ordinary a b hl
    have hnear : ‖b.val-a.val‖≤(7/6:ℝ) := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
      exact hsq.trans (by norm_num)
    have hb : b.val∈nearNoncontacts X a.val := Finset.mem_filter.mpr ⟨contactStarVertex_mem b,hdist,hnear⟩
    have hcommon : o∈pairCommonHubs X a.val b.val := by
      simp [pairCommonHubs,contactNeighbors,ho,dist_comm o a.val,dist_comm o b.val,
        contactStarVertex_dist a,contactStarVertex_dist b]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨contactStarVertex_mem a,contactStarVertex_mem b⟩,hb⟩,
      actual_hub_credit_ordinary_floor X hX o _ _ hb hcommon hsq⟩
  have hdot (p : ActualRCapIndex X o × ActualRCapIndex X o) (hp : p∈S) :
      (1/3:ℝ) ≤ starPairDot p ∧ starPairDot p < 1/2 := by
    have H := Finset.mem_filter.mp hp
    have H0 : (1/3:ℝ) < starPairDot p := (Finset.mem_filter.mp H.1).2.2.2
    have H1 : 0 < 1/2 - starPairDot p := H.2
    exact ⟨H0.le,by linarith only [H1]⟩
  have hmem (p : Pt × Pt) (hp : p∈P) :
      p∈eligibleEndpointPairs X ∧ (69/8000:ℝ) ≤ commonContactCredit X o p.1 p.2 := by
    rcases Finset.mem_union.mp hp with ha|hb
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
      exact hcredit _ _ (hdot q hq).1 (hdot q hq).2
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
      refine hcredit (actualRCapEnumeration X o q.2) (actualRCapEnumeration X o q.1) ?_ ?_
      · rw [real_inner_comm]
        exact (hdot q hq).1
      · rw [real_inner_comm]
        exact (hdot q hq).2
  have H := selected_pairs_income_lower X o P (fun p hp => (hmem p hp).1)
    (fun _ => (69/8000:ℝ)) (fun p hp => (hmem p hp).2)
  simp only [Finset.sum_const,nsmul_eq_mul,hcard,Nat.cast_mul,Nat.cast_ofNat] at H
  change (S.card:ℝ)*0.01725 ≤ _
  linarith only [H]

private theorem six_paid_from_distortion_count (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (ho : o∈X)
    (hd : contactDegree X o = 6) (e m : ℕ)
    (he : (contactShortGraph X o).edgeFinset.card ≤ e)
    (T G U : ℝ) (hT : T ≤ starTotalShortDistortion X o) (hm : (m:ℝ)-1 < 6*T)
    (hL : 0≤(e:ℝ)-6*T)
    (hG : 0≤G) (hG12 : G≤12)
    (hcalc : 4*3.14159265358979323847-6*1.152985986532+((e:ℝ)-6*T)*0.084246791357 ≤ G)
    (hhole : holePhi paperBFaceEpsilon G ≤ U)
    (hbill : (158731/100000:ℝ)^2*U ≤ 6*1.89035+(m:ℝ)*0.01725) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have hcount := star_total_short_distortion_le hX (o:=o)
  have hm' : (m:ℝ) ≤ (starDistortedShortPairs X o).card := by
    have H : (m:ℝ) < (starDistortedShortPairs X o).card + 1 := by linarith only [hcount,hT,hm]
    exact_mod_cast (show m ≤ (starDistortedShortPairs X o).card by
      have H' : m < (starDistortedShortPairs X o).card + 1 := by exact_mod_cast H
      omega)
  have hI' := star_distorted_short_income X hX o ho
  have hI : (m:ℝ)*0.01725 ≤ commonContactIncome X o := by linarith only [hm',hI']
  have hfree' := actual_R_free_short_distortion_chord hX (o:=o)
  rw [show contactDeg X o=6 from hd] at hfree'
  have heR : ((contactShortGraph X o).edgeFinset.card:ℝ) ≤ e := by exact_mod_cast he
  have hcoef : ((contactShortGraph X o).edgeFinset.card:ℝ)-6*starTotalShortDistortion X o ≤ (e:ℝ)-6*T :=
    by linarith only [heR,hT]
  have hL0 := lensClosed_nonneg (1/2) (by norm_num) le_rfl
  have hmul := (mul_le_mul_of_nonneg_right hcoef hL0).trans
    (mul_le_mul_of_nonneg_left sparse_contact_lens_upper hL)
  have hfree : solidAngle.real (actualRFree X o) ≤ G := by
    linarith only [hfree',hmul,sparse_R_cap_lower,Real.pi_lt_d20,hcalc]
  have ha := actual_contact_area_hole_at_upper hInner X o G hfree hG hG12
  have H := (ha.trans (mul_le_mul_of_nonneg_left hhole (sq_nonneg _))).trans hbill
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  have hindex : (0 : DegreeIndex) = ⟨0, by decide⟩ := rfl
  rw [hindex]
  norm_num [missing,price] at H ⊢
  linarith only [H,hI]

theorem uniform_paid_six_eight_of_distortion (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (ho : o∈X) (hd : contactDegree X o=6)
    (he : (contactShortGraph X o).edgeFinset.card ≤ 8) (hT : (0.224:ℝ) ≤ starTotalShortDistortion X o) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have hE : holePhi paperBFaceEpsilon 6.20921 ≤ 4.51336 :=
    actual_hole_endpoint_certificate _ 6.28274 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact six_paid_from_distortion_count hInner X hX o ho hd 8 2 he 0.224 6.20921 4.51336 hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE (by norm_num)

theorem uniform_paid_six_nine_of_distortion (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (ho : o∈X) (hd : contactDegree X o=6)
    (he : (contactShortGraph X o).edgeFinset.card ≤ 9) (hT : (0.375:ℝ) ≤ starTotalShortDistortion X o) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have hE : holePhi paperBFaceEpsilon 6.21713 ≤ 4.52097 :=
    actual_hole_endpoint_certificate _ 6.28283 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact six_paid_from_distortion_count hInner X hX o ho hd 9 3 he 0.375 6.21713 4.52097 hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE (by norm_num)

theorem uniform_paid_six_ten_of_distortion (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (hX : UnitSeparated X) (o : Pt) (ho : o∈X) (hd : contactDegree X o=6)
    (he : (contactShortGraph X o).edgeFinset.card ≤ 10) (hT : (0.53:ℝ) ≤ starTotalShortDistortion X o) :
    actualContactArea X o ≤ degreePriceBill X o + commonContactIncome X o := by
  have hE : holePhi paperBFaceEpsilon 6.22303 ≤ 4.52663 :=
    actual_hole_endpoint_certificate _ 6.28289 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact six_paid_from_distortion_count hInner X hX o ho hd 10 4 he 0.53 6.22303 4.52663 hT
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE (by norm_num)

#print axioms star_distorted_short_income
#print axioms uniform_paid_six_eight_of_distortion
#print axioms uniform_paid_six_nine_of_distortion
#print axioms uniform_paid_six_ten_of_distortion
end
end Erdos1084.PaperBUniform

