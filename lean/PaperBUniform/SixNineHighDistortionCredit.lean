import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.StarShortDiskScalars
import PaperBUniform.SixDistortionPrices

/-! The chord price already pays nine short edges above total
distortion 0.35. Three selected original short pairs suffice, using
either one five-recipient disk or Jensen on three four-recipient disks. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

private theorem short_disk_breakpoint_lower : (0.11198170:ℝ) ≤ shortDistortionDiskArea (31/450) :=
  short_distortion_disk_area_rational_lower (s:=1.06666666667) (t:=2.08549717521)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem short_disk_max_distortion_lower : (0.03453929:ℝ) ≤ shortDistortionDiskArea (1/6) :=
  short_distortion_disk_area_rational_lower (s:=1.15470053838) (t:=2.01299315191)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

private theorem short_disk_one_eighth_lower : (0.06174410:ℝ) ≤ shortDistortionDiskArea (1/8) :=
  short_distortion_disk_area_rational_lower (s:=1.11803398875) (t:=2.04420420929)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem short_distortion_slot_credit_small {w : ℝ} (hw : w ∈ Icc (0:ℝ) (1/6))
    (h : w < 31/450) : (0.0074654:ℝ) ≤ shortDistortionSlotCredit w := by
  have hD := short_distortion_disk_area_antitone hw
    (show (31/450:ℝ) ∈ Icc 0 (1/6) by constructor <;> norm_num) h.le
  unfold shortDistortionSlotCredit
  rw [if_pos h]
  linarith only [hD,short_disk_breakpoint_lower]

theorem short_distortion_slot_credit_least {w : ℝ} (hw : w ∈ Icc (0:ℝ) (1/6)) :
    (0.00287827:ℝ) ≤ shortDistortionSlotCredit w := by
  by_cases h : w < 31/450
  · exact (by norm_num : (0.00287827:ℝ) ≤ 0.0074654).trans (short_distortion_slot_credit_small hw h)
  · have hD := short_distortion_disk_area_antitone hw
      (show (1/6:ℝ) ∈ Icc 0 (1/6) by constructor <;> norm_num) hw.2
    unfold shortDistortionSlotCredit
    rw [if_neg h]
    linarith only [hD,short_disk_max_distortion_lower]

theorem actual_star_three_distorted_credit_medium {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (hCount : 3 ≤ (starDistortedShortPairs X o).card)
    (hW : starTotalShortDistortion X o ≤ 3/8) :
    (0.07930:ℝ) ≤ commonContactIncome X o := by
  let S := starDistortedShortPairs X o
  obtain ⟨T,hT,hCard⟩ := Finset.exists_subset_card_eq hCount
  have hIn (p : StarIndexPair X o) (hp : p ∈ S) : starShortDistortion p ∈ Icc (0:ℝ) (1/6) :=
    star_short_distortion_bounds hX p (Finset.mem_filter.mp hp).1
  have hSub : T ⊆ actualRShortPairs X o := fun p hp => (Finset.mem_filter.mp (hT hp)).1
  have hW' : (∑ p ∈ T, starShortDistortion p) ≤ 3/8 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hSub (f:=starShortDistortion)
      (fun p hp _ => (star_short_distortion_bounds hX p hp).1)).trans ?_
    exact hW
  let C (p : StarIndexPair X o) := shortDistortionSlotCredit (starShortDistortion p)
  have hCredit := actual_star_distorted_short_disk_credit hX ho
  have hMono : (∑ p ∈ T, C p) ≤ ∑ p ∈ S, C p :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (fun p hp _ =>
      (by norm_num : (0:ℝ) ≤ 0.00287827).trans (short_distortion_slot_credit_least (hIn p hp)))
  by_cases hClass : ∀ p ∈ T, (31/450:ℝ) ≤ starShortDistortion p
  · have hNonempty : T.Nonempty := Finset.card_pos.mp (by omega)
    have H := short_distortion_disk_sum_ge_at_upper T hNonempty starShortDistortion
      (fun p hp => hIn p (hT hp)) (1/8)
      (by constructor <;> norm_num) (by rw [hCard]; norm_num; exact hW')
    have hSum : (∑ p ∈ T, C p) = (∑ p ∈ T, shortDistortionDiskArea (starShortDistortion p))/12 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun p hp => if_neg (not_lt_of_ge (hClass p hp)))
    rw [hSum] at hMono
    rw [hCard] at H
    change 6*(∑ p ∈ S, C p) ≤ commonContactIncome X o at hCredit
    linarith only [H,hMono,hCredit,short_disk_one_eighth_lower]
  · push_neg at hClass
    obtain ⟨p,hp,hSmall⟩ := hClass
    have hpC : (0.0074654:ℝ) ≤ C p := short_distortion_slot_credit_small (hIn p (hT hp)) hSmall
    have hRest := Finset.sum_le_sum (s:=T.erase p) (f:=fun _ => (0.00287827:ℝ))
      (g:=C) (fun q hq => short_distortion_slot_credit_least (hIn q (hT (Finset.mem_of_mem_erase hq))))
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hp,hCard] at hRest
    have hSum := Finset.sum_erase_add T C hp
    change 6*(∑ q ∈ S, C q) ≤ commonContactIncome X o at hCredit
    norm_num at hRest
    linarith only [hSum,hRest,hpC,hMono,hCredit]

theorem uniform_paid_six_nine_of_medium_distortion (hInner : GeneralSphericalInnerIsoperimetry)
    (X : Finset Pt) (o : Pt) (hX : UnitSeparated X) (ho : o ∈ X)
    (hd : contactDegree X o = 6) (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hLo : (0.35:ℝ) ≤ starTotalShortDistortion X o) (hHi : starTotalShortDistortion X o ≤ 3/8) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  have hCount : 3 ≤ (starDistortedShortPairs X o).card := by
    by_contra! h
    have h' : ((starDistortedShortPairs X o).card:ℝ) ≤ 2 := by
      exact_mod_cast (show (starDistortedShortPairs X o).card ≤ 2 by omega)
    linarith only [star_total_short_distortion_le hX (o:=o),h',hLo]
  have hI := actual_star_three_distorted_credit_medium hX ho hCount hHi
  have hUpper := actual_R_free_short_distortion_chord hX (o:=o)
  rw [show contactDeg X o = 6 from hd,he] at hUpper
  have hL0 := lensClosed_nonneg (1/2:ℝ) (by norm_num) le_rfl
  have hL := (mul_le_mul_of_nonneg_right (show 9-6*starTotalShortDistortion X o ≤ 9-6*0.35 by
      linarith only [hLo]) hL0).trans
    (mul_le_mul_of_nonneg_left sparse_contact_lens_upper (by norm_num : (0:ℝ) ≤ 9-6*0.35))
  have hG : solidAngle.real (actualRFree X o) ≤ 6.22975756 := by
    norm_num only [Nat.cast_ofNat] at hUpper
    linarith only [hUpper,hL,sparse_R_cap_lower,Real.pi_lt_d20]
  have hE : holePhi paperBFaceEpsilon 6.22975756 ≤ 4.53308205 :=
    actual_hole_endpoint_certificate _ 6.28295814 _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hA := actual_contact_area_hole_at_upper hInner X o 6.22975756 hG (by norm_num) (by norm_num)
  have H := hA.trans (mul_le_mul_of_nonneg_left hE (sq_nonneg _))
  rw [degreePriceBill_at_degree X o (0:DegreeIndex) hd]
  norm_num [missing,price] at H ⊢
  linarith only [H,hI]

#print axioms actual_star_three_distorted_credit_medium
#print axioms uniform_paid_six_nine_of_medium_distortion

end
end Erdos1084.PaperBUniform
