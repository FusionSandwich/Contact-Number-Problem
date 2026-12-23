import Mathlib.Algebra.BigOperators.Field
import PaperBUniform.SixQuadPentagonScalarWindows
import PaperBUniform.SixNineHighDistortionCredit

/-! A common lower credit for the selected distorted pairs. Giving every
selected pair the five-recipient rate allows Jensen across both classes. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators

noncomputable section

theorem actual_star_distorted_credit_of_average_bound {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) {n : ℕ} (hn : 0 < n)
    (hnCard : n ≤ (starDistortedShortPairs X o).card) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) (1/6)) (hW : starTotalShortDistortion X o ≤ (n:ℝ)*u) :
    6*((n:ℝ)*shortDistortionDiskArea u/15) ≤ commonContactIncome X o := by
  let S := starDistortedShortPairs X o
  obtain ⟨T,hT,hCard⟩ := Finset.exists_subset_card_eq hnCard
  have hST : T ⊆ actualRShortPairs X o := fun p hp => (Finset.mem_filter.mp (hT hp)).1
  have hIn (p : StarIndexPair X o) (hp : p ∈ S) :
      starShortDistortion p ∈ Icc (0:ℝ) (1/6) :=
    star_short_distortion_bounds hX p (Finset.mem_filter.mp hp).1
  have hW' : (∑ p ∈ T, starShortDistortion p) ≤ (T.card:ℝ)*u := by
    rw [hCard]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hST (f:=starShortDistortion)
      (fun p hp _ => (star_short_distortion_bounds hX p hp).1)).trans hW
  have hTne : T.Nonempty := Finset.card_pos.mp (by rwa [hCard])
  have hJ := short_distortion_disk_sum_ge_at_upper T hTne starShortDistortion
    (fun p hp => hIn p (hT hp)) u hu hW'
  rw [hCard] at hJ
  let D (p : StarIndexPair X o) := shortDistortionDiskArea (starShortDistortion p)
  let C (p : StarIndexPair X o) := shortDistortionSlotCredit (starShortDistortion p)
  have hD (p : StarIndexPair X o) (hp : p ∈ S) : 0 ≤ D p := by
    have h := short_distortion_disk_area_antitone (hIn p hp)
      (show (1/6:ℝ) ∈ Icc 0 (1/6) by constructor <;> norm_num) (hIn p hp).2
    exact (by norm_num : (0:ℝ) ≤ 0.03453929).trans (short_disk_max_distortion_lower.trans h)
  have hSlot (p : StarIndexPair X o) (hp : p ∈ S) : D p/15 ≤ C p := by
    unfold C shortDistortionSlotCredit
    split_ifs
    · exact le_rfl
    · linarith only [hD p hp]
  have hCL := Finset.sum_le_sum (s:=T) (fun p hp => hSlot p (hT hp))
  rw [← Finset.sum_div] at hCL
  have hCS : (∑ p ∈ T, C p) ≤ ∑ p ∈ S, C p :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (fun p hp _ =>
      (div_nonneg (hD p hp) (by norm_num)).trans (hSlot p hp))
  have hCredit := actual_star_distorted_short_disk_credit hX ho
  change 6*(∑ p ∈ S, C p) ≤ commonContactIncome X o at hCredit
  change (n:ℝ)*shortDistortionDiskArea u ≤ ∑ p ∈ T, D p at hJ
  linarith only [hJ,hCL,hCS,hCredit]

theorem uniform_paid_six_nine_quad_pentagon_of_window
    {X : Finset Pt} {o : Pt} (hOuter : GeneralSphericalOuterIsoperimetry)
    (hInner : GeneralSphericalInnerIsoperimetry)
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDegree X o = 6)
    (he : (contactShortGraph X o).edgeFinset.card = 9)
    (hMax : ∀ v : ContactStarVertex X o, Fintype.card (ActualShortNeighbor v) ≤ 4)
    (hShape : actualNontriangularLengths (o:=o) hX = [4,5])
    {n : ℕ} (hn : 0 < n) (hnCard : n ≤ (starDistortedShortPairs X o).card)
    {lo hi u exposure diskLower : ℝ} (hW : starTotalShortDistortion X o ∈ Icc lo hi)
    (hu : u ∈ Icc (0:ℝ) (1/6)) (hhi : hi ≤ (n:ℝ)*u)
    (hExposure : ∀ w ∈ Icc (0:ℝ) hi, 0 ≤ quadRFreeUpper w →
      holePhi paperBFaceEpsilon (quadRFreeUpper w) ≤ exposure)
    (hDisk : diskLower ≤ shortDistortionDiskArea u)
    (hCert : (158731/100000:ℝ)^2*(exposure+4.536000-(100000/158731)*lo/3)/6 -
      (n:ℝ)*diskLower/15 ≤ 1.89035) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  obtain ⟨w,hw₀,hwW,hG₀,hA⟩ :=
    actual_quad_pentagon_contact_exposure_upper hOuter hInner hX hd he hMax hShape
  have hE := hExposure w ⟨hw₀, hwW.trans hW.2⟩ hG₀
  have hLoss := mul_le_mul_of_nonneg_left hW.1 (show (0:ℝ) ≤ (100000/158731)/3 by norm_num)
  have hA' : actualContactArea X o ≤ (158731/100000:ℝ)^2 *
      (exposure+4.536000-(100000/158731)*lo/3) :=
    hA.trans (mul_le_mul_of_nonneg_left
      (by linarith only [hE,hLoss,pentagon_physical_free_base_upper]) (sq_nonneg _))
  have hIncome := actual_star_distorted_credit_of_average_bound
    hX ho hn hnCard hu (hW.2.trans hhi)
  have hDisk' := mul_le_mul_of_nonneg_left hDisk (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [degreePriceBill_at_degree X o (0:DegreeIndex) hd]
  norm_num [missing,price]
  linarith only [hA',hCert,hIncome,hDisk']

#print axioms actual_star_distorted_credit_of_average_bound
#print axioms uniform_paid_six_nine_quad_pentagon_of_window

end
end Erdos1084.PaperBUniform
