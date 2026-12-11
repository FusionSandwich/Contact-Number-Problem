import PaperBUniform.SixEightNumerics
import PaperBUniform.ShortDistortionCredit
import PaperBUniform.SixDistortionPrices
import PaperBUniform.WheelCreditSubsum

/-! A coarse combined credit for the hexagonal face. One third of the
sum of short-edge distortions is available from the four triangle
areas once their edge incidences are established. Charge that area
loss and the disk credit together, with each ordered credit used once. -/
namespace Erdos1084.PaperBUniform

open Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

private theorem middle_disk_floor : (0.1325:ℝ) ≤ physicalDiskArea (Real.sqrt 1.1) :=
  physicalDiskArea_floor 1.1 1.04880885 2.09921505 0.99162228 0.1325
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private theorem next_disk_floor : (0.098:ℝ) ≤ physicalDiskArea (Real.sqrt 1.165) :=
  physicalDiskArea_floor 1.165 1.07935166 2.07555604 0.99379066 0.098
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private theorem ordered_disk_with_hexagon_triangle_loss {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (a b : ContactStarVertex X o)
    (hlo : (1/3:ℝ) ≤ ⟪contactStarRay a,contactStarRay b⟫)
    (hhi : ⟪contactStarRay a,contactStarRay b⟫ < (1/2:ℝ)) :
    (a.val,b.val) ∈ eligibleEndpointPairs X ∧
      (0.03:ℝ) ≤ commonContactCredit X o a.val b.val +
        (158731/600000:ℝ)*(1/2-⟪contactStarRay a,contactStarRay b⟫) := by
  let w := (1/2:ℝ)-⟪contactStarRay a,contactStarRay b⟫
  let d := ‖b.val-a.val‖
  have hw : 0 < w := sub_pos.mpr hhi
  have hd : 1 < d := contactStar_pair_distorted a b hhi
  have hdSq : d^2 = 1+2*w := by
    rw [show d^2 = 2-2*⟪contactStarRay a,contactStarRay b⟫ from contactStar_pair_distance_sq a b]
    unfold w
    ring
  have hdMax : d^2 ≤ (4/3:ℝ) := contactStar_pair_ordinary a b hlo
  have hd7 : d ≤ (7/6:ℝ) := by
    nlinarith only [hd,hdMax,sq_nonneg (d-7/6)]
  have hNear : b.val ∈ nearNoncontacts X a.val :=
    Finset.mem_filter.mpr ⟨contactStarVertex_mem b,hd,hd7⟩
  have hHub : o ∈ pairCommonHubs X a.val b.val := by
    simp [pairCommonHubs,contactNeighbors,ho, dist_comm o a.val,dist_comm o b.val,
      contactStarVertex_dist a,contactStarVertex_dist b]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨contactStarVertex_mem a,contactStarVertex_mem b⟩,
    hNear⟩,?_⟩
  change (0.03:ℝ) ≤ commonContactCredit X o a.val b.val+(158731/600000:ℝ)*w
  have hFive := actual_commonContactCredit_lower_five X hX o a.val b.val hNear hHub
  rw [endpointDiskArea_eq_physical] at hFive
  change physicalDiskArea d/5 ≤ commonContactCredit X o a.val b.val at hFive
  by_cases h₁ : w ≤ 0.03
  · have hF := physicalDiskArea_floor_of_sq d 1.06 0.1565 hd.le
      (by norm_num) (by linarith only [hdSq,h₁]) eightDisk_second
    linarith only [hF,hFive,hw]
  by_cases h₂ : w ≤ 0.05
  · have hF := physicalDiskArea_floor_of_sq d 1.1 0.1325 hd.le
      (by norm_num) (by linarith only [hdSq,h₂]) middle_disk_floor
    linarith only [hF,hFive,not_le.mp h₁]
  by_cases h₃ : w ≤ 0.0825
  · by_cases hsplit : (16/15:ℝ) ≤ d
    · have hFour := actual_commonContactCredit_lower_four X hX o a.val b.val hNear hsplit hHub
      rw [endpointDiskArea_eq_physical] at hFour
      change physicalDiskArea d/4 ≤ commonContactCredit X o a.val b.val at hFour
      have hF := physicalDiskArea_floor_of_sq d 1.165 0.098 hd.le
        (by norm_num) (by linarith only [hdSq,h₃]) next_disk_floor
      linarith only [hF,hFour,not_le.mp h₂]
    · have hSq : d^2 ≤ (256/225:ℝ) := by
        calc
          _ ≤ (16/15:ℝ)^2 := pow_le_pow_left₀ (by linarith only [hd]) (not_le.mp hsplit).le 2
          _ = _ := by norm_num
      have hF := physicalDiskArea_floor_of_sq d (256/225) (111/1000) hd.le
        (by norm_num) hSq physicalDiskArea_split_floor
      linarith only [hF,hFive,not_le.mp h₂]
  have hF := actual_hub_credit_ordinary_floor X hX o a.val b.val hNear hHub hdMax
  linarith only [hF,not_le.mp h₃]

/-- The two orientations of every distorted pair, together with a
triangle area loss of one third of its distortion, supply at least
0.06 in physical area units per pair. -/
theorem hexagon_credit_with_triangle_loss {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) :
    ((starDistortedShortPairs X o).card:ℝ)*0.06 ≤ commonContactIncome X o +
      (158731/300000:ℝ)*starTotalShortDistortion X o := by
  classical
  let S := starDistortedShortPairs X o
  let v := actualRCapEnumeration X o
  let f (p : ActualRCapIndex X o × ActualRCapIndex X o) := ((v p.1).val,(v p.2).val)
  let g (p : ActualRCapIndex X o × ActualRCapIndex X o) := ((v p.2).val,(v p.1).val)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (v.injective (Subtype.ext (congrArg Prod.fst h)))
      (v.injective (Subtype.ext (congrArg Prod.snd h)))
  have hg : Function.Injective g := by
    intro a b h
    exact Prod.ext (v.injective (Subtype.ext (congrArg Prod.snd h)))
      (v.injective (Subtype.ext (congrArg Prod.fst h)))
  have hDisj : Disjoint (S.image f) (S.image g) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b,hb,h⟩ := Finset.mem_image.mp hq
    have hb' : b.swap = a := hf h
    have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
    have hB := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.1
    rw [←hb'] at hA
    exact (not_lt_of_ge hB.le) hA
  let C (p : Pt × Pt) := commonContactCredit X o p.1 p.2
  have hCredit (p : ActualRCapIndex X o × ActualRCapIndex X o) (hp : p ∈ S) :
      f p ∈ eligibleEndpointPairs X ∧ g p ∈ eligibleEndpointPairs X ∧
        (0.06:ℝ) ≤ C (f p)+C (g p)+(158731/300000:ℝ)*starShortDistortion p := by
    have hs := Finset.mem_filter.mp hp
    have hL : (1/3:ℝ) ≤ starPairDot p := (Finset.mem_filter.mp hs.1).2.2.2.le
    have hU : starPairDot p < (1/2:ℝ) := by
      have H : (0:ℝ) < 1/2-starPairDot p := hs.2
      linarith only [H]
    obtain ⟨hF,hP⟩ := ordered_disk_with_hexagon_triangle_loss hX ho (v p.1) (v p.2) hL hU
    obtain ⟨hG,hQ⟩ := ordered_disk_with_hexagon_triangle_loss hX ho (v p.2) (v p.1)
      (by rw [real_inner_comm]; exact hL) (by rw [real_inner_comm]; exact hU)
    rw [real_inner_comm (contactStarRay (v p.1)) (contactStarRay (v p.2))] at hQ
    refine ⟨hF,hG,?_⟩
    change (0.06:ℝ) ≤ _+_+(158731/300000:ℝ)*(1/2-⟪contactStarRay (v p.1),contactStarRay (v p.2)⟫)
    dsimp only [C,f,g]
    linarith only [hP,hQ]
  have hE : S.image f ⊆ eligibleEndpointPairs X := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact (hCredit a ha).1
  have hE' : S.image g ⊆ eligibleEndpointPairs X := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact (hCredit a ha).2.1
  have hC := endpointCreditSum_add_le_income (o := o) hE hE' hDisj
  change (∑ p ∈ S.image f,C p)+(∑ p ∈ S.image g,C p) ≤ _ at hC
  rw [Finset.sum_image (fun _ _ _ _ h => hf h),Finset.sum_image (fun _ _ _ _ h => hg h)] at hC
  have hW : (∑ p ∈ S, starShortDistortion p) = starTotalShortDistortion X o := by
    unfold S starDistortedShortPairs starTotalShortDistortion
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h : 0 < starShortDistortion p
    · simp only [if_pos h]
    · have hn := (star_short_distortion_bounds hX p hp).1
      rw [if_neg h]
      exact (le_antisymm (le_of_not_gt h) hn).symm
  have H := Finset.sum_le_sum (s := S) (fun p hp => (hCredit p hp).2.2)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum,hW] at H
  change (S.card:ℝ)*0.06 ≤ _
  linarith only [H,hC]

/-- A physical sector estimate of 1.91 before triangle losses is
sufficient for the hexagon once there are at least two distortions. -/
theorem six_hexagon_paid_multiple_of_exposure {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (hd : contactDegree X o = 6)
    (hMany : 2 ≤ (starDistortedShortPairs X o).card)
    (hArea : actualContactArea X o ≤ 6*1.91-(158731/300000:ℝ)*starTotalShortDistortion X o) :
    actualContactArea X o ≤ degreePriceBill X o+commonContactIncome X o := by
  have hPay := hexagon_credit_with_triangle_loss hX ho
  have hMany' : (2:ℝ) ≤ (starDistortedShortPairs X o).card := by exact_mod_cast hMany
  rw [degreePriceBill_at_degree X o (0 : DegreeIndex) hd]
  rw [show (0 : DegreeIndex) = ⟨0,by decide⟩ from rfl]
  norm_num [missing,price]
  linarith only [hArea,hPay,hMany']

#print axioms hexagon_credit_with_triangle_loss
#print axioms six_hexagon_paid_multiple_of_exposure

end
end Erdos1084.PaperBUniform
