import PaperBUniform.StarPairFunding
import PaperBUniform.ShortDistortionCredit
import PaperBUniform.ShortDistortionChord

/-! The scalar disk credit at the distortion of an original short pair.
Relabel both orientations through the existing injective endpoint map
and retain the actual four- and five-recipient rules. -/
namespace Erdos1084.PaperBUniform

open Classical Set MeasureTheory Chain3D Chain3D.PaperB PaperBCompletion
open scoped BigOperators RealInnerProductSpace

noncomputable section

def shortDistortionDiskArea (w : ℝ) : ℝ :=
  physicalDiskArea (Real.sqrt (1+2*w))

def shortDistortionSlotCredit (w : ℝ) : ℝ :=
  if w < 31/450 then shortDistortionDiskArea w/15 else shortDistortionDiskArea w/12

theorem short_distortion_distance_mem_eligible {w : ℝ} (hw : w ∈ Icc (0:ℝ) (1/6)) :
    Real.sqrt (1+2*w) ∈ Icc (1:ℝ) (7/6) := by
  refine ⟨Real.le_sqrt_of_sq_le ?_,Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩⟩
  · linarith only [hw.1]
  · linarith only [hw.2]

theorem short_distortion_disk_area_antitone :
    AntitoneOn shortDistortionDiskArea (Icc (0:ℝ) (1/6)) := by
  intro a ha b hb hab
  exact physicalDiskArea_antitone (short_distortion_distance_mem_eligible ha)
    (short_distortion_distance_mem_eligible hb)
    (Real.sqrt_le_sqrt (by linarith only [hab]))

theorem actual_distorted_short_ordered_slot_credit {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) (u v : ContactStarVertex X o)
    (hShort : (1/3:ℝ) ≤ ⟪contactStarRay u,contactStarRay v⟫)
    (hDist : ⟪contactStarRay u,contactStarRay v⟫ < 1/2) :
    (u.val,v.val) ∈ eligibleEndpointPairs X ∧
      3*shortDistortionSlotCredit (1/2-⟪contactStarRay u,contactStarRay v⟫) ≤
        commonContactCredit X o u.val v.val := by
  let w : ℝ := 1/2-⟪contactStarRay u,contactStarRay v⟫
  have hw : w ∈ Icc (0:ℝ) (1/6) := by
    constructor
    · dsimp only [w]
      linarith only [hDist]
    · dsimp only [w]
      linarith only [hShort]
  have hDistSq := contactStar_pair_distance_sq u v
  have hdist : Real.sqrt (1+2*w) = ‖v.val-u.val‖ := by
    have hSq : 1+2*w = ‖v.val-u.val‖^2 := by
      unfold w
      linarith only [hDistSq]
    rw [hSq,Real.sqrt_sq (norm_nonneg _)]
  have hNear : v.val ∈ nearNoncontacts X u.val := by
    refine Finset.mem_filter.mpr ⟨contactStarVertex_mem v,contactStar_pair_distorted u v hDist,?_⟩
    rw [←hdist]
    exact (short_distortion_distance_mem_eligible hw).2
  have hCommon : o ∈ pairCommonHubs X u.val v.val := by
    simp [pairCommonHubs,contactNeighbors,ho,dist_comm o u.val,dist_comm o v.val,
      contactStarVertex_dist u,contactStarVertex_dist v]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨contactStarVertex_mem u,contactStarVertex_mem v⟩,hNear⟩,?_⟩
  change 3*shortDistortionSlotCredit w ≤ _
  unfold shortDistortionSlotCredit
  split_ifs with h
  · have H := actual_commonContactCredit_lower_five X hX o u.val v.val hNear hCommon
    rw [endpointDiskArea_eq_physical,←hdist] at H
    unfold shortDistortionDiskArea
    linarith only [H]
  · have hFar : (16/15:ℝ) ≤ ‖v.val-u.val‖ := by
      rw [←hdist]
      apply Real.le_sqrt_of_sq_le
      have H : (31/450:ℝ) ≤ w := le_of_not_gt h
      linarith only [H]
    have H := actual_commonContactCredit_lower_four X hX o u.val v.val hNear hFar hCommon
    rw [endpointDiskArea_eq_physical,←hdist] at H
    unfold shortDistortionDiskArea
    linarith only [H]

/-- Each unordered distorted edge pays through its two original ordered
endpoints. The factor six converts the verifier's per-site price to
the units of the original income ledger. -/
theorem actual_star_distorted_short_disk_credit {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o ∈ X) :
    6*(∑ p ∈ starDistortedShortPairs X o, shortDistortionSlotCredit (starShortDistortion p)) ≤
      commonContactIncome X o := by
  let S := starDistortedShortPairs X o
  let E := actualRCapEnumeration X o
  let C (p : Pt × Pt) := commonContactCredit X o p.1 p.2
  have hUpper (p : StarIndexPair X o) (hp : p ∈ S) : p.1 < p.2 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
  have hData (p : StarIndexPair X o) (hp : p ∈ S) (b : Bool) :
      starOrientedEndpoints (p,b) ∈ eligibleEndpointPairs X ∧
      3*shortDistortionSlotCredit (starShortDistortion p) ≤ C (starOrientedEndpoints (p,b)) := by
    have hS : (1/3:ℝ) ≤ ⟪contactStarRay (E p.1),contactStarRay (E p.2)⟫ :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2.le
    have hD := (Finset.mem_filter.mp hp).2
    change 0 < (1/2:ℝ)-⟪contactStarRay (E p.1),contactStarRay (E p.2)⟫ at hD
    have hDist : ⟪contactStarRay (E p.1),contactStarRay (E p.2)⟫ < 1/2 := by linarith only [hD]
    cases b
    · have H := actual_distorted_short_ordered_slot_credit hX ho (E p.2) (E p.1)
        (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
      rw [real_inner_comm (contactStarRay (E p.1)) (contactStarRay (E p.2))] at H
      exact H
    · exact actual_distorted_short_ordered_slot_credit hX ho (E p.1) (E p.2) hS hDist
  have hEligible : starOrientedSet S ⊆ eligibleEndpointPairs X := by
    intro p hp
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := Finset.mem_image.mp hp
    exact (hData a (Finset.mem_product.mp ha).1 b).1
  have hInj (p : StarIndexPair X o × Bool)
      (hp : p ∈ S ×ˢ (Finset.univ : Finset Bool)) : p.1.1 < p.1.2 :=
    hUpper p.1 (Finset.mem_product.mp hp).1
  have hPull : (∑ p ∈ starOrientedSet S, C p) =
      ∑ p ∈ S ×ˢ (Finset.univ : Finset Bool), C (starOrientedEndpoints p) := by
    unfold starOrientedSet
    exact Finset.sum_image (fun p hp q hq h => starOrientedEndpoints_injOn
      (hInj p hp) (hInj q hq) h)
  have hRaw := Finset.sum_le_sum (s:=S ×ˢ (Finset.univ : Finset Bool))
    (fun p hp => (hData p.1 (Finset.mem_product.mp hp).1 p.2).2)
  rw [←hPull,Finset.sum_product] at hRaw
  have hL (p : StarIndexPair X o) :
      (∑ _b : Bool, (3:ℝ)*shortDistortionSlotCredit (starShortDistortion p)) =
        6*shortDistortionSlotCredit (starShortDistortion p) := by
    simp [Finset.sum_const,nsmul_eq_mul]
    <;> ring
  simp_rw [hL,←Finset.mul_sum] at hRaw
  have hIncome := selected_pairs_income_lower X o (starOrientedSet S) hEligible C
    (fun _ _ => le_rfl)
  exact hRaw.trans hIncome

#print axioms actual_distorted_short_ordered_slot_credit
#print axioms actual_star_distorted_short_disk_credit

end
end Erdos1084.PaperBUniform
