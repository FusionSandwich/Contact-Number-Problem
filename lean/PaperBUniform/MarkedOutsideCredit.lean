import PaperBUniform.WheelCreditSubsum
import PaperBUniform.MarkedOutsideGeometry

/-! Allocate the outside-pair credits and the wheel's credits on disjoint
sets of ordered pairs in the same original common-contact income. -/
namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000

def MarkedWheel.outsideOrderedPair {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (p : Fin 6 × Bool) : Pt × Pt :=
  if p.2 then (W.outside.val,(W.site p.1).val) else ((W.site p.1).val,W.outside.val)

theorem MarkedWheel.outsideOrderedPair_injective {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : Function.Injective W.outsideOrderedPair := by
  rintro ⟨i,b⟩ ⟨j,d⟩ he
  cases b <;> cases d
  · have hij : i=j := W.site_injective (Subtype.ext (congrArg Prod.fst he))
    subst j
    rfl
  · exact False.elim (W.outsideDistinct i (Subtype.ext (congrArg Prod.fst he).symm))
  · exact False.elim (W.outsideDistinct j (Subtype.ext (congrArg Prod.fst he)))
  · have hij : i=j := W.site_injective (Subtype.ext (congrArg Prod.snd he))
    subst j
    rfl

def MarkedWheel.outsideOrderedPairs {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (S : Finset (Fin 6)) : Finset (Pt × Pt) :=
  (S ×ˢ (Finset.univ : Finset Bool)).image W.outsideOrderedPair

theorem MarkedWheel.outsideOrderedPairs_card {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (S : Finset (Fin 6)) :
    (W.outsideOrderedPairs S).card = S.card*2 := by
  rw [MarkedWheel.outsideOrderedPairs,
    Finset.card_image_of_injective _ W.outsideOrderedPair_injective,Finset.card_product]
  simp

theorem MarkedWheel.outsideOrderedPairs_disjoint {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) {S T : Finset (Fin 6)} (hd : Disjoint S T) :
    Disjoint (W.outsideOrderedPairs S) (W.outsideOrderedPairs T) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hq
  have hab := W.outsideOrderedPair_injective he
  subst b
  exact Finset.disjoint_left.mp hd (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1

theorem MarkedWheel.wheel_outside_disjoint {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) (S : Finset (Fin 6)) :
    Disjoint (wheelOriginalOrderedPairs W.site) (W.outsideOrderedPairs S) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨i,b⟩,_,he⟩ := Finset.mem_image.mp hq
  cases b
  · exact W.outsideDistinct (wheelOriginalDirectedSlot a).2 (Subtype.ext (congrArg Prod.snd he))
  · exact W.outsideDistinct (wheelOriginalDirectedSlot a).1 (Subtype.ext (congrArg Prod.fst he))

def MarkedWheel.outsideDistorted {X : Finset Pt} {o : Pt} {hX : UnitSeparated X}
    (W : MarkedWheel (o:=o) hX) : Finset (Fin 6) :=
  W.outsideShort.filter (fun i => W.outsideDot i < 1/2)

private theorem marked_outside_noncross_credit_floor :
    (0.00682:ℝ) ≤ ((158731 / 100000 : ℝ)^2 * (2 * Real.pi * (1 - physicalDiskCos (7 / 6)))) / 4 := by
  have H : (0.02728:ℝ) ≤ physicalDiskArea (Real.sqrt (49/36:ℝ)) := by
    apply physicalDiskArea_floor _ 1.16666667 2.00248137 0.99827635
    all_goals norm_num
  rw [show Real.sqrt (49/36:ℝ) = 7/6 by
    rw [show (49/36:ℝ) = (7/6:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]] at H
  unfold physicalDiskArea at H
  nlinarith only [H]

private theorem marked_outside_eligible_bounds {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (W : MarkedWheel (o:=o) hX)
    (p : Pt × Pt) (hp : p∈W.outsideOrderedPairs W.outsideEligible) :
    p∈eligibleEndpointPairs X ∧ (0.00682:ℝ) ≤ commonContactCredit X o p.1 p.2 := by
  obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hp
  have H := (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).2
  change (23/72:ℝ) ≤ ⟪contactStarRay W.outside,contactStarRay (W.site i)⟫ ∧
    ⟪contactStarRay W.outside,contactStarRay (W.site i)⟫ ≤ 1/3 at H
  have hcredit (v w : ContactStarVertex X o)
      (hlo : (23/72:ℝ) ≤ ⟪contactStarRay v,contactStarRay w⟫)
      (hhi : ⟪contactStarRay v,contactStarRay w⟫ ≤ 1/3) :
      (v.val,w.val)∈eligibleEndpointPairs X ∧ (0.00682:ℝ) ≤ commonContactCredit X o v.val w.val := by
    obtain ⟨hm,hp⟩ := eligible_nonshort_pair_credit X hX o v.val w.val ho
      (contactStarVertex_mem w) (contactStarVertex_dist v) (contactStarVertex_dist w) hlo hhi
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨contactStarVertex_mem v,contactStarVertex_mem w⟩,hm⟩,marked_outside_noncross_credit_floor.trans hp⟩
  cases b
  · exact hcredit (W.site i) W.outside (by rw [real_inner_comm]; exact H.1)
      (by rw [real_inner_comm]; exact H.2)
  · exact hcredit W.outside (W.site i) H.1 H.2

private theorem marked_outside_distorted_bounds {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (W : MarkedWheel (o:=o) hX)
    (p : Pt × Pt) (hp : p∈W.outsideOrderedPairs W.outsideDistorted) :
    p∈eligibleEndpointPairs X ∧ (69/8000:ℝ) ≤ commonContactCredit X o p.1 p.2 := by
  obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hp
  have H := Finset.mem_filter.mp (Finset.mem_product.mp hi).1
  have Hlo := (Finset.mem_filter.mp H.1).2
  have hcredit (v w : ContactStarVertex X o)
      (hlo : (1/3:ℝ) ≤ ⟪contactStarRay v,contactStarRay w⟫)
      (hhi : ⟪contactStarRay v,contactStarRay w⟫ < 1/2) :
      (v.val,w.val)∈eligibleEndpointPairs X ∧ (69/8000:ℝ) ≤ commonContactCredit X o v.val w.val := by
    have hd := contactStar_pair_distorted v w hhi
    have hds := contactStar_pair_ordinary v w hlo
    have hnorm : ‖w.val-v.val‖ ≤ (7/6:ℝ) := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
      exact hds.trans (by norm_num)
    have hm : w.val∈nearNoncontacts X v.val := Finset.mem_filter.mpr ⟨contactStarVertex_mem w,hd,hnorm⟩
    have hh : o∈pairCommonHubs X v.val w.val := by
      simp [pairCommonHubs,contactNeighbors,ho,dist_comm o v.val,dist_comm o w.val,
        contactStarVertex_dist v,contactStarVertex_dist w]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨contactStarVertex_mem v,contactStarVertex_mem w⟩,hm⟩,
      actual_hub_credit_ordinary_floor X hX o _ _ hm hh hds⟩
  cases b
  · exact hcredit (W.site i) W.outside
      (by rw [real_inner_comm]; exact Hlo.le) (by rw [real_inner_comm]; exact H.2)
  · exact hcredit W.outside (W.site i) Hlo.le H.2

theorem marked_combined_credit {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (W : MarkedWheel (o:=o) hX) :
    endpointCreditSum X o (wheelOriginalOrderedPairs W.site) +
      (W.outsideDistorted.card:ℝ)*0.01725 + (W.outsideEligible.card:ℝ)*0.01364 ≤
      commonContactIncome X o := by
  let P := wheelOriginalOrderedPairs W.site
  let D := W.outsideOrderedPairs W.outsideDistorted
  let E := W.outsideOrderedPairs W.outsideEligible
  have hP : P ⊆ eligibleEndpointPairs X := wheel_ordered_pairs_eligible W.site ho W.spoke_adj
    (by simpa only [W.site_succ,MarkedWheel.rim] using W.rimShort)
  have hD : D ⊆ eligibleEndpointPairs X := fun p hp => (marked_outside_distorted_bounds hX ho W p hp).1
  have hE : E ⊆ eligibleEndpointPairs X := fun p hp => (marked_outside_eligible_bounds hX ho W p hp).1
  have hPD : Disjoint P D := W.wheel_outside_disjoint _
  have hPE : Disjoint P E := W.wheel_outside_disjoint _
  have hDE : Disjoint D E := W.outsideOrderedPairs_disjoint (Finset.disjoint_left.mpr (fun i hd he =>
    not_lt_of_ge (Finset.mem_filter.mp he).2.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2))
  have h := endpointCreditSum_add_le_income (Finset.union_subset hP hD) hE
    (Finset.disjoint_union_left.mpr ⟨hPE,hDE⟩) (o:=o)
  unfold endpointCreditSum at h
  rw [Finset.sum_union hPD] at h
  change endpointCreditSum X o P + endpointCreditSum X o D + endpointCreditSum X o E ≤ _ at h
  have hd := finite_endpoint_credit_floor (X:=X) (o:=o) D (69/8000)
    (fun p hp => (marked_outside_distorted_bounds hX ho W p hp).2)
  have he := finite_endpoint_credit_floor (X:=X) (o:=o) E 0.00682
    (fun p hp => (marked_outside_eligible_bounds hX ho W p hp).2)
  simp only [D,E,W.outsideOrderedPairs_card,Nat.cast_mul,Nat.cast_ofNat] at hd he
  linarith only [h,hd,he]

theorem marked_outside_distorted_of_not_exact {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (W : MarkedWheel (o:=o) hX)
    (he : ¬ ∀ i : Fin 5, (contactShortGraph X o).Adj W.outside (W.rim i) →
      ⟪contactStarRay W.outside,contactStarRay (W.rim i)⟫ = 1/2) :
    1 ≤ W.outsideDistorted.card := by
  push_neg at he
  obtain ⟨i,hi,hn⟩ := he
  have hshort : (contactShortGraph X o).Adj W.outside (W.site i.succ) := by simpa using hi
  have hn' : W.outsideDot i.succ ≠ 1/2 := by simpa [MarkedWheel.outsideDot] using hn
  apply Finset.card_pos.mpr
  refine ⟨i.succ,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(W.outside_short_iff _).mp hshort⟩,lt_of_le_of_ne (W.outsideDot_le_half _) hn'⟩⟩

#print axioms marked_combined_credit
#print axioms marked_outside_distorted_of_not_exact
end
end Erdos1084.PaperBUniform

