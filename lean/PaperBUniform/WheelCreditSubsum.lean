import PaperBUniform.DiskCreditLowerBounds
import PaperBCompletion.WheelEligiblePairs
import Chain3D.PaperBHubIncome

/-! Restrict the older wheel-credit proof to the literal distorted slots.
This allows its payment to be added to credits from disjoint sets of
original ordered endpoint pairs. -/
namespace Erdos1084.PaperBUniform

open Classical BigOperators Chain3D Chain3D.PaperB PaperBCompletion
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def endpointCreditSum (X : Finset Pt) (o : Pt) (P : Finset (Pt × Pt)) : ℝ :=
  ∑ p ∈ P, commonContactCredit X o p.1 p.2

theorem endpointCreditSum_mono {X : Finset Pt} {o : Pt} {P Q : Finset (Pt × Pt)}
    (hPQ : P ⊆ Q) (hQ : Q ⊆ eligibleEndpointPairs X) :
    endpointCreditSum X o P ≤ endpointCreditSum X o Q := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hPQ (fun p hp _ =>
    commonContactCredit_nonneg X o p.1 p.2 (Finset.mem_filter.mp (hQ hp)).2)

theorem endpointCreditSum_add_le_income {X : Finset Pt} {o : Pt} {P Q : Finset (Pt × Pt)}
    (hP : P ⊆ eligibleEndpointPairs X) (hQ : Q ⊆ eligibleEndpointPairs X)
    (hd : Disjoint P Q) :
    endpointCreditSum X o P + endpointCreditSum X o Q ≤ commonContactIncome X o := by
  have H := commonContactIncome_eq_pair_sum X o
  unfold endpointCreditSum
  rw [H, ← Finset.sum_union hd]
  exact endpointCreditSum_mono (Finset.union_subset hP hQ) (fun _ h => h)

theorem finite_endpoint_credit_floor {X : Finset Pt} {o : Pt} (P : Finset (Pt × Pt)) (c : ℝ)
    (hc : ∀ p ∈ P, c ≤ commonContactCredit X o p.1 p.2) :
    (P.card : ℝ)*c ≤ endpointCreditSum X o P := by
  simpa only [Finset.sum_const, nsmul_eq_mul, endpointCreditSum] using
    (Finset.sum_le_sum hc : (∑ _p ∈ P, c) ≤ ∑ p ∈ P, commonContactCredit X o p.1 p.2)

theorem wheel_slots_strict_short {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o)
    (hsp : ∀ i : Fin 5, (contactShortGraph X o).Adj (v 0) (v i.succ))
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj (v i.succ) (v (i+1).succ))
    (i : Fin 10) :
    (1/3:ℝ) < ⟪contactStarRay (v (wheelOriginalSlot i).1),contactStarRay (v (wheelOriginalSlot i).2)⟫ := by
  fin_cases i
  · exact (hsp 0).2
  · exact (hsp 1).2
  · exact (hsp 2).2
  · exact (hsp 3).2
  · exact (hsp 4).2
  · exact (hrim 0).2
  · exact (hrim 1).2
  · exact (hrim 2).2
  · exact (hrim 3).2
  · exact (hrim 4).2

theorem wheel_ordered_pair_distance_strict {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o)
    (hsp : ∀ i : Fin 5, (contactShortGraph X o).Adj (v 0) (v i.succ))
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj (v i.succ) (v (i+1).succ))
    (p : Pt × Pt) (hp : p∈wheelOriginalOrderedPairs v) :
    ‖p.2-p.1‖^2 < (4/3:ℝ) := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hp
  have H := contactStar_pair_distance_sq (v (wheelOriginalSlot i).1) (v (wheelOriginalSlot i).2)
  have K : ‖(v (wheelOriginalSlot i).2).1-(v (wheelOriginalSlot i).1).1‖^2 < (4/3:ℝ) :=
    by linarith only [H,wheel_slots_strict_short v hsp hrim i]
  cases b
  · simpa only [wheelOriginalOrderedPair,wheelOriginalDirectedSlot,Prod.swap,Bool.false_eq_true,
      if_false,norm_sub_rev] using K
  · exact K

theorem wheel_ordered_pairs_eligible {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (ho : o∈X)
    (hsp : ∀ i : Fin 5, (contactShortGraph X o).Adj (v 0) (v i.succ))
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj (v i.succ) (v (i+1).succ)) :
    wheelOriginalOrderedPairs v ⊆ eligibleEndpointPairs X := by
  intro p hp
  have hd := wheelOriginalOrderedPairs_data v ho (fun i => (wheel_slots_strict_short v hsp hrim i).le) p hp
  obtain ⟨hx,hz,_,_,_,hl,hu⟩ := hd
  have H : ‖p.2-p.1‖ ≤ (7/6:ℝ) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
    exact hu.trans (by norm_num)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hz⟩,Finset.mem_filter.mpr ⟨hz,hl,H⟩⟩

theorem wheel_slot_orientation_member {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (i : Fin 10)
    (hd : ⟪contactStarRay (v (wheelOriginalSlot i).1),contactStarRay (v (wheelOriginalSlot i).2)⟫ < (1/2:ℝ))
    (b : Bool) : wheelOriginalOrderedPair v (i,b) ∈ wheelOriginalOrderedPairs v := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨(i,b),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,contactStar_pair_distorted _ _ hd⟩,Finset.mem_univ _⟩,rfl⟩

private theorem wheel_two_orientations_count {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (hinj : Function.Injective v) (i : Fin 10)
    (P : Finset (Pt × Pt)) (hP : ∀ b, wheelOriginalOrderedPair v (i,b) ∈ P) : 2 ≤ P.card := by
  have H : ({wheelOriginalOrderedPair v (i,true),wheelOriginalOrderedPair v (i,false)} :
      Finset (Pt × Pt)) ⊆ P := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact hP true
    · exact (Finset.mem_singleton.mp hp) ▸ hP false
  have hn : wheelOriginalOrderedPair v (i,true) ≠ wheelOriginalOrderedPair v (i,false) :=
    fun h => Bool.noConfusion (congrArg Prod.snd (wheelOriginalOrderedPair_injective v hinj h))
  simpa [hn] using Finset.card_le_card H

private theorem wheel_slot_orientation_distance {X : Finset Pt} {o : Pt}
    (v : Fin 6 → ContactStarVertex X o) (i : Fin 10) (b : Bool) :
    ‖(wheelOriginalOrderedPair v (i,b)).2-(wheelOriginalOrderedPair v (i,b)).1‖^2 =
      2-2*⟪contactStarRay (v (wheelOriginalSlot i).1),contactStarRay (v (wheelOriginalSlot i).2)⟫ := by
  cases b
  · exact (congrArg (fun s : ℝ => s^2) (norm_sub_rev _ _)).trans (contactStar_pair_distance_sq _ _)
  · exact contactStar_pair_distance_sq _ _

theorem wheel_credit_by_distortion_count {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (v : Fin 6 → ContactStarVertex X o)
    (hinj : Function.Injective v)
    (hsp : ∀ i : Fin 5, (contactShortGraph X o).Adj (v 0) (v i.succ))
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj (v i.succ) (v (i+1).succ))
    (hclosed : ∑ i : Fin 5, actualTriangleAngle (contactStarRay (v 0))
      (contactStarRay (v i.succ)) (contactStarRay (v (i+1).succ)) = 2*Real.pi) :
    (if (contactStarClosedWheelFan hX v hsp hrim hclosed).distortionCount = 1
      then paperBMarkPrice else (189/4000 : ℝ)) ≤
      endpointCreditSum X o (wheelOriginalOrderedPairs v) := by
  let F := contactStarClosedWheelFan hX v hsp hrim hclosed
  let P := wheelOriginalOrderedPairs v
  have hE := wheel_ordered_pairs_eligible v ho hsp hrim
  have hcard : P.card = F.distortionCount*2 := by
    rw [show P = _ from rfl,wheelOriginalOrderedPairs_card _ hinj,
      contactStarClosedWheelFan_distortion_count hX v hsp hrim hclosed]
  have H (p : Pt × Pt) (hp : p∈P) : p.2∈nearNoncontacts X p.1 ∧ o∈pairCommonHubs X p.1 p.2 := by
    obtain ⟨ha,hb,_,hoa,hob,_,_⟩ := wheelOriginalOrderedPairs_data v ho
      (fun i => (wheel_slots_strict_short v hsp hrim i).le) p hp
    refine ⟨(Finset.mem_filter.mp (hE hp)).2,?_⟩
    simp [pairCommonHubs,contactNeighbors,ho,dist_comm o p.1,dist_comm o p.2,hoa,hob]
  have hord (p : Pt × Pt) (hp : p∈P) : (69/8000:ℝ) ≤ commonContactCredit X o p.1 p.2 :=
    actual_hub_credit_ordinary_floor X hX o _ _ (H p hp).1 (H p hp).2
      (wheel_ordered_pair_distance_strict v hsp hrim p hp).le
  change (if F.distortionCount = 1 then paperBMarkPrice else (189/4000 : ℝ)) ≤
    endpointCreditSum X o P
  rcases actual_fan_distortion_product_alternatives F with ⟨hc,j,hj⟩|⟨hc,hstrong⟩|h3
  · rw [if_pos hc]
    let Q := P.filter (fun p => ‖p.2-p.1‖^2 ≤ (32/27:ℝ))
    have hQ : Q ⊆ P := Finset.filter_subset _ _
    have he : ⟪contactStarRay (v (wheelOriginalSlot (Fin.natAdd 5 j)).1),
        contactStarRay (v (wheelOriginalSlot (Fin.natAdd 5 j)).2)⟫ = (11/27:ℝ) := by
      rw [wheelOriginalSlot_rim]
      exact hj
    have h2 := wheel_two_orientations_count v hinj (Fin.natAdd 5 j) Q (fun b => by
      refine Finset.mem_filter.mpr ⟨wheel_slot_orientation_member v _ (he.symm ▸ (by norm_num : (11/27:ℝ)<1/2)) b,?_⟩
      rw [wheel_slot_orientation_distance,he]
      norm_num)
    have hsum := finite_endpoint_credit_floor (X:=X) (o:=o) Q (paperBMarkPrice/2) (fun p hp =>
      actual_hub_credit_single_floor X hX o p.1 p.2 (H p (hQ hp)).1 (H p (hQ hp)).2 (Finset.mem_filter.mp hp).2)
    have h2r : (2:ℝ) ≤ Q.card := by exact_mod_cast h2
    apply le_trans _ (hsum.trans (endpointCreditSum_mono hQ hE))
    unfold paperBMarkPrice
    linarith only [h2r]
  · rw [if_neg (show F.distortionCount ≠ 1 by omega)]
    let Q := P.filter (fun p => ‖p.2-p.1‖^2 ≤ (5/4:ℝ))
    have hw : ∃ i : Fin 10, (3/8:ℝ) < ⟪contactStarRay (v (wheelOriginalSlot i).1),
        contactStarRay (v (wheelOriginalSlot i).2)⟫ ∧
        ⟪contactStarRay (v (wheelOriginalSlot i).1),contactStarRay (v (wheelOriginalSlot i).2)⟫ < 1/2 := by
      rcases hstrong with ⟨i,hlo,hhi⟩|⟨i,hlo,hhi⟩
      · exact ⟨Fin.castAdd 5 i,by rw [wheelOriginalSlot_spoke]; exact ⟨hlo,hhi⟩⟩
      · exact ⟨Fin.natAdd 5 i,by rw [wheelOriginalSlot_rim]; exact ⟨hlo,hhi⟩⟩
    obtain ⟨i,hlo,hhi⟩ := hw
    have h2 := wheel_two_orientations_count v hinj i Q (fun b => by
      refine Finset.mem_filter.mpr ⟨wheel_slot_orientation_member v _ hhi b,?_⟩
      rw [wheel_slot_orientation_distance]
      linarith only [hlo])
    have Hbonus (p : Pt × Pt) (hp : p∈P) :
        (69/8000:ℝ)+(if p∈Q then 51/8000 else 0) ≤ commonContactCredit X o p.1 p.2 := by
      split_ifs with hq
      · have Hs := actual_hub_credit_strong_floor X hX o p.1 p.2 (H p hp).1 (H p hp).2 (Finset.mem_filter.mp hq).2
        linarith only [Hs]
      · simpa only [add_zero] using hord p hp
    have hsum := Finset.sum_le_sum Hbonus
    have hbonus : (∑ p ∈ P, if p∈Q then (51/8000:ℝ) else 0) = (Q.card:ℝ)*(51/8000) := by
      rw [← Finset.sum_filter]
      have hfilter : P.filter (fun p => p∈Q) = Q := by
        ext p
        exact ⟨fun hp => (Finset.mem_filter.mp hp).2,fun hp =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,hp⟩⟩
      rw [hfilter,Finset.sum_const,nsmul_eq_mul]
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hbonus] at hsum
    have h4 : (P.card:ℝ) = 4 := by exact_mod_cast (show P.card=4 by rw [hcard,hc])
    have h2r : (2:ℝ) ≤ Q.card := by exact_mod_cast h2
    change (189/4000 : ℝ) ≤ ∑ p ∈ P, commonContactCredit X o p.1 p.2
    linarith only [h4,h2r,hsum]
  · rw [if_neg (show F.distortionCount ≠ 1 by omega)]
    have h6 : (6:ℝ) ≤ P.card := by exact_mod_cast (show 6 ≤ P.card by omega)
    have hsum := finite_endpoint_credit_floor P (69/8000) hord
    linarith only [h6,hsum]

theorem wheel_credit_by_distorted_slots {X : Finset Pt} {o : Pt}
    (hX : UnitSeparated X) (ho : o∈X) (v : Fin 6 → ContactStarVertex X o)
    (hinj : Function.Injective v)
    (hsp : ∀ i : Fin 5, (contactShortGraph X o).Adj (v 0) (v i.succ))
    (hrim : ∀ i : Fin 5, (contactShortGraph X o).Adj (v i.succ) (v (i+1).succ))
    (hclosed : ∑ i : Fin 5, actualTriangleAngle (contactStarRay (v 0))
      (contactStarRay (v i.succ)) (contactStarRay (v (i+1).succ)) = 2*Real.pi) :
    paperBMarkPrice ≤ endpointCreditSum X o (wheelOriginalOrderedPairs v) := by
  apply le_trans _ (wheel_credit_by_distortion_count hX ho v hinj hsp hrim hclosed)
  split_ifs <;> norm_num [paperBMarkPrice]

#print axioms wheel_ordered_pair_distance_strict
#print axioms wheel_credit_by_distortion_count
#print axioms wheel_credit_by_distorted_slots
end
end Erdos1084.PaperBUniform

